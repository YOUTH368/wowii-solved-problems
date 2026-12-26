/- SPDX-License-Identifier: MIT -/
import MultipartiteGeneralOrder
set_option warningAsError true
noncomputable section
open Classical
namespace MultipartiteParity

/-- Count the Type-B violations of a genuine reverse order word. A positive
even remaining degree is a violation only if an already deleted vertex has
a different part label. -/
noncomputable def BWordCost (seen : List ℕ) : List ℕ→ℕ
  | [] => 0
  | i::w => BWordCost (i::seen) w +
      (if ∀ j∈seen,j=i then 0 else bad (wordDegree i w))

theorem BWordCost_le_wordCost (w seen : List ℕ) : BWordCost seen w ≤ wordCost w := by
  induction w generalizing seen with
  | nil => rfl
  | cons i w ih =>
    simp only [BWordCost,wordCost]
    have h := ih (i::seen)
    split_ifs <;> omega

theorem BWordCost_eq_zero_iff (w seen : List ℕ) : BWordCost seen w=0 ↔ BWord seen w := by
  induction w generalizing seen with
  | nil => simp [BWordCost,BWord]
  | cons i w ih =>
    rw [BWordCost,BWord]
    by_cases h : ∀ j∈seen,j=i
    · rw [if_pos h,add_zero,ih]
      exact ⟨fun H=>⟨Or.inr h,H⟩,fun H=>H.2⟩
    · rw [if_neg h,Nat.add_eq_zero_iff,ih]
      simp [h,and_comm]

theorem mixed_seen_BWordCost_eq (w seen : List ℕ) (a b : ℕ)
    (ha : a∈seen) (hb : b∈seen) (hne : a≠b) : BWordCost seen w=wordCost w := by
  induction w generalizing seen with
  | nil => rfl
  | cons i w ih =>
    have hn : ¬ ∀ j∈seen,j=i := fun H=>hne ((H a ha).trans (H b hb).symm)
    rw [BWordCost,wordCost,if_neg hn,ih _ (List.mem_cons_of_mem i ha) (List.mem_cons_of_mem i hb)]

/-- When the seen list begins with a nonempty constant-label block, the
cost outside that block is precisely the A-cost of a remaining suffix.
Only the existence of one prior label is needed; if a different label was
already seen the initial chosen block can be empty. -/
theorem BWordCost_uniform_split (i : ℕ) (w seen : List ℕ)
    (hi : i∈seen) (hseen : ∀ j∈seen,j=i) :
    ∃ k : ℕ,∃ r : List ℕ, w=List.replicate k i++r ∧ BWordCost seen w=wordCost r := by
  induction w generalizing seen with
  | nil => exact ⟨0,[],rfl,rfl⟩
  | cons j w ih =>
    by_cases hij : j=i
    · subst j
      have hs : ∀ j∈i::seen,j=i := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · rfl
        · exact hseen j hj
      obtain ⟨k,r,hw,hr⟩ := ih (i::seen) (by simp) hs
      exact ⟨k+1,r,by simp [List.replicate_succ,hw],by rw [BWordCost,if_pos hseen,add_zero,hr]⟩
    · have hn : ¬∀ k∈seen,k=j := fun H=>hij (H i hi).symm
      have hz := mixed_seen_BWordCost_eq w (j::seen) j i (by simp) (List.mem_cons_of_mem _ hi) hij
      exact ⟨0,j::w,by simp,by rw [BWordCost,if_neg hn,hz,wordCost]⟩

theorem BWordCost_empty_split (w : List ℕ) :
    ∃ i k : ℕ,∃ r : List ℕ, w=List.replicate k i++r ∧ BWordCost [] w=wordCost r := by
  cases w with
  | nil => exact ⟨0,0,[],rfl,rfl⟩
  | cons i w =>
    obtain ⟨k,r,hw,hr⟩ := BWordCost_uniform_split i w [i] (by simp) (by simp)
    exact ⟨i,k+1,r,by simp [List.replicate_succ,hw],by simp [BWordCost,hr]⟩

/-- Candidate exact minimal Type-B violation count. Natural subtraction
saturates at zero, so this is zero for p=0,1,2,3 and floor((p−2)/2) thereafter. -/
def minB (s : List ℕ) : ℕ := (oddParts s-2)/2

theorem minB_le_potential (s : List ℕ) : minB s ≤ potential s := by
  have h := oddParts_le_active s
  unfold minB potential
  split_ifs <;> omega

/-- Removing arbitrary multiplicity from one part cannot lower the A-cost
below the claimed B optimum of the original state. -/
theorem minB_le_potential_block (l r : List ℕ) (a b : ℕ) :
    minB (l++(a+b)::r) ≤ potential (l++a::r) := by
  have h := oddParts_le_active (l++a::r)
  simp only [minB,potential,oddParts_append,oddParts] at h ⊢
  split_ifs <;> omega

theorem minB_lower_word (s w : List ℕ) (hw : Realizes s w) : minB s ≤ BWordCost [] w := by
  obtain ⟨i,b,r,rfl,hCost⟩ := BWordCost_empty_split w
  rw [hCost]
  by_cases hb : b=0
  · subst b
    have hr : Realizes s r := by simpa using hw
    exact (minB_le_potential s).trans (deletion_lower (word_to_deletion r s hr))
  · have hCount := hw.2 i
    rw [List.count_append,List.count_replicate_self] at hCount
    have hp : 0 < s.getD i 0 := by omega
    obtain ⟨l,r',a,rfl,hl⟩ := split_of_getD_pos s i hp
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl] at hCount
    simp only [Nat.sub_self,List.getD_cons_zero] at hCount
    let m := a+1-b
    have hEq : m+b=a+1 := by dsimp [m]; omega
    have hReal : Realizes (l++(m+b)::r') (List.replicate b l.length++r) := by
      rw [hEq]; exact hw
    have hr := (realizes_prefix_block_iff l r' m b r).mp hReal
    rw [←hEq]
    exact (minB_le_potential_block l r' m b).trans (deletion_lower (word_to_deletion r _ hr))

/-- Removing one vertex from an odd part is the optimal initial B exception
whenever there are four or more odd parts. -/
theorem potential_after_odd_deletion_eq_minB (l r : List ℕ) (a : ℕ)
    (hp : 4 ≤ oddParts (l++(a+1)::r)) (ha : (a+1)%2=1) :
    potential (l++a::r)=minB (l++(a+1)::r) := by
  have h := oddParts_le_active (l++a::r)
  simp only [potential,minB,oddParts_append,oddParts] at hp h ⊢
  split_ifs <;> omega

/-- Exact minimum B-violation count among realized multipartite reverse words. -/
theorem exact_min_BWord_violations (s : List ℕ) :
    (∃ w : List ℕ, Realizes s w ∧ BWordCost [] w=minB s) ∧
      ∀ w, Realizes s w→minB s ≤ BWordCost [] w := by
  refine ⟨?_,minB_lower_word s⟩
  by_cases hp : oddParts s ≤ 3
  · obtain ⟨w,hw,hB⟩ := (actual_word_typeB_classification s).mpr hp
    exact ⟨w,hw,((BWordCost_eq_zero_iff w []).mpr hB).trans (by unfold minB; omega)⟩
  · obtain ⟨l,r,a,rfl,ha⟩ := exists_odd_part s (by omega)
    obtain ⟨w,hw,hCost⟩ := deletion_to_word (deletion_attains_potential (l++a::r))
    have hReal := (realizes_step_iff l r a w).mpr hw
    refine ⟨l.length::w,hReal,le_antisymm ?_ (minB_lower_word _ _ hReal)⟩
    rw [BWordCost,if_pos (by simp),add_zero]
    exact (BWordCost_le_wordCost w [l.length]).trans (by rw [hCost,potential_after_odd_deletion_eq_minB l r a (by omega) ha])

/-- Literal actual graph Type-B violation count. -/
noncomputable def actualBCost {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (seen : List V) : List V→ℕ
  | []=>0
  | v::l=>actualBCost G (v::seen) l +
      (if ∀ w∈seen,¬G.Adj v w then 0 else bad (actualDegree G v l))

section Actual
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℕ)
variable (hAdj : ∀ v w,G.Adj v w ↔ f v≠f w)
include hAdj

theorem actualBCost_eq_BWordCost (l seen : List V) :
    actualBCost G seen l=BWordCost (seen.map f) (l.map f) := by
  induction l generalizing seen with
  | nil => rfl
  | cons v l ih =>
    have hSink : (∀ w∈seen,¬G.Adj v w) ↔ ∀ i∈seen.map f,i=f v := by
      constructor
      · intro h i hi
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
        by_contra hn
        exact h x hx ((hAdj v x).mpr (Ne.symm hn))
      · intro h x hx hadj
        exact (hAdj v x).mp hadj (h _ (List.mem_map.mpr ⟨x,hx,rfl⟩)).symm
    simp only [actualBCost,BWordCost,List.map_cons,ih,actualDegree_eq_wordDegree G f hAdj,hSink]

/-- Exact Type-B minimum for every complete multipartite finite graph
vertex order permutation. The closed form depends only on the number p of
odd-sized parts: floor((p−2)/2), truncated at zero. -/
theorem general_complete_multipartite_min_Bviolations (base : List V) (s : List ℕ)
    (hbase : Realizes s (base.map f)) :
    (∃ l : List V,l.Perm base ∧ actualBCost G [] l=minB s) ∧
      ∀ l : List V,l.Perm base→minB s ≤ actualBCost G [] l := by
  obtain ⟨⟨w,hw,hCost⟩,hLower⟩ := exact_min_BWord_violations s
  obtain ⟨l,hl,hm⟩ := realize_vertex_order f base s w hbase hw
  refine ⟨⟨l,hl,by rw [actualBCost_eq_BWordCost G f hAdj,List.map_nil,hm,hCost]⟩,?_⟩
  intro l' hP
  have hP' := hP.map f
  have hReal : Realizes s (l'.map f) :=
    ⟨hP'.length_eq.trans hbase.1,fun i=>(hP'.count_eq i).trans (hbase.2 i)⟩
  rw [actualBCost_eq_BWordCost G f hAdj,List.map_nil]
  exact hLower _ hReal
end Actual

#print axioms BWordCost_le_wordCost
#print axioms BWordCost_eq_zero_iff
#print axioms mixed_seen_BWordCost_eq
#print axioms BWordCost_empty_split
#print axioms minB_le_potential_block
#print axioms minB_lower_word
#print axioms potential_after_odd_deletion_eq_minB
#print axioms exact_min_BWord_violations
#print axioms actualBCost_eq_BWordCost
#print axioms general_complete_multipartite_min_Bviolations
end MultipartiteParity
