/- SPDX-License-Identifier: MIT -/
import MultipartiteTypeB
import MultipartiteOrderWord
set_option warningAsError true
namespace MultipartiteParity

/-- Exact Type-B condition in reverse vertex order: a forbidden positive
even predecessor degree is permissible only when all previously deleted
vertices (all later vertices in forward order) have the same part label.
This is exactly the condition of having no later neighbor. -/
def BWord (seen : List ℕ) : List ℕ → Prop
  | [] => True
  | i::w => (bad (wordDegree i w)=0 ∨ ∀ j∈seen,j=i) ∧ BWord (i::seen) w

theorem zeroWordCost_BWord (w seen : List ℕ) (h : wordCost w=0) : BWord seen w := by
  induction w generalizing seen with
  | nil => trivial
  | cons i w ih =>
    change wordCost w+bad (wordDegree i w)=0 at h
    exact ⟨Or.inl (by omega),ih _ (by omega)⟩

/-- Once two distinct labels have been deleted, no further exceptional
sink is possible. -/
theorem mixed_seen_zero_cost (w seen : List ℕ) (a b : ℕ)
    (ha : a∈seen) (hb : b∈seen) (hne : a≠b) (h : BWord seen w) : wordCost w=0 := by
  induction w generalizing seen with
  | nil => rfl
  | cons i w ih =>
    rcases h with ⟨hhead,hrest⟩
    have hgood : bad (wordDegree i w)=0 := by
      rcases hhead with hgood|hSame
      · exact hgood
      · exact False.elim (hne ((hSame a ha).trans (hSame b hb).symm))
    rw [wordCost,hgood,add_zero]
    exact ih _ (List.mem_cons_of_mem i ha) (List.mem_cons_of_mem i hb) hrest

/-- With a nonempty uniform seen-prefix, all potentially exceptional
vertices may be included in the initial constant-label block. -/
theorem uniform_seen_split (i : ℕ) (w seen : List ℕ)
    (hseen : i∈seen) (h : BWord seen w) :
    ∃ k : ℕ,∃ r : List ℕ, w=List.replicate k i++r ∧ wordCost r=0 := by
  induction w generalizing seen with
  | nil => exact ⟨0,[],rfl,rfl⟩
  | cons j w ih =>
    rcases h with ⟨hhead,hrest⟩
    by_cases hji : j=i
    · subst j
      obtain ⟨k,r,hw,hr⟩ := ih (i::seen) (by simp) hrest
      exact ⟨k+1,r,by simp [List.replicate_succ,hw],hr⟩
    · have hg : bad (wordDegree j w)=0 := hhead.resolve_right (fun hSame=>hji (hSame i hseen).symm)
      have hz := mixed_seen_zero_cost w (j::seen) j i (by simp) (List.mem_cons_of_mem _ hseen) hji hrest
      exact ⟨0,j::w,by simp,by simp [wordCost,hg,hz]⟩

/-- Conversely, any initial block of one label is Type-B legal if there
are no violations after that block. -/
theorem prefix_block_BWord (i k : ℕ) (r seen : List ℕ)
    (hseen : ∀ j∈seen,j=i) (hr : wordCost r=0) :
    BWord seen (List.replicate k i++r) := by
  induction k generalizing seen with
  | zero => simpa using zeroWordCost_BWord r seen hr
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    refine ⟨Or.inr hseen,ih (i::seen) ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rfl
    · exact hseen j hj

/-- A full Type-B word has an initial one-label block followed by a
zero-violation Type-A word. No reordering assumption is needed. -/
theorem BWord_empty_split {w : List ℕ} (h : BWord [] w) :
    ∃ i k : ℕ,∃ r : List ℕ, w=List.replicate k i++r ∧ wordCost r=0 := by
  cases w with
  | nil => exact ⟨0,0,[],rfl,rfl⟩
  | cons i w =>
    obtain ⟨k,r,hw,hr⟩ := uniform_seen_split i w [i] (by simp) h.2
    exact ⟨i,k+1,r,by simp [List.replicate_succ,hw],hr⟩

/-- Exact multiplicity transfer after removing a constant-label block. -/
theorem realizes_prefix_block_iff (l r : List ℕ) (a b : ℕ) (w : List ℕ) :
    Realizes (l++(a+b)::r) (List.replicate b l.length++w) ↔ Realizes (l++a::r) w := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,List.replicate_succ,List.cons_append,realizes_step_iff,ih]

/-- Normalized B is equivalent to an actual vertex-order word satisfying
the precise sink exception, with unchanged part multiplicities. -/
theorem normalizedB_iff_word (s : List ℕ) :
    NormalizedB s ↔ ∃ w : List ℕ, Realizes s w ∧ BWord [] w := by
  constructor
  · intro h
    rcases h with hA|⟨l,r,a,b,rfl,hA⟩
    · obtain ⟨w,hw,hCost⟩ := deletion_to_word hA
      exact ⟨w,hw,zeroWordCost_BWord w [] hCost⟩
    · obtain ⟨w,hw,hCost⟩ := deletion_to_word hA
      exact ⟨List.replicate b l.length++w,(realizes_prefix_block_iff l r a b w).mpr hw,
        prefix_block_BWord l.length b w [] (by simp) hCost⟩
  · rintro ⟨w,hw,hB⟩
    obtain ⟨i,b,r,rfl,hCost⟩ := BWord_empty_split hB
    by_cases hb : b=0
    · subst b
      have hr : Realizes s r := by simpa using hw
      exact Or.inl (hCost ▸ word_to_deletion r s hr)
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
        rw [hEq]
        exact hw
      have hr := (realizes_prefix_block_iff l r' m b r).mp hReal
      exact Or.inr ⟨l,r',m,b,by rw [hEq],hCost ▸ word_to_deletion r _ hr⟩

/-- Exact Type-B classification among actual vertex-order words: at most
three odd-sized parts, for all finite complete multipartite size lists. -/
theorem actual_word_typeB_classification (s : List ℕ) :
    (∃ w : List ℕ, Realizes s w ∧ BWord [] w) ↔ oddParts s ≤ 3 :=
  (normalizedB_iff_word s).symm.trans (normalizedB_classification s)

#print axioms mixed_seen_zero_cost
#print axioms uniform_seen_split
#print axioms realizes_prefix_block_iff
#print axioms normalizedB_iff_word
#print axioms actual_word_typeB_classification
end MultipartiteParity
