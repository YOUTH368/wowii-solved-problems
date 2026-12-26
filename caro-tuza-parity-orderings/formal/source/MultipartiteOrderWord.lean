/- SPDX-License-Identifier: MIT -/
import MultipartiteParity
set_option warningAsError true
namespace MultipartiteParity

/-- A word lists vertices in reverse order, with their part labels.
Positions in the word are distinct vertices even when labels coincide. -/
def Realizes (s w : List ℕ) : Prop :=
  w.length=s.sum ∧ ∀ i : ℕ, w.count i=s.getD i 0

def wordDegree (i : ℕ) (w : List ℕ) : ℕ := w.length-w.count i

def wordCost : List ℕ → ℕ
  | [] => 0
  | i::w => wordCost w + bad (wordDegree i w)

/-- Pointwise relation of the getD counts under a one-part deletion. -/
theorem getD_step (l r : List ℕ) (a i : ℕ) :
    (l++(a+1)::r).getD i 0 = (l++a::r).getD i 0 + (if i=l.length then 1 else 0) := by
  by_cases hi : i < l.length
  · rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ hi,if_neg (by omega)]
    simp
  · have hi' : l.length ≤ i := by omega
    rw [List.getD_append_right _ _ _ _ hi',List.getD_append_right _ _ _ _ hi']
    by_cases h : i=l.length
    · subst i; simp
    · have hSub : i-l.length ≠ 0 := by omega
      cases hz : i-l.length <;> simp_all

/-- A positive multiplicity can be exposed as the center of a list split. -/
theorem split_of_getD_pos (s : List ℕ) (i : ℕ) (h : 0<s.getD i 0) :
    ∃ l r : List ℕ, ∃ a : ℕ, s=l++(a+1)::r ∧ l.length=i := by
  induction s generalizing i with
  | nil => simp at h
  | cons x s ih =>
    cases i with
    | zero =>
      refine ⟨[],s,x-1,?_,rfl⟩
      simp only [List.nil_append,List.cons.injEq,and_true]
      simp at h
      omega
    | succ i =>
      have h' : 0<s.getD i 0 := by simpa using h
      obtain ⟨l,r,a,hs,hl⟩ := ih i h'
      exact ⟨x::l,r,a,by simp [hs],by simp [hl]⟩

theorem realizes_step_iff (l r : List ℕ) (a : ℕ) (w : List ℕ) :
    Realizes (l++(a+1)::r) (l.length::w) ↔ Realizes (l++a::r) w := by
  unfold Realizes
  simp only [List.length_cons,List.sum_append,List.sum_cons]
  constructor
  · rintro ⟨hLen,hCount⟩
    refine ⟨by omega,?_⟩
    intro i
    have h := hCount i
    rw [getD_step] at h
    by_cases hi : i=l.length
    · subst i; simp at h ⊢; omega
    · rw [List.count_cons_of_ne (Ne.symm hi),if_neg hi,Nat.add_zero] at h
      exact h
  · rintro ⟨hLen,hCount⟩
    refine ⟨by omega,?_⟩
    intro i
    rw [getD_step,←hCount i]
    by_cases hi : i=l.length
    · subst i; simp
    · rw [List.count_cons_of_ne (Ne.symm hi),if_neg hi,Nat.add_zero]

theorem wordDegree_realizes (l r : List ℕ) (a : ℕ) (w : List ℕ)
    (hw : Realizes (l++a::r) w) : wordDegree l.length w=l.sum+r.sum := by
  unfold wordDegree
  rw [hw.1,hw.2 l.length,List.getD_append_right _ _ _ _ le_rfl]
  simp only [Nat.sub_self,List.getD_cons_zero,List.sum_append,List.sum_cons]
  omega

/-- Every exact multipartite reverse deletion constructs a vertex-order word
with prescribed part multiplicities and exactly the same violations. -/
theorem deletion_to_word {s : List ℕ} {k : ℕ} (h : Deletion s k) :
    ∃ w : List ℕ, Realizes s w ∧ wordCost w=k := by
  induction h with
  | @done s hz =>
    refine ⟨[],⟨by simp [hz],?_⟩,rfl⟩
    intro i
    have hZero : ∀ (s : List ℕ), s.sum=0 → ∀ i, s.getD i 0=0 := by
      intro s hs
      induction s with
      | nil => simp
      | cons x s ih =>
        intro i
        simp only [List.sum_cons] at hs
        cases i with
        | zero => simp [show x=0 by omega]
        | succ i => exact ih (by omega) i
    simpa using (hZero s hz i).symm
  | step l r a k h ih =>
    obtain ⟨w,hw,hk⟩ := ih
    refine ⟨l.length::w,(realizes_step_iff l r a w).mpr hw,?_⟩
    rw [wordCost,hk,wordDegree_realizes l r a w hw]

/-- Conversely, every ordered multipartite vertex word is exactly a valid
reverse deletion in the multiplicity model, with no change of cost. -/
theorem word_to_deletion (w : List ℕ) (s : List ℕ) (hw : Realizes s w) :
    Deletion s (wordCost w) := by
  induction w generalizing s with
  | nil => exact Deletion.done (by simpa using hw.1.symm)
  | cons i w ih =>
    have h : 0<s.getD i 0 := by
      rw [←hw.2 i,List.count_cons_self]
      omega
    obtain ⟨l,r,a,rfl,hl⟩ := split_of_getD_pos s i h
    subst i
    have hRest := (realizes_step_iff l r a w).mp hw
    rw [wordCost,wordDegree_realizes l r a w hRest]
    exact Deletion.step l r a _ (ih _ hRest)

/-- Exact equivalence of the finite multiplicity model and reverse-order
words. Positions of a word are distinct vertices; labels specify the parts. -/
theorem deletion_iff_word (s : List ℕ) (k : ℕ) :
    Deletion s k ↔ ∃ w : List ℕ, Realizes s w ∧ wordCost w=k := by
  exact ⟨deletion_to_word,fun ⟨w,hw,hk⟩=>hk ▸ word_to_deletion w s hw⟩

/-- The actual complete multipartite simple graph on the positions of a
reverse-order word. Equal labels mean nonadjacency, as required. -/
def wordGraph (w : List ℕ) : SimpleGraph (Fin w.length) where
  Adj i j := w.get i ≠ w.get j
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => by simp⟩

/-- Exact optimum among actual complete multipartite vertex words with the
specified multiplicities, counting forbidden predecessor degrees. -/
theorem exact_min_word_violations (s : List ℕ) :
    (∃ w : List ℕ, Realizes s w ∧ wordCost w=potential s) ∧
    (∀ w : List ℕ, Realizes s w→potential s ≤ wordCost w) := by
  exact ⟨deletion_to_word (deletion_attains_potential s),
    fun w hw=>deletion_lower (word_to_deletion w s hw)⟩

#print axioms realizes_step_iff
#print axioms deletion_to_word
#print axioms word_to_deletion
#print axioms deletion_iff_word
#print axioms exact_min_word_violations
end MultipartiteParity
