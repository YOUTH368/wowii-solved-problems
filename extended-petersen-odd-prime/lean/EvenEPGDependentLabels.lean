/- SPDX-License-Identifier: MIT -/
import EvenEPGLabels
set_option warningAsError true
namespace EvenEPG

/-- A first-block swap is allowed either freely or when its unique potentially
colliding second-block partner is also swapped; second-block rules unchanged. -/
def admissibleDependent (h : ℤ) (sw : ℤ → Bool) : Prop :=
  ∀ i, sw i = true →
    (h < i ∧ i ≤ 2*h ∧ (4*h+1 ≤ 3*i ∨ sw (3*i-3*h) = true)) ∨
    (2 ≤ i ∧ i ≤ h ∧ 2*h+2 < 3*i)

theorem admissible_implies_dependent {h : ℤ} {sw : ℤ → Bool}
    (ha : admissible h sw) : admissibleDependent h sw := by
  intro i hs
  rcases ha i hs with h1 | h2
  · exact Or.inl ⟨h1.1,h1.2.1,Or.inl h1.2.2⟩
  · exact Or.inr h2

theorem swapped_second_dep {h j : ℤ} {sw : ℤ → Bool}
    (ha : admissibleDependent h sw) (hj : h ≤ j) (_hu : j < 2*h-1)
    (hs : sw (pairIndex h j) = true) : 2*h+2 < 3*(2*h-j) := by
  have ht := ha _ hs
  rw [pairIndex,if_neg (by omega)] at ht
  rcases ht with h1|h1 <;> omega

theorem swapped_closing_false_dep {h : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissibleDependent h sw) : sw 1 = false := by
  cases hs : sw 1
  · rfl
  · have ht := ha 1 hs
    rcases ht with h1|h1 <;> omega

/-- The only possible cross-band collision requires a forbidden default partner. -/
theorem dependent_cross_neq {h j l : ℤ} {sw : ℤ → Bool}
    (ha : admissibleDependent h sw) (_hj : 0 ≤ j) (hju : j < h)
    (hl : h ≤ l) (hlu : l < 2*h-1)
    (hs : sw (pairIndex h j) = true) (ht : sw (pairIndex h l) = false) :
    middle h sw j ≠ middle h sw l := by
  intro he
  have hleft : middle h sw j = 2*h+3*j+2 := by
    rw [middle,if_pos hju,if_pos hs]
  have hright : middle h sw l = 4*h-l-1 := by
    rw [middle,if_neg (show ¬ l < h by omega),
      if_neg (show l ≠ 2*h-1 by omega),if_neg (show ¬ sw (pairIndex h l) = true by simp [ht])]
  rw [hleft,hright] at he
  have hh := ha _ hs
  rw [pairIndex,if_pos hju] at hh
  rcases hh with h1|h1
  · rcases h1.2.2 with hfree|hpartner
    · omega
    · have hi : 3*(h+j+1)-3*h = pairIndex h l := by
        rw [pairIndex,if_neg (show ¬ l < h by omega)]
        omega
      rw [hi,ht] at hpartner
      contradiction
  · omega

/-- Residue bands, allowing a controlled first-swapped/second-default overlap. -/
theorem middle_bands_dep {h j : ℤ} {sw : ℤ → Bool} (_hh : 1 ≤ h)
    (ha : admissibleDependent h sw) (hj : 0 ≤ j) (hu : j < 2*h) :
    (j < h ∧ sw (pairIndex h j) = false ∧ 5*h+1 ≤ middle h sw j ∧ middle h sw j ≤ 6*h) ∨
    (j < h ∧ sw (pairIndex h j) = true ∧ 2*h+2 ≤ middle h sw j ∧ middle h sw j ≤ 5*h-1) ∨
    (h ≤ j ∧ j < 2*h-1 ∧ sw (pairIndex h j) = false ∧
      2*h+1 ≤ middle h sw j ∧ middle h sw j ≤ 3*h-1) ∨
    (h ≤ j ∧ j < 2*h-1 ∧ sw (pairIndex h j) = true ∧
      7*h+3 ≤ middle h sw j ∧ middle h sw j < 8*h+1) ∨
    (j = 2*h-1 ∧ middle h sw j = 2*h) := by
  by_cases h1 : j < h
  · cases hs : sw (pairIndex h j)
    · left
      refine ⟨h1,rfl,?_,?_⟩ <;> simp only [middle,if_pos h1,hs,Bool.false_eq_true,if_false] <;> omega
    · right; left
      refine ⟨h1,rfl,?_,?_⟩ <;> simp only [middle,if_pos h1,hs,if_true] <;> omega
  · by_cases h2 : j = 2*h-1
    · right; right; right; right
      exact ⟨h2,by rw [middle,if_neg h1,if_pos h2]⟩
    · cases hs : sw (pairIndex h j)
      · right; right; left
        refine ⟨by omega,by omega,rfl,?_,?_⟩ <;> simp only [middle,if_neg h1,if_neg h2,hs,Bool.false_eq_true,if_false] <;> omega
      · right; right; right; left
        have ht := swapped_second_dep ha (by omega) (by omega) hs
        refine ⟨by omega,by omega,rfl,?_,?_⟩ <;> simp only [middle,if_neg h1,if_neg h2,hs,if_true] <;> omega

theorem middle_range_dep {h j : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissibleDependent h sw) (hj : 0 ≤ j) (hu : j < 2*h) :
    2*h ≤ middle h sw j ∧ middle h sw j < 8*h+1 := by
  rcases middle_bands_dep hh ha hj hu with h1|h1|h1|h1|h1 <;> omega

theorem middle_inj_dep {h j l : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissibleDependent h sw) (hj : 0 ≤ j) (hju : j < 2*h)
    (hl : 0 ≤ l) (hlu : l < 2*h) (he : middle h sw j = middle h sw l) : j=l := by
  rcases middle_bands_dep hh ha hj hju with h1|h1|h1|h1|h1 <;>
    rcases middle_bands_dep hh ha hl hlu with h2|h2|h2|h2|h2 <;>
    try omega
  · simp only [middle,if_pos h1.1,if_pos h2.1,h1.2.1,h2.2.1,
      Bool.false_eq_true,if_false] at he
    omega
  · simp only [middle,if_pos h1.1,if_pos h2.1,h1.2.1,h2.2.1,if_true] at he
    omega
  · exact False.elim (dependent_cross_neq ha hj h1.1 h2.1 h2.2.1 h1.2.1 h2.2.2.1 he)
  · exact False.elim (dependent_cross_neq ha hl h2.1 h1.1 h1.2.1 h2.2.1 h1.2.2.1 he.symm)
  · simp only [middle,if_neg (show ¬ j<h by omega),if_neg (show ¬ l<h by omega),
      if_neg (show j≠2*h-1 by omega),if_neg (show l≠2*h-1 by omega),
      h1.2.2.1,h2.2.2.1,Bool.false_eq_true,if_false] at he
    omega
  · simp only [middle,if_neg (show ¬ j<h by omega),if_neg (show ¬ l<h by omega),
      if_neg (show j≠2*h-1 by omega),if_neg (show l≠2*h-1 by omega),
      h1.2.2.1,h2.2.2.1,if_true] at he
    omega

theorem label_range_dep {h q : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissibleDependent h sw) (hq : 0 ≤ q) (hu : q < 4*h) :
    0 ≤ label h sw q ∧ label h sw q < 8*h+1 := by
  unfold label
  split
  · omega
  · have := middle_range_dep hh ha (j:=q/2) (by omega) (by omega)
    omega

/-- All 4h actual cycle vertex representatives are pairwise distinct. -/
theorem label_inj_dep {h q r : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissibleDependent h sw) (hq : 0 ≤ q) (hqu : q < 4*h)
    (hr : 0 ≤ r) (hru : r < 4*h)
    (he : label h sw q = label h sw r) : q = r := by
  unfold label at he
  by_cases h1 : q%2=0 <;> by_cases h2 : r%2=0
  · rw [if_pos h1,if_pos h2] at he
    omega
  · rw [if_pos h1,if_neg h2] at he
    have := middle_range_dep hh ha (j:=r/2) (by omega) (by omega)
    omega
  · rw [if_neg h1,if_pos h2] at he
    have := middle_range_dep hh ha (j:=q/2) (by omega) (by omega)
    omega
  · rw [if_neg h1,if_neg h2] at he
    have := middle_inj_dep hh ha (j:=q/2) (l:=r/2) (by omega) (by omega) (by omega) (by omega) he
    omega

#print axioms admissible_implies_dependent
#print axioms swapped_second_dep
#print axioms swapped_closing_false_dep
#print axioms dependent_cross_neq
#print axioms middle_bands_dep
#print axioms middle_range_dep
#print axioms middle_inj_dep
#print axioms label_range_dep
#print axioms label_inj_dep
end EvenEPG
