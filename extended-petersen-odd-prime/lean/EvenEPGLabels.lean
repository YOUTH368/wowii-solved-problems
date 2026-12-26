/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
namespace EvenEPG

/-- Allowed positions in the two blocks of the even-parameter rainbow walk. -/
def admissible (h : ℤ) (sw : ℤ → Bool) : Prop :=
  ∀ i, sw i = true →
    (h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i) ∨
    (2 ≤ i ∧ i ≤ h ∧ 2*h+2 < 3*i)

/-- Pair index at zero-based rank j, including the closing special pair i=1. -/
def pairIndex (h j : ℤ) : ℤ := if j < h then h+j+1 else 2*h-j

/-- Residue representative of the intermediate vertex of the j-th pair. -/
def middle (h : ℤ) (sw : ℤ → Bool) (j : ℤ) : ℤ :=
  if j < h then (if sw (pairIndex h j) then 2*h+3*j+2 else 6*h-j)
  else if j = 2*h-1 then 2*h
  else if sw (pairIndex h j) then 4*h+3*j+3 else 4*h-j-1

/-- Residue representative at the q-th vertex of the walk (0 ≤ q < 4h). -/
def label (h : ℤ) (sw : ℤ → Bool) (q : ℤ) : ℤ :=
  if q % 2 = 0 then q/2 else middle h sw (q/2)

theorem pairIndex_bounds {h j : ℤ} (_hh : 1 ≤ h) (hj : 0 ≤ j) (hu : j < 2*h) :
    1 ≤ pairIndex h j ∧ pairIndex h j ≤ 2*h := by
  unfold pairIndex
  split <;> omega

theorem pairIndex_inj {h j l : ℤ} (hj : 0 ≤ j) (_hju : j < 2*h)
    (hl : 0 ≤ l) (_hlu : l < 2*h) (he : pairIndex h j = pairIndex h l) : j = l := by
  unfold pairIndex at he
  split at he <;> split at he <;> omega

theorem pairIndex_surj {h i : ℤ} (_hh : 1 ≤ h) (hi : 1 ≤ i) (hu : i ≤ 2*h) :
    ∃ j, 0 ≤ j ∧ j < 2*h ∧ pairIndex h j = i := by
  by_cases hs : h < i
  · refine ⟨i-h-1,by omega,by omega,?_⟩
    unfold pairIndex
    rw [if_pos (by omega)]
    omega
  · refine ⟨2*h-i,by omega,by omega,?_⟩
    unfold pairIndex
    rw [if_neg (by omega)]
    omega

/-- The two block ranges of an enabled swap, indexed by rank. -/
theorem swapped_first {h j : ℤ} {sw : ℤ → Bool} (ha : admissible h sw)
    (hj : 0 ≤ j) (hu : j < h) (hs : sw (pairIndex h j) = true) :
    4*h+1 ≤ 3*(h+j+1) := by
  have ht := ha _ hs
  rw [pairIndex, if_pos hu] at ht
  omega

theorem swapped_second {h j : ℤ} {sw : ℤ → Bool} (ha : admissible h sw)
    (hj : h ≤ j) (_hu : j < 2*h-1) (hs : sw (pairIndex h j) = true) :
    2*h+2 < 3*(2*h-j) := by
  have ht := ha _ hs
  rw [pairIndex,if_neg (by omega)] at ht
  omega

theorem swapped_closing_false {h : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissible h sw) : sw 1 = false := by
  cases hs : sw 1
  · rfl
  · have := ha 1 hs
    omega

/-- Exact residue bands; the four ordinary bands and closing singleton are disjoint. -/
theorem middle_bands {h j : ℤ} {sw : ℤ → Bool} (_hh : 1 ≤ h)
    (ha : admissible h sw) (hj : 0 ≤ j) (hu : j < 2*h) :
    (j < h ∧ sw (pairIndex h j) = false ∧ 5*h+1 ≤ middle h sw j ∧ middle h sw j ≤ 6*h) ∨
    (j < h ∧ sw (pairIndex h j) = true ∧ 3*h ≤ middle h sw j ∧ middle h sw j ≤ 5*h-1) ∨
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
      have ht := swapped_first ha hj h1 hs
      refine ⟨h1,rfl,?_,?_⟩ <;> simp only [middle,if_pos h1,hs,if_true] <;> omega
  · by_cases h2 : j = 2*h-1
    · right; right; right; right
      exact ⟨h2,by rw [middle,if_neg h1,if_pos h2]⟩
    · cases hs : sw (pairIndex h j)
      · right; right; left
        refine ⟨by omega,by omega,rfl,?_,?_⟩ <;> simp only [middle,if_neg h1,if_neg h2,hs,Bool.false_eq_true,if_false] <;> omega
      · right; right; right; left
        have ht := swapped_second ha (by omega) (by omega) hs
        refine ⟨by omega,by omega,rfl,?_,?_⟩ <;> simp only [middle,if_neg h1,if_neg h2,hs,if_true] <;> omega

theorem middle_range {h j : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissible h sw) (hj : 0 ≤ j) (hu : j < 2*h) :
    2*h ≤ middle h sw j ∧ middle h sw j < 8*h+1 := by
  rcases middle_bands hh ha hj hu with h1|h1|h1|h1|h1 <;> omega

theorem middle_inj {h j l : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissible h sw) (hj : 0 ≤ j) (hju : j < 2*h)
    (hl : 0 ≤ l) (hlu : l < 2*h) (he : middle h sw j = middle h sw l) : j=l := by
  rcases middle_bands hh ha hj hju with h1|h1|h1|h1|h1 <;>
    rcases middle_bands hh ha hl hlu with h2|h2|h2|h2|h2 <;>
    try omega
  · simp only [middle,if_pos h1.1,if_pos h2.1,h1.2.1,h2.2.1,
      Bool.false_eq_true,if_false] at he
    omega
  · simp only [middle,if_pos h1.1,if_pos h2.1,h1.2.1,h2.2.1,if_true] at he
    omega
  · simp only [middle,if_neg (show ¬ j<h by omega),if_neg (show ¬ l<h by omega),
      if_neg (show j≠2*h-1 by omega),if_neg (show l≠2*h-1 by omega),
      h1.2.2.1,h2.2.2.1,Bool.false_eq_true,if_false] at he
    omega
  · simp only [middle,if_neg (show ¬ j<h by omega),if_neg (show ¬ l<h by omega),
      if_neg (show j≠2*h-1 by omega),if_neg (show l≠2*h-1 by omega),
      h1.2.2.1,h2.2.2.1,if_true] at he
    omega

theorem label_range {h q : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissible h sw) (hq : 0 ≤ q) (hu : q < 4*h) :
    0 ≤ label h sw q ∧ label h sw q < 8*h+1 := by
  unfold label
  split
  · omega
  · have := middle_range hh ha (j:=q/2) (by omega) (by omega)
    omega

/-- All 4h actual cycle vertex representatives are pairwise distinct. -/
theorem label_inj {h q r : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissible h sw) (hq : 0 ≤ q) (hqu : q < 4*h)
    (hr : 0 ≤ r) (hru : r < 4*h)
    (he : label h sw q = label h sw r) : q = r := by
  unfold label at he
  by_cases h1 : q%2=0 <;> by_cases h2 : r%2=0
  · rw [if_pos h1,if_pos h2] at he
    omega
  · rw [if_pos h1,if_neg h2] at he
    have := middle_range hh ha (j:=r/2) (by omega) (by omega)
    omega
  · rw [if_neg h1,if_pos h2] at he
    have := middle_range hh ha (j:=q/2) (by omega) (by omega)
    omega
  · rw [if_neg h1,if_neg h2] at he
    have := middle_inj hh ha (j:=q/2) (l:=r/2) (by omega) (by omega) (by omega) (by omega) he
    omega

#print axioms pairIndex_bounds
#print axioms pairIndex_inj
#print axioms pairIndex_surj
#print axioms swapped_first
#print axioms swapped_second
#print axioms swapped_closing_false
#print axioms middle_bands
#print axioms middle_range
#print axioms middle_inj
#print axioms label_range
#print axioms label_inj
end EvenEPG
