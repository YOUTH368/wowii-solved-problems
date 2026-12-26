/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
set_option warningAsError true
namespace OddEPG

def aIndex (r j : ℤ) : ℤ := if j  <  r then j else j+1
def bIndex (r j : ℤ) : ℤ := if j+1  <  r then j+1 else j+2

def ordinaryMiddle (k : ℤ) (sw : ℤ → Bool) (i j : ℤ) : ℤ :=
  if sw i then j-1+2*i else 4*k+1+j-2*i

theorem aIndex_bounds (r j : ℤ) :
    j  ≤  aIndex r j ∧ aIndex r j  ≤  j+1 := by
  unfold aIndex
  split  <;>  omega

theorem bIndex_bounds (r j : ℤ) :
    j+1  ≤  bIndex r j ∧ bIndex r j  ≤  j+2 := by
  unfold bIndex
  split  <;>  omega

theorem aIndex_gap (r j j' : ℤ) (h : j < j') :
    j'-j  ≤  aIndex r j' - aIndex r j := by
  unfold aIndex
  split  <;>  split  <;>  omega

theorem bIndex_gap (r j j' : ℤ) (h : j < j') :
    j'-j  ≤  bIndex r j' - bIndex r j := by
  unfold bIndex
  split  <;>  split  <;>  omega

/-- Swapped middle labels and ordinary negative-middle residues occupy disjoint intervals. -/
theorem ordinaryMiddle_ranges {k i j : ℤ} (sw : ℤ → Bool)
    (_hk : 3 ≤ k) (hj : 1 ≤ j) (hi : i ≤ k)
    (hg : j ≤ i ∧ i ≤ j+2)
    (hJ : sw i = true → k+3 ≤ 2*i ∧ 4*i ≤ 3*k) :
    (sw i=true ∧ k+3 ≤ ordinaryMiddle k sw i j ∧
      2*ordinaryMiddle k sw i j  <  5*k-1) ∨
    (sw i=false ∧ 3*k-1 ≤ ordinaryMiddle k sw i j ∧
      ordinaryMiddle k sw i j ≤ 4*k) := by
  unfold ordinaryMiddle
  by_cases h : sw i=true
  · left
    rw [if_pos h]
    have hh := hJ h
    exact ⟨h,by omega,by omega⟩
  · right
    have hf : sw i=false := by cases hs : sw i  <;>  simp_all
    rw [if_neg h]
    exact ⟨hf,by omega,by omega⟩

/-- With the index gap condition, any two distinct ordinary middle labels
are distinct, even if one or both were swapped. -/
theorem ordinaryMiddle_distinct {k i i' j j' : ℤ} (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hj : 1 ≤ j) (hjj : j < j') (hi : i ≤ k) (hi' : i' ≤ k)
    (hg : j ≤ i ∧ i ≤ j+2) (hg' : j' ≤ i' ∧ i' ≤ j'+2)
    (hgap : j'-j  ≤  i'-i)
    (hJ : ∀ x, sw x=true → k+3 ≤ 2*x ∧ 4*x ≤ 3*k) :
    ordinaryMiddle k sw i j ≠ ordinaryMiddle k sw i' j' := by
  have h₁ := ordinaryMiddle_ranges sw hk hj hi hg (hJ i)
  have h₂ := ordinaryMiddle_ranges sw hk (show 1 ≤ j' by omega) hi' hg' (hJ i')
  rcases h₁ with h₁|h₁  <;>  rcases h₂ with h₂|h₂
  · unfold ordinaryMiddle
    rw [if_pos h₁.1,if_pos h₂.1]
    omega
  · omega
  · omega
  · unfold ordinaryMiddle
    simp only [h₁.1,h₂.1,Bool.false_eq_true,if_false]
    omega

def aMiddle (k r : ℤ) (sw : ℤ → Bool) (j : ℤ) : ℤ :=
  ordinaryMiddle k sw (aIndex r j) j

def bMiddle (k r : ℤ) (sw : ℤ → Bool) (j : ℤ) : ℤ :=
  ordinaryMiddle k sw (bIndex r j) j

theorem aMiddle_distinct {k r j j' : ℤ} (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hj : 1 ≤ j) (hjj : j < j') (hu : j' < k)
    (hJ : ∀ x, sw x=true → k+3 ≤ 2*x ∧ 4*x ≤ 3*k) :
    aMiddle k r sw j ≠ aMiddle k r sw j' := by
  have h := aIndex_bounds r j
  have h' := aIndex_bounds r j'
  apply ordinaryMiddle_distinct sw hk hj hjj (i:=aIndex r j) (i':=aIndex r j')
    (by omega) (by omega) (by omega) (by omega) (aIndex_gap r j j' hjj) hJ

theorem bMiddle_distinct {k r j j' : ℤ} (sw : ℤ → Bool)
    (hk : 5 ≤ k) (hj : 1 ≤ j) (hjj : j < j') (hu : j' ≤ k-2)
    (hJ : ∀ x, sw x=true → k+3 ≤ 2*x ∧ 4*x ≤ 3*k) :
    bMiddle k r sw j ≠ bMiddle k r sw j' := by
  have h := bIndex_bounds r j
  have h' := bIndex_bounds r j'
  apply ordinaryMiddle_distinct sw (show 3 ≤ k by omega) hj hjj
    (i:=bIndex r j) (i':=bIndex r j')
    (by omega) (by omega) (by omega) (by omega) (bIndex_gap r j j' hjj) hJ

/-- Case A: the ordinary middle labels avoid all ordinary endpoints,
and the final special middle label (5k-1)/2. -/
theorem caseA_separation {k r j : ℤ} (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hr : 4*r=3*(k+1)) (hj : 1 ≤ j) (hu : j < k)
    (hJ : ∀ x, sw x=true → k+3 ≤ 2*x ∧ 4*x ≤ 3*k) :
    k+1 < aMiddle k r sw j ∧ aMiddle k r sw j < 4*k+1 ∧
    aMiddle k r sw j ≠ k+2*r-2 ∧
    k-1 < k+2*r-2 ∧ k+2*r-2 < 4*k+1 ∧
    k+4*r-2=4*k+1 := by
  have h := aIndex_bounds r j
  have hh := ordinaryMiddle_ranges sw hk hj (i:=aIndex r j)
    (by omega) (by omega) (hJ (aIndex r j))
  unfold aMiddle
  rcases hh with hh|hh  <;>  omega

/-- Case B: the ordinary middle labels avoid the three final special
labels k-1, k+1, k+2r, and all ordinary endpoints. -/
theorem caseB_separation {k r j : ℤ} (sw : ℤ → Bool)
    (hk : 5 ≤ k) (hr : 4*r=3*k+1) (hj : 1 ≤ j) (hu : j ≤ k-2)
    (hJ : ∀ x, sw x=true → k+3 ≤ 2*x ∧ 4*x ≤ 3*k) :
    k+1 < bMiddle k r sw j ∧ bMiddle k r sw j < 4*k+1 ∧
    bMiddle k r sw j ≠ k+2*r ∧
    k+1 < k+2*r ∧ k+2*r < 4*k+1 ∧
    k+4*r=4*k+1 := by
  have h := bIndex_bounds r j
  have hh := ordinaryMiddle_ranges sw (show 3 ≤ k by omega) hj (i:=bIndex r j)
    (by omega) (by omega) (hJ (bIndex r j))
  unfold bMiddle
  rcases hh with hh|hh  <;>  omega

#print axioms ordinaryMiddle_ranges
#print axioms ordinaryMiddle_distinct
#print axioms aMiddle_distinct
#print axioms bMiddle_distinct
#print axioms caseA_separation
#print axioms caseB_separation
end OddEPG
