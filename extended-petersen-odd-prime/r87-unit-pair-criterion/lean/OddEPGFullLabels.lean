/- SPDX-License-Identifier: MIT -/
import OddEPGArithmetic
set_option warningAsError true
namespace OddEPG

/-- A wider admissible-swap predicate expressed directly in ordinary pair rank. -/
def WideA (k r : ℤ) (sw : ℤ → Bool) : Prop :=
  ∀ j, 1   ≤   j → j  <  k → sw (aIndex r j)=true →
    k+5   ≤   3*aIndex r j ∧ j-1+2*aIndex r j ≠ k+2*r-2
def WideB (k r : ℤ) (sw : ℤ → Bool) : Prop :=
  ∀ j, 1   ≤   j → j   ≤   k-2 → sw (bIndex r j)=true →
    k+5   ≤   3*bIndex r j ∧ j-1+2*bIndex r j ≠ k+2*r

theorem aMiddle_wide_range {k r j : ℤ} (sw : ℤ → Bool)
    (_hk : 3   ≤   k) (hr : 4*r=3*(k+1)) (hj : 1   ≤   j) (hu : j < k)
    (hW : WideA k r sw) :
    k+1  <  aMiddle k r sw j ∧ aMiddle k r sw j  <  4*k+1 ∧
    aMiddle k r sw j ≠ k+2*r-2 ∧
    (sw (aIndex r j)=true → aMiddle k r sw j  <  3*k) ∧
    (sw (aIndex r j)=false → 3*k   ≤   aMiddle k r sw j) := by
  have h := aIndex_bounds r j
  change (∀ j, 1   ≤   j → j  <  k → sw (aIndex r j)=true → _) at hW
  unfold aMiddle ordinaryMiddle
  by_cases hs : sw (aIndex r j)=true
  · have hh := hW j hj hu hs
    rw [if_pos hs]
    refine ⟨by omega,by omega,hh.2,fun _ => by omega,?_⟩
    intro hf; rw [hs] at hf; contradiction
  · rw [if_neg hs]
    refine ⟨by omega,by omega,by omega,fun hq => False.elim (hs hq),fun _ => by omega⟩

theorem bMiddle_wide_range {k r j : ℤ} (sw : ℤ → Bool)
    (_hk : 5   ≤   k) (hr : 4*r=3*k+1) (hj : 1   ≤   j) (hu : j  ≤  k-2)
    (hW : WideB k r sw) :
    k+1  <  bMiddle k r sw j ∧ bMiddle k r sw j  <  4*k+1 ∧
    bMiddle k r sw j ≠ k+2*r ∧
    (sw (bIndex r j)=true → bMiddle k r sw j  <  3*k-1) ∧
    (sw (bIndex r j)=false → 3*k-1   ≤   bMiddle k r sw j) := by
  have h := bIndex_bounds r j
  unfold bMiddle ordinaryMiddle
  by_cases hs : sw (bIndex r j)=true
  · have hh := hW j hj hu hs
    rw [if_pos hs]
    refine ⟨by omega,by omega,hh.2,fun _ => by omega,?_⟩
    intro hf; rw [hs] at hf; contradiction
  · rw [if_neg hs]
    refine ⟨by omega,by omega,by omega,fun hq => False.elim (hs hq),fun _ => by omega⟩

theorem aMiddle_wide_distinct {k r j j' : ℤ} (sw : ℤ → Bool)
    (hk : 3  ≤  k) (hr : 4*r=3*(k+1)) (hj : 1  ≤  j) (hjj : j < j') (hu : j' < k)
    (hW : WideA k r sw) : aMiddle k r sw j ≠ aMiddle k r sw j' := by
  have h₁ := aMiddle_wide_range sw hk hr hj (show j < k by omega) hW
  have h₂ := aMiddle_wide_range sw hk hr (show 1  ≤  j' by omega) hu hW
  have hg := aIndex_gap r j j' hjj
  cases hs : sw (aIndex r j)  <;>  cases hs' : sw (aIndex r j')
  · unfold aMiddle ordinaryMiddle
    simp only [hs,hs',Bool.false_eq_true,if_false]
    omega
  · have := h₁.2.2.2.2 hs
    have := h₂.2.2.2.1 hs'
    omega
  · have := h₁.2.2.2.1 hs
    have := h₂.2.2.2.2 hs'
    omega
  · unfold aMiddle ordinaryMiddle
    simp only [hs,hs',if_true]
    omega

theorem bMiddle_wide_distinct {k r j j' : ℤ} (sw : ℤ → Bool)
    (hk : 5  ≤  k) (hr : 4*r=3*k+1) (hj : 1  ≤  j) (hjj : j < j') (hu : j'  ≤  k-2)
    (hW : WideB k r sw) : bMiddle k r sw j ≠ bMiddle k r sw j' := by
  have h₁ := bMiddle_wide_range sw hk hr hj (show j  ≤  k-2 by omega) hW
  have h₂ := bMiddle_wide_range sw hk hr (show 1  ≤  j' by omega) hu hW
  have hg := bIndex_gap r j j' hjj
  cases hs : sw (bIndex r j)  <;>  cases hs' : sw (bIndex r j')
  · unfold bMiddle ordinaryMiddle
    simp only [hs,hs',Bool.false_eq_true,if_false]
    omega
  · have := h₁.2.2.2.2 hs
    have := h₂.2.2.2.1 hs'
    omega
  · have := h₁.2.2.2.1 hs
    have := h₂.2.2.2.2 hs'
    omega
  · unfold bMiddle ordinaryMiddle
    simp only [hs,hs',if_true]
    omega

def aLabel (k r : ℤ) (sw : ℤ → Bool) (q : ℤ) : ℤ :=
  if q=2*k-1 then k+2*r-2 else if q%2=0 then q/2 else aMiddle k r sw ((q+1)/2)

def bLabel (k r : ℤ) (sw : ℤ → Bool) (q : ℤ) : ℤ :=
  if q=2*k-3 then k-1 else if q=2*k-2 then k+1 else
  if q=2*k-1 then k+2*r else if q%2=0 then q/2 else bMiddle k r sw ((q+1)/2)

/-- Every label in Case A is a valid representative modulo 4k+1. -/
theorem aLabel_range {k r q : ℤ} (sw : ℤ → Bool)
    (hk : 3  ≤  k) (hr : 4*r=3*(k+1)) (h0 : 0  ≤  q) (h1 : q < 2*k)
    (hW : WideA k r sw) : 0  ≤  aLabel k r sw q ∧ aLabel k r sw q < 4*k+1 := by
  unfold aLabel
  split
  · omega
  · split
    · omega
    · have h := aMiddle_wide_range sw hk hr (j:=(q+1)/2) (by omega) (by omega) hW
      omega

theorem bLabel_range {k r q : ℤ} (sw : ℤ → Bool)
    (hk : 5  ≤  k) (hr : 4*r=3*k+1) (h0 : 0  ≤  q) (h1 : q < 2*k)
    (hW : WideB k r sw) : 0  ≤  bLabel k r sw q ∧ bLabel k r sw q < 4*k+1 := by
  unfold bLabel
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · have h := bMiddle_wide_range sw hk hr (j:=(q+1)/2) (by omega) (by omega) hW
          omega

theorem aLabel_distinct {k r q q' : ℤ} (sw : ℤ → Bool)
    (hk : 3  ≤  k) (hr : 4*r=3*(k+1)) (h0 : 0  ≤  q) (hlt : q < q')
    (h1 : q' < 2*k) (hW : WideA k r sw) : aLabel k r sw q ≠ aLabel k r sw q' := by
  have hn : q ≠ 2*k-1 := by omega
  by_cases hs : q'=2*k-1
  · simp only [aLabel,if_neg hn,if_pos hs]
    split
    · omega
    · exact (aMiddle_wide_range sw hk hr (j:=(q+1)/2) (by omega) (by omega) hW).2.2.1
  · simp only [aLabel,if_neg hn,if_neg hs]
    by_cases he : q%2=0 <;> by_cases he' : q'%2=0
    · rw [if_pos he,if_pos he']; omega
    · rw [if_pos he,if_neg he']
      have h := aMiddle_wide_range sw hk hr (j:=(q'+1)/2) (by omega) (by omega) hW
      omega
    · rw [if_neg he,if_pos he']
      have h := aMiddle_wide_range sw hk hr (j:=(q+1)/2) (by omega) (by omega) hW
      omega
    · rw [if_neg he,if_neg he']
      exact aMiddle_wide_distinct sw hk hr (j:=(q+1)/2) (j':=(q'+1)/2)
        (by omega) (by omega) (by omega) hW

theorem bLabel_ordinary {k r q : ℤ} (sw : ℤ → Bool) (h : q  ≤  2*k-4) :
    bLabel k r sw q = if q%2=0 then q/2 else bMiddle k r sw ((q+1)/2) := by
  simp only [bLabel,if_neg (show q≠2*k-3 by omega),if_neg (show q≠2*k-2 by omega),
    if_neg (show q≠2*k-1 by omega)]

theorem bLabel_special1 (k r : ℤ) (sw : ℤ → Bool) :
    bLabel k r sw (2*k-3)=k-1 := by simp [bLabel]
theorem bLabel_special2 (k r : ℤ) (sw : ℤ → Bool) :
    bLabel k r sw (2*k-2)=k+1 := by simp [bLabel]
theorem bLabel_special3 (k r : ℤ) (sw : ℤ → Bool) :
    bLabel k r sw (2*k-1)=k+2*r := by simp [bLabel]

theorem bLabel_distinct {k r q q' : ℤ} (sw : ℤ → Bool)
    (hk : 5  ≤  k) (hr : 4*r=3*k+1) (h0 : 0  ≤  q) (hlt : q < q')
    (h1 : q' < 2*k) (hW : WideB k r sw) : bLabel k r sw q ≠ bLabel k r sw q' := by
  by_cases hOrd' : q'  ≤  2*k-4
  · rw [bLabel_ordinary sw (show q ≤ 2*k-4 by omega),bLabel_ordinary sw hOrd']
    by_cases he : q%2=0 <;> by_cases he' : q'%2=0
    · rw [if_pos he,if_pos he']; omega
    · rw [if_pos he,if_neg he']
      have h := bMiddle_wide_range sw hk hr (j:=(q'+1)/2) (by omega) (by omega) hW
      omega
    · rw [if_neg he,if_pos he']
      have h := bMiddle_wide_range sw hk hr (j:=(q+1)/2) (by omega) (by omega) hW
      omega
    · rw [if_neg he,if_neg he']
      exact bMiddle_wide_distinct sw hk hr (j:=(q+1)/2) (j':=(q'+1)/2)
        (by omega) (by omega) (by omega) hW
  · have hS' : q'=2*k-3 ∨ q'=2*k-2 ∨ q'=2*k-1 := by omega
    by_cases hOrd : q ≤ 2*k-4
    · rw [bLabel_ordinary sw hOrd]
      by_cases he : q%2=0
      · rw [if_pos he]
        rcases hS' with hS'|hS'|hS' <;> rw [hS']
        all_goals first | rw [bLabel_special1] | rw [bLabel_special2] | rw [bLabel_special3]
        all_goals omega
      · rw [if_neg he]
        have h := bMiddle_wide_range sw hk hr (j:=(q+1)/2) (by omega) (by omega) hW
        rcases hS' with hS'|hS'|hS' <;> rw [hS']
        all_goals first | rw [bLabel_special1] | rw [bLabel_special2] | rw [bLabel_special3]
        all_goals omega
    · have hS : (q=2*k-3 ∧ q'=2*k-2) ∨ (q=2*k-3 ∧ q'=2*k-1) ∨ (q=2*k-2 ∧ q'=2*k-1) := by omega
      rcases hS with ⟨hS,hS'⟩|⟨hS,hS'⟩|⟨hS,hS'⟩ <;> rw [hS,hS']
      · rw [bLabel_special1,bLabel_special2]; omega
      · rw [bLabel_special1,bLabel_special3]; omega
      · rw [bLabel_special2,bLabel_special3]; omega

#print axioms aLabel_distinct
#print axioms bLabel_distinct
#print axioms aMiddle_wide_range
#print axioms bMiddle_wide_range
#print axioms aMiddle_wide_distinct
#print axioms bMiddle_wide_distinct
#print axioms aLabel_range
#print axioms bLabel_range
end OddEPG
