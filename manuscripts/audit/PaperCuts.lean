/- SPDX-License-Identifier: MIT
The cutoffs in the revised comparison table, with k₂ = 1. -/
import VarianceComparison
open VarianceComparison
noncomputable section
namespace PaperCuts

def H (m k : ℝ) := (2-2*m*k)/k^2
def L (b m cSq : ℝ) := (2*b-m^2)/(2-cSq)-b

theorem planar : 0.18 < H m2 1 ∧ L (1/2) m2 (Real.pi^2/6) < 0.008 := by
  obtain ⟨hl,hu,_,_⟩ := two_means
  have hc : Real.pi^2/6 ≤ 1.644942 := by nlinarith [Real.pi_pos,pi_upper]
  constructor
  · unfold H
    norm_num
    linarith
  · unfold L
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by linarith)]
    linarith only [large_sign hc (by norm_num) (le_refl (0.008:ℝ))
      (b:=1/2) (by norm_num) (by norm_num) hl.le (by norm_num)]

theorem three : 0.18 < H (36/35) (9/10) ∧ L (3/5) (36/35) ((4/3)^2) < 0.040 := by
  norm_num [H,L]

theorem four : 0.063 < H m4 (2*(q4-4/5)) ∧ L (2/3) m4 (c4^2) < 0.074 := by
  obtain ⟨hm,hM,hq,hQ,hc⟩ := four_means
  constructor
  · have hk : 0 < 2*(q4-4/5) := by linarith
    unfold H
    rw [lt_div_iff₀ (by positivity)]
    linarith only [small_sign (by linarith : 0 ≤ m4) hM.le hk.le
      (show 2*(q4-4/5) ≤ 2*0.441713 by linarith)
      (by norm_num : (0:ℝ) ≤ 0.063) le_rfl (by norm_num)]
  · unfold L
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by linarith)]
    linarith only [large_sign hc.le (by norm_num) (le_refl (0.074:ℝ))
      (b:=2/3) (by norm_num) (by norm_num) hm.le (by norm_num)]

#print axioms planar
#print axioms three
#print axioms four
end PaperCuts
