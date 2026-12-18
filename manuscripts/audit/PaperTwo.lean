/- SPDX-License-Identifier: MIT
Adapted from YOUTH368, Steinerberger28Planar.lean. -/
import Steinerberger28Planar
import VarianceComparison
open MeasureTheory Set Metric VarianceCut
open scoped ENNReal
noncomputable section
namespace PaperTwo
def disk : Measure ℂ := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)

theorem estimates (α : Measure ℂ) (hα : CenteredCappedLaw (ENNReal.ofReal Real.pi)⁻¹ α)
    (hne : α ≠ disk) :
    innerSpaceMean α α - 128/(45*Real.pi) < (∫ z : ℂ, ‖z‖^2 ∂α) - 1/2 ∧
    (innerSpaceMean α α)^2 ≤ Real.pi^2/6*(∫ z : ℂ, ‖z‖^2 ∂α) := by
  let c := (ENNReal.ofReal Real.pi)⁻¹
  let S : Set ℂ := closedBall 0 1
  let ν : Measure ℂ := (c • (volume : Measure ℂ)).restrict S
  have hν := planar_normalized_disk_centered_capped
  let _ : IsProbabilityMeasure α := hα.probability
  let _ : IsProbabilityMeasure ν := hν.probability
  let A := ∫ z : ℂ, ‖z‖^2 ∂α
  let M := innerSpaceMean α α
  let m := innerSpaceMean ν ν
  let P := distancePotential ν
  let T := 1-2*P 1
  have hsecond : (∫ z : ℂ, ‖z‖^2 ∂ν) = 1/2 := planar_disk_second_reference hν
  have hm : m = 128/(45*Real.pi) := by
    have he := DiskMeanProof.unitDisk_exact_mean
    rw [DiskMeanProof.unitDisk_to_normalized] at he
    exact he
  have hrad (z : ℂ) : P z = P (‖z‖ • (1:ℂ)) :=
    potential_eq_of_norm_eq ν (planar_disk_cap_invariant c) (by simp)
  have hin (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z‖^2 - 2 * P z ≤ T := by
    have h := planar_disk_potential_minus_quadratic_antitone hν ‖z‖ 1 (norm_nonneg z) hz
    change P ((1:ℝ) • (1:ℂ)) - 1^2/2 ≤ P (‖z‖ • (1:ℂ)) - ‖z‖^2/2 at h
    rw [one_smul, ← hrad] at h
    change ‖z‖^2 - 2 * P z ≤ 1 - 2 * P 1
    linarith
  have hout (z : ℂ) (hz : 1 < ‖z‖) : T ≤ ‖z‖^2 - 2 * P z := by
    have h := planar_disk_potential_minus_quadratic_antitone hν 1 ‖z‖ zero_le_one hz.le
    change P (‖z‖ • (1:ℂ)) - ‖z‖^2/2 ≤ P ((1:ℝ) • (1:ℂ)) - 1^2/2 at h
    rw [one_smul, ← hrad] at h
    change 1 - 2 * P 1 ≤ ‖z‖^2 - 2 * P z
    linarith

  have hpA := integrable_distancePotential α ν hα.firstMoment hν.firstMoment
  have hpN := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have hlin := capped_integral_ge_restrict_of_threshold S isClosed_closedBall.measurableSet hα.cap
    (fun z : ℂ => ‖z‖^2 - 2 * distancePotential ν z) T (hα.h₂.sub (hpA.const_mul 2))
    (hν.h₂.sub (hpN.const_mul 2))
    (fun z hz => hin z (by simpa [S, mem_closedBall, dist_zero_right] using hz))
    (fun z hz => hout z (lt_of_not_ge (fun h => hz (by simpa [S, mem_closedBall, dist_zero_right] using h))))
  rw [integral_sub hν.h₂ (hpN.const_mul 2), integral_sub hα.h₂ (hpA.const_mul 2),
    integral_const_mul, integral_const_mul, hsecond] at hlin
  have hdef := distance_mean_deficit_strict α ν hα.firstMoment hν.firstMoment hne
  change M - m < _ at hdef
  have hdef' : M - m < A - 1/2 := by dsimp [A]; linarith

  refine ⟨by rw [← hm]; exact hdef',?_⟩
  have h2 : MemLp (fun z : ℂ => ‖z‖) 2 α := by
    apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1
    simpa [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_natCast] using hα.h₂
  have h := DistanceVarianceGini.gini_complex_centered α h2 hα.centered
  rw [centered_pair_square α hα.firstMoment hα.h₂ hα.centered] at h
  unfold innerSpaceMean
  linarith

theorem strict_comparison (α : Measure ℂ) (hα : CenteredCappedLaw (ENNReal.ofReal Real.pi)⁻¹ α)
    (hne : α ≠ disk) :
    1-VarianceComparison.m2^2 < pairDistanceVariance α := by
  let _ := hα.probability
  let h := (∫ z : ℂ, ‖z‖^2 ∂α) - 1/2
  let x := innerSpaceMean α α
  have hx : 0 ≤ x := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨hs,hl⟩ := estimates α hα hne
  change x - VarianceComparison.m2 < h at hs
  have ht : 0 ≤ h := by
    have hv := planar_normalized_disk_centered_capped
    let _ := hv.probability
    have hq := capped_integral_ge_restrict_of_threshold (closedBall (0:ℂ) 1)
      isClosed_closedBall.measurableSet hα.cap (fun z : ℂ => ‖z‖^2) 1 hα.h₂ hv.h₂
      (fun z hz => by have hh : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
                      nlinarith [norm_nonneg z])
      (fun z hz => by have hh : 1 < ‖z‖ := by simpa [mem_closedBall] using hz
                      nlinarith)
    rw [planar_disk_second_reference hv] at hq
    exact sub_nonneg.mpr hq
  unfold pairDistanceVariance
  rw [centered_pair_square α hα.firstMoment hα.h₂ hα.centered]
  obtain ⟨hm,hM,_,_⟩ := VarianceComparison.two_means
  change 1-VarianceComparison.m2^2 < 2*(∫ z : ℂ, ‖z‖^2 ∂α) - x^2
  by_cases hu : h ≤ 0.01
  · have hmul := mul_lt_mul_of_pos_right hs (show 0 < x+VarianceComparison.m2 by linarith)
    have hc : x+VarianceComparison.m2 ≤ 2 := by linarith
    unfold h at *
    nlinarith only [hmul,mul_le_mul_of_nonneg_left hc ht]
  · have hc : Real.pi^2/6 ≤ (1.645:ℝ) := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
    have hg := VarianceComparison.large_sign hc (by norm_num)
      (le_of_not_ge hu) (b := 1/2) (by norm_num) (by norm_num) hm.le (by norm_num)
    change x^2 ≤ _ at hl
    unfold h at hg
    linarith

#print axioms strict_comparison
#print axioms estimates
#print axioms VarianceCut.planar_disk_potential_minus_quadratic_antitone
#print axioms VarianceCut.planar_normalized_disk_optimality
end PaperTwo
