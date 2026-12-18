/- SPDX-License-Identifier: MIT
Adapted from YOUTH368, Steinerberger28Dim3.lean. Allow arbitrary annulus thickness. -/
import Steinerberger28Dim3
import VarianceComparison
open MeasureTheory Set Metric VarianceCut VarianceDThree
open scoped ENNReal
namespace PaperThree
theorem annulus_bound
    (α : Measure Space) [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    (hA : (∫ z : Space, ‖z‖^2 ∂α) = 1) :
    ∀ R : ℝ, 1 < R → innerSpaceMean α α ≤ R+1/3+(R-1) := by
  intro R hR
  let ν := normalizedAnnulus R
  let P := distancePotential ν

  let _ : IsProbabilityMeasure ν := normalized_annulus_probability hR
  have hα₁ : Integrable (fun z : Space => ‖z‖) α := by
    apply ((integrable_const (1:ℝ)).add h₂).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun z => ?_)
    change ‖‖z‖‖ ≤ 1+‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  have hyIn {z : Space} (hz : z ∈ annulus R) : ‖z‖ < R := by
    simpa only [mem_ball, dist_zero_right] using hz.1
  have hyOut {z : Space} (hz : z ∈ annulus R) : 1 ≤ ‖z‖ :=
    le_of_not_gt (fun h => hz.2 (by simpa only [mem_ball, dist_zero_right] using h))
  have hν₁ : Integrable (fun z : Space => ‖z‖) ν := by
    apply (integrable_const R).mono' (by fun_prop)
    filter_upwards [normalized_annulus_ae (R := R)] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hyIn hz).le
  have hP (x : Space) : P x = shellProfile R ‖x‖ := normalized_annulus_potential hR x
  have hP1 : P (axis 1) = shellA R+shellB R := by
    rw [hP, norm_axis, abs_one, shellProfile_one hR]
  have hb (z : Space) : P z ≤ shellA R+shellB R*‖z‖^2 := by
    rw [hP]; exact shellProfile_upper hR _
  have hUpper : (∫ z : Space, P z ∂α) ≤ shellA R+shellB R := by
    have hh := integral_mono_ae (integrable_distancePotential α ν hα₁ hν₁)
      ((integrable_const (shellA R)).add (h₂.const_mul (shellB R)))
      (Filter.Eventually.of_forall hb)
    change (∫ z : Space, P z ∂α) ≤ ∫ z : Space, shellA R + shellB R * ‖z‖^2 ∂α at hh
    rw [MeasureTheory.integral_add (integrable_const _) (h₂.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, probReal_univ, one_smul, hA, mul_one] at hh
    exact hh
  have hLowerAE : ∀ᵐ z ∂ν, shellA R+shellB R-(R-1) ≤ P z := by
    filter_upwards [normalized_annulus_ae (R := R)] with z hz
    have hnorm : ‖z‖-1 ≤ R-1 := by linarith [hyIn hz]
    have hds : dist (axis 1) (axis ‖z‖) = ‖z‖-1 := by
      rw [dist_eq_norm]
      change ‖axis 1-toSpace (0,‖z‖)‖ = ‖z‖-1
      rw [norm_axis_sub_toSpace]
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hyOut hz)), neg_sub]
    have hLip := (potential_lipschitz ν hν₁).dist_le_mul (axis 1) (axis ‖z‖)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hds] at hLip
    change |P (axis 1)-P (axis ‖z‖)| ≤ ‖z‖-1 at hLip
    have hEq : P (axis ‖z‖) = P z := by
      rw [hP, hP, norm_axis, abs_of_nonneg (norm_nonneg _)]
    rw [hEq, hP1] at hLip
    linarith [le_abs_self (shellA R + shellB R - P z)]
  have hLower : shellA R+shellB R-(R-1) ≤ (∫ z : Space, P z ∂ν) := by
    have hi := integral_mono_ae (integrable_const _) (integrable_distancePotential ν ν hν₁ hν₁) hLowerAE
    rw [MeasureTheory.integral_const, probReal_univ, one_smul] at hi
    exact hi
  have hdef := distance_mean_deficit α ν hα₁ hν₁
  rw [← potential_integral ν ν hν₁ hν₁] at hdef
  change innerSpaceMean α α - (∫ z : Space, P z ∂ν) ≤
    2 * ((∫ z : Space, P z ∂α) - (∫ z : Space, P z ∂ν)) at hdef
  have hfin : innerSpaceMean α α ≤ R+1/3+(R-1) := by
    calc
      innerSpaceMean α α ≤
          2*(∫ z : Space, P z ∂α) - (∫ z : Space, P z ∂ν) := by linarith only [hdef]
      _ ≤ shellA R + shellB R + (R-1) := by linarith only [hUpper,hLower]
      _ ≤ R+1/3+(R-1) := add_le_add (add_le_add (shellA_le_self hR) (shellB_le_third hR)) le_rfl
  exact hfin

theorem sharp_three
    (α : Measure Space) [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    (hA : 0 < ∫ z : Space, ‖z‖^2 ∂α) :
    (innerSpaceMean α α)^2 ≤ (16/9)*(∫ z : Space, ‖z‖^2 ∂α) := by
  let a := ∫ z : Space, ‖z‖^2 ∂α
  let t := Real.sqrt a
  let g (z : Space) := t⁻¹ • z
  let β := α.map g
  have ht : 0 < t := Real.sqrt_pos.2 hA
  have hsq : t^2 = a := Real.sq_sqrt hA.le
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure β := α.isProbabilityMeasure_map hg.aemeasurable
  have hb₂ : Integrable (fun z : Space => ‖z‖^2) β :=
    finite_second_moment_map_positive_smul α (inv_pos.mpr ht) h₂
  have hbA : (∫ z : Space, ‖z‖^2 ∂β) = 1 := by
    rw [show β = α.map g from rfl, integral_map hg.aemeasurable (by fun_prop)]
    change (∫ z : Space, ‖t⁻¹ • z‖^2 ∂α) = _
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow,
      MeasureTheory.integral_const_mul, inv_pow]
    change (t^2)⁻¹ * a = 1
    rw [← hsq]
    exact inv_mul_cancel₀ (pow_ne_zero _ ht.ne')
  have hm : innerSpaceMean β β ≤ 4/3 := by
    by_contra! h
    have hh := annulus_bound β hb₂ hbA (1+(innerSpaceMean β β-4/3)/4) (by linarith)
    linarith
  rw [show innerSpaceMean β β = t⁻¹*innerSpaceMean α α from
    innerSpaceMean_map_positive_smul α (inv_pos.mpr ht), ← div_eq_inv_mul] at hm
  have h := (div_le_iff₀ ht).mp hm
  have hm0 : 0 ≤ innerSpaceMean α α := integral_nonneg (fun _ => norm_nonneg _)
  have hm' : (innerSpaceMean α α)^2 ≤ ((4/3)*t)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (4/3)*t+innerSpaceMean α α by positivity)]
  rw [mul_pow, hsq] at hm'
  nlinarith


theorem strict_comparison
    {α : Measure Space} (hα : CenteredCappedLaw (ENNReal.ofReal (4*Real.pi/3))⁻¹ α)
    (hne : α ≠ normalizedBallThree) :
    pairDistanceVariance normalizedBallThree < pairDistanceVariance α := by
  let ν := normalizedBallThree
  let ω := (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)
  let B := ball (0:Space) 1
  let A : ℝ := ∫ z : Space, ‖z‖^2 ∂α
  let M := innerSpaceMean α α
  let P := distancePotential ν
  let hν := normalized_ball_three_centered_capped
  let _ : IsProbabilityMeasure α := hα.probability
  let _ : IsProbabilityMeasure ν := hν.probability
  have hB : ν = ω.restrict B := by simp [ν, ω, B, normalizedBallThree]
  let _ : IsProbabilityMeasure (ω.restrict B) := hB ▸ hν.probability
  have hν₂ : Integrable (fun z : Space => ‖z‖^2) ν := hν.h₂
  have hs : (∫ z : Space, ‖z‖^2 ∂ν) = 3/5 := by
    change (∫ z : Space, ‖z‖^2 ∂normalizedBallThree) = 3/5
    rw [radial_moment_normalized_ball_three]
    norm_num
  have hm : innerSpaceMean ν ν = 36/35 := normalized_ball_three_pair_mean
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hA : 3/5 ≤ A := by
    have h := capped_integral_ge_restrict_of_threshold B isOpen_ball.measurableSet hα.cap
        (fun x : Space => ‖x‖^2) 1 hα.h₂ (hB ▸ hν₂)
        (fun z hz => by
          have hh : ‖z‖ < 1 := by simpa only [B, mem_ball, dist_zero_right] using hz
          nlinarith [norm_nonneg z])
        (fun z hz => by
          have hh : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (by simpa only [B, mem_ball, dist_zero_right] using h))
          nlinarith)
    rwa [← hB, hs] at h
  have hpA := integrable_distancePotential α ν hα.firstMoment hν.firstMoment
  have hpN := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have hScore (z : Space) : P z = profile ‖z‖ := normalized_ball_three_potential z
  have hPN : Integrable (fun z : Space => (9/10:ℝ)*‖z‖^2-2*P z) (ω.restrict B) := by
    rw [← hB]
    exact (hν₂.const_mul _).sub (hpN.const_mul _)
  have hlin := capped_integral_ge_restrict_of_threshold B isOpen_ball.measurableSet hα.cap
    (fun z : Space => (9/10:ℝ)*‖z‖^2 - 2 * P z) (-3/2)
    ((hα.h₂.const_mul (9/10:ℝ)).sub (hpA.const_mul 2))
    hPN
    (fun z hz => by
      rw [hScore]
      have hh : ‖z‖ < 1 := by simpa only [B,mem_ball,dist_zero_right] using hz
      exact (profile_score_compare ‖z‖ (norm_nonneg z)).1 hh.le)
    (fun z hz => by
      rw [hScore]
      have hh : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (by simpa only [B,mem_ball,dist_zero_right] using h))
      exact (profile_score_compare ‖z‖ (norm_nonneg z)).2 hh)
  rw [← hB, MeasureTheory.integral_sub (hν₂.const_mul _) (hpN.const_mul _),
    MeasureTheory.integral_sub (hα.h₂.const_mul _) (hpA.const_mul _)] at hlin
  simp only [MeasureTheory.integral_const_mul, hs] at hlin
  have hd := distance_mean_deficit_strict α ν hα.firstMoment hν.firstMoment hne
  have hdef : M-(36/35) < (9/10)*(A-3/5) := by
    rw [hm] at hd
    change M - 36/35 < _ at hd
    change (9/10)*(3/5)-2*(∫ z : Space, P z ∂ν) ≤
      (9/10)*A-2*(∫ z : Space, P z ∂α) at hlin
    linarith
  change pairDistanceVariance ν < pairDistanceVariance α
  unfold pairDistanceVariance
  rw [centered_pair_square ν hν.firstMoment hν.h₂ hν.centered,
    centered_pair_square α hα.firstMoment hα.h₂ hα.centered, hs, hm]
  change 2*(3/5)-(36/35:ℝ)^2 < 2*A-M^2
  have hl := sharp_three α hα.h₂ (by change 0 < A; linarith)
  change M^2 ≤ 16/9*A at hl
  rcases hA.eq_or_lt with he|he
  · nlinarith [mul_lt_mul_of_pos_right hdef (show 0 < M+36/35 by linarith)]
  have hi := VarianceComparison.dimension_three (sub_pos.mpr he) hM (by linarith) (by linarith)
  linarith

#print axioms strict_comparison
#print axioms annulus_bound
#print axioms sharp_three
#print axioms VarianceDThree.profile_score_compare
#print axioms VarianceDThree.normalized_three_ball_strict_optimum
end PaperThree
