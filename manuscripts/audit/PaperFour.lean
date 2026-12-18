import PaperSphere
import VarianceComparison
open MeasureTheory VarianceCut VarianceDFour
noncomputable section
namespace PaperFour

theorem overlap (μ : Measure Space) (hc : CenteredCappedLaw capFour μ)
    (hh : 0.06 ≤ (∫ x : Space, ‖x‖^2 ∂μ) - 2/3) :
    innerSpaceMean μ μ ≤ 16384/(4725*Real.pi) +
      0.879*((∫ x : Space, ‖x‖^2 ∂μ) - 2/3) := by
  have hm : innerSpaceMean normalizedBallFour normalizedBallFour = 16384/(4725*Real.pi) := normalized_ball_four_pair_mean
  by_cases he : μ = normalizedBallFour
  · rw [he, hm]
    rw [he] at hh
    linarith
  have h := (absolute_competing_law_mean_deficit_four μ hc he ballProfileFour
    ballProfileFour_represents ballProfileFour_concave ballProfileFour_quantitative).2.2
  change innerSpaceMean μ μ - innerSpaceMean normalizedBallFour normalizedBallFour < 2*(ballProfileFour 1-ballProfileFour 0)*((∫ x : Space, ‖x‖^2 ∂μ)-2/3)-(1/32)*(((∫ x : Space, ‖x‖^2 ∂μ)-2/3)/4-1/192) at h
  rw [hm,ballProfileFour_zero,ballProfileFour_one] at h
  have hq : 2048/(525*Real.pi) ≤ (124177:ℝ)/100000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Real.pi_gt_d6]
  nlinarith only [h,hh,mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ (∫ x : Space, ‖x‖^2 ∂μ) - 2/3 by linarith)]

open VarianceComparison

theorem strict_comparison (μ : Measure Space) (hc : CenteredCappedLaw capFour μ)
    (hne : μ ≠ normalizedBallFour) :
    pairDistanceVariance normalizedBallFour < pairDistanceVariance μ := by
  let _ := hc.probability
  let _ := normalized_sphere_four_probability
  let Q := ∫ z : Space, ‖z‖^2 ∂μ
  let h := Q-2/3
  let x := innerSpaceMean μ μ
  have hx : 0 ≤ x := integral_nonneg (fun _ => norm_nonneg _)
  have hm : innerSpaceMean normalizedBallFour normalizedBallFour = m4 := normalized_ball_four_pair_mean
  have hb := absolute_competing_law_mean_deficit_four μ hc hne ballProfileFour
    ballProfileFour_represents ballProfileFour_concave ballProfileFour_quantitative
  have hh : 0 < h := hb.1
  have hs : x - innerSpaceMean normalizedBallFour normalizedBallFour <
      2*(ballProfileFour 1-ballProfileFour 0)*h := hb.2.1
  rw [hm,ballProfileFour_one,ballProfileFour_zero] at hs
  change x-m4 < 2*(q4-4/5)*h at hs
  have hq : 0 < Q := by unfold h at hh; linarith
  have hpos : 0 < c4 := by unfold c4; positivity
  have hg := variance_lower_from_sphere_reference (by rw [finrank_space]) μ normalizedSphereFour
    hc.firstMoment hc.h₂ hc.centered hq normalized_sphere_four_invariant
    normalized_sphere_four_ae_unit hpos PaperSphere.exact_mean.le
  have hv : pairDistanceVariance μ = 2*Q-x^2 := by
    unfold pairDistanceVariance
    rw [centered_pair_square μ hc.firstMoment hc.h₂ hc.centered]
  rw [hv] at hg
  change (2/c4^2-1)*x^2 ≤ 2*Q-x^2 at hg
  have hl : x^2 ≤ c4^2*(2/3+h) := by
    field_simp at hg
    unfold h
    linarith
  rw [normalized_ball_four_variance_value,hv]
  change 4/3-m4^2 < 2*Q-x^2
  suffices hi : x^2 < m4^2+2*h by unfold h at hi; linarith
  obtain ⟨hlm,hu,hql,hqu,hc4⟩ := four_means
  by_cases hsmall : h ≤ 0.063
  · exact small hh hx (show x ≤ m4+2*(q4-4/5)*h by linarith)
      (small_sign (by linarith) hu.le (by linarith)
        (show 2*(q4-4/5) ≤ 2*0.441713 by linarith) hh.le hsmall (by norm_num))
  by_cases hbig : 0.074 ≤ h
  · exact large hl (large_sign hc4.le (by norm_num) hbig (by norm_num) (by norm_num) hlm.le (by norm_num))
  have ho : x ≤ m4+0.879*h := overlap μ hc (show 0.06 ≤ h by linarith)
  exact small hh hx ho (by linarith only [hu,hbig])

#print axioms strict_comparison
#print axioms overlap
#print axioms VarianceDFour.normalized_ball_four_unique_centered_minimizer
end PaperFour
