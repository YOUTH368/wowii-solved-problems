/- SPDX-License-Identifier: MIT -/
import PaperAttain
open MeasureTheory VarianceCut PaperCompact
open scoped ENNReal
noncomputable section
namespace PaperVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem any_competitor {c : ℝ≥0∞} {α ν : Measure E} [IsProbabilityMeasure ν]
    (ha : CenteredCappedLaw c α)
    (hmin : ∀ μ : Measure E, CenteredCappedLaw c μ →
      pairDistanceVariance α ≤ pairDistanceVariance μ)
    (hc : ν ≤ c • volume) (h2 : Integrable (fun x : E => ‖x‖^2) ν) :
    (∫ x, (‖x‖^2 - 2 * innerSpaceMean α α * distancePotential α x) ∂α) ≤
      (∫ x, (‖x‖^2 - 2 * innerSpaceMean α α * distancePotential α x) ∂ν) := by
  let _ := ha.probability
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hm := L.continuous.measurable
  let _ := ν.isProbabilityMeasure_map hm.aemeasurable
  have h1 : Integrable (fun z : E => ‖z‖) ν := by
    apply ((integrable_const (1:ℝ) (μ:=ν)).add h2).mono' (by fun_prop)
    filter_upwards [] with z
    change ‖‖z‖‖ ≤ 1+‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  have hcap : ν.map L ≤ c • volume := by
    calc
      _ ≤ (c • (volume : Measure E)).map L := Measure.map_mono hc hm
      _ = _ := by rw [Measure.map_smul,L.measurePreserving.map_eq]
  have hsq : Integrable (fun x : E => ‖x‖^2) (ν.map L) := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    change Integrable (fun z : E => ‖L z‖^2) ν
    simpa only [LinearIsometryEquiv.norm_map] using h2
  have hc' : CenteredCappedLaw c (midpointLaw ν (ν.map L)) := by
    refine ⟨inferInstance, ?_, integrable_midpointLaw h2 hsq, ?_⟩
    · apply Measure.le_iff.2
      intro s hs
      simp only [midpointLaw,Measure.smul_apply,Measure.add_apply,smul_eq_mul]
      calc
        _ ≤ (2:ℝ≥0∞)⁻¹ * (c * volume s + c * volume s) := by
          gcongr
          · exact Measure.le_iff.1 hc s hs
          · exact Measure.le_iff.1 hcap s hs
        _ = _ := by rw [← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
    · have hu : Integrable (fun z : E => z) ν :=
        (integrable_norm_iff continuous_id.aestronglyMeasurable).1 h1
      have hv : Integrable (fun z : E => z) (ν.map L) := by
        apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
        exact hu.neg
      rw [integral_midpointLaw hu hv,integral_map hm.aemeasurable (by fun_prop)]
      change (2:ℝ)⁻¹ • ((∫ x, x ∂ν) + (∫ x, -x ∂ν)) = 0
      rw [integral_neg,add_neg_cancel,smul_zero]
  let F := fun x : E => ‖x‖^2 - 2 * innerSpaceMean α α * distancePotential α x
  have hf : Integrable F ν := h2.sub ((integrable_distancePotential ν α h1 ha.firstMoment).const_mul _)
  have he : F ∘ L = F := by
    funext x
    simp only [Function.comp_apply,F,LinearIsometryEquiv.norm_map,
      potential_isometry α L (pair_variance_minimizer_rotation_invariant ha hmin L)]
  have hi : Integrable F (ν.map L) := by
    apply (integrable_map_measure (show Continuous F from (continuous_norm.pow 2).sub ((potential_lipschitz α ha.firstMoment).continuous.const_mul _)).aestronglyMeasurable hm.aemeasurable).2
    rwa [he]
  have h := pair_variance_minimizer_first_variation ha hc' hmin
  have hh : (∫ x, F x ∂midpointLaw ν (ν.map L)) = ∫ x, F x ∂ν := by
    rw [integral_midpointLaw hf hi,integral_map hm.aemeasurable hi.1]
    change (2:ℝ)⁻¹ • ((∫ x, F x ∂ν) + (∫ x, (F ∘ L) x ∂ν)) = _
    rw [he,smul_eq_mul]
    ring
  exact h.trans_eq hh

theorem rest_energy (P : ProbabilityMeasure E)
    (h2 : Integrable (fun x : E => ‖x‖^2) (P : Measure E)) (a : ℝ) :
    (∫ p : E × E, (dist p.1 p.2-a)^2 ∂(P : Measure E).prod P) = pairDistanceVariance (P : Measure E) + (innerSpaceMean (P : Measure E) (P : Measure E)-a)^2 := by
  let μ : Measure E := P
  let _ : IsProbabilityMeasure μ := P.prop
  have h1 : Integrable (fun z : E => ‖z‖) μ := by
    apply ((integrable_const (1:ℝ) (μ:=μ)).add h2).mono' (by fun_prop)
    filter_upwards [] with z
    change ‖‖z‖‖ ≤ 1+‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  change Integrable (fun x : E => ‖x‖^2) μ at h2
  have hd : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) := by
    apply ((h1.comp_fst μ).add (h1.comp_snd μ)).mono' (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact norm_sub_le _ _
  have hd2 : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) (μ.prod μ) := by
    apply (((h2.comp_fst μ).const_mul 2).add ((h2.comp_snd μ).const_mul 2)).mono'
      (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2 ^ 2‖ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le p.1 p.2
    rw [← dist_eq_norm] at h
    nlinarith [dist_nonneg (x := p.1) (y := p.2), norm_nonneg p.1, norm_nonneg p.2,
      sq_nonneg (‖p.1‖ - ‖p.2‖)]

  have he (p : E × E) : (dist p.1 p.2-a)^2 =
      (dist p.1 p.2 ^ 2 - (2*a) * dist p.1 p.2) + a^2 := by ring
  simp_rw [he]
  have HI := integral_add (hd2.sub (hd.const_mul (2*a))) (integrable_const (a^2))
  simp only [Pi.sub_apply] at HI
  rw [HI, integral_sub hd2 (hd.const_mul (2*a)), MeasureTheory.integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, pairDistanceVariance,innerSpaceMean,dist_eq_norm]
  ring

theorem rest_unique (P : ProbabilityMeasure E)
    (h2 : Integrable (fun x : E => ‖x‖^2) (P : Measure E)) (a : ℝ) :
    (∫ p : E × E, (dist p.1 p.2-a)^2 ∂(P : Measure E).prod P) ≤ pairDistanceVariance (P : Measure E) ↔
    a = innerSpaceMean (P : Measure E) (P : Measure E) := by
  rw [rest_energy P h2 a,add_le_iff_nonpos_right]
  constructor
  · intro h
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))).symm
  · intro h; rw [h,sub_self]; norm_num

#print axioms rest_unique
#print axioms any_competitor
end PaperVariation
