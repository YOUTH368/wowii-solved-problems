import BandBase

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal Pointwise
namespace VarianceDGeFive
open VarianceCut


variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]
  [FiniteDimensional ℝ Space] [MeasurableSpace Space] [BorelSpace Space] [Nontrivial Space]

local notation "dimₑ" => Module.finrank ℝ Space


omit [Nontrivial Space] in
theorem unit_volume_pos : 0 < (volume : Measure Space) (ball 0 1) :=
  isOpen_ball.measure_pos volume ⟨0, by simp⟩

omit [Nontrivial Space] in
theorem unit_volume_lt_top : (volume : Measure Space) (ball 0 1) < ∞ := measure_ball_lt_top

noncomputable def unitCap (Space : Type*) [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]
    [FiniteDimensional ℝ Space] [MeasurableSpace Space] [BorelSpace Space] : ℝ≥0∞ :=
  ((volume : Measure Space) (ball 0 1))⁻¹



noncomputable def unitBallLaw (Space : Type*) [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]
    [FiniteDimensional ℝ Space] [MeasurableSpace Space] [BorelSpace Space] : Measure Space :=
  (unitCap Space) • (volume : Measure Space).restrict (ball 0 1)



omit [Nontrivial Space] in
theorem unit_ball_law_probability : IsProbabilityMeasure (unitBallLaw Space) := by
  constructor
  rw [unitBallLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, unitCap]
  exact ENNReal.inv_mul_cancel (unit_volume_pos (Space := Space)).ne' (unit_volume_lt_top (Space := Space)).ne

omit [Nontrivial Space] in
theorem unit_ball_law_ae :
    ∀ᵐ p ∂(unitBallLaw Space), p ∈ ball (0:Space) 1 := by
  rw [unitBallLaw, ← Measure.restrict_smul]
  exact ae_restrict_mem isOpen_ball.measurableSet

omit [Nontrivial Space] in
theorem unit_ball_law_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    (unitBallLaw Space).map L = (unitBallLaw Space) := by
  let B : Set Space := ball 0 1
  let ω := (unitCap Space) • (volume : Measure Space)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hν : (unitBallLaw Space) = ω.restrict B := by
    simp [unitBallLaw, ω, B]
  rw [hν]
  apply Measure.ext
  intro T hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isOpen_ball.measurableSet)]
  congr 1
  ext z
  simp [B, mem_ball, dist_zero_right]


omit [Nontrivial Space] in
theorem unit_ball_law_as_restrict :
    (unitBallLaw Space) = ((unitCap Space) • (volume : Measure Space)).restrict (ball 0 1) := by
  rw [unitBallLaw, Measure.restrict_smul]

omit [Nontrivial Space] in
theorem volume_ball_scale {r : ℝ} (hr : 0 < r) :
    (volume : Measure Space) (ball 0 r) = ENNReal.ofReal (r^dimₑ)*((volume : Measure Space) (ball 0 1)) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr]

omit [Nontrivial Space] in
theorem unit_ball_dilate_map {r : ℝ} (hr : 0 < r) :
    (unitBallLaw Space).map (fun x : Space => r • x) =
      (ENNReal.ofReal (r^dimₑ)⁻¹) • (((unitCap Space) • (volume : Measure Space)).restrict (ball 0 r)) := by
  let g (x : Space) := r • x
  let ω := (unitCap Space) • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' ball (0:Space) r = ball 0 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, g, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h
      exact (mul_lt_mul_iff_of_pos_left hr).mp (by simpa only [mul_one] using h)
    · intro h
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hr).mpr h
  have hscale : ω.map g = (ENNReal.ofReal (r^dimₑ)⁻¹) • ω := by
    unfold ω g
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne',
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), smul_comm]
  rw [unit_ball_law_as_restrict (Space := Space)]
  change (ω.restrict (ball 0 1)).map g = _
  rw [← Measure.restrict_smul, ← hscale]
  ext T hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet)]

omit [Nontrivial Space] in
theorem innerSpaceMean_smul_dilation (α : Measure Space) [IsProbabilityMeasure α]
    {t : ℝ} (ht : 0 < t) :
    innerSpaceMean (α.map (fun z : Space => t • z)) (α.map (fun z : Space => t • z)) =
      t*innerSpaceMean α α := by
  let g (z : Space) := t • z
  have hg : Measurable g := by unfold g; fun_prop
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  change innerSpaceMean (α.map g) (α.map g) = _
  unfold innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop)]
  have hdist (p : Space × Space) : ‖g p.1-g p.2‖ = t*‖p.1-p.2‖ := by
    change ‖t • p.1-t • p.2‖ = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  change (∫ p : Space × Space, ‖g p.1-g p.2‖ ∂α.prod α) = _
  simp_rw [hdist, MeasureTheory.integral_const_mul]

omit [Nontrivial Space] in
theorem unit_ball_law_first_moment :
    Integrable (fun x : Space => ‖x‖) (unitBallLaw Space) := by
  let _ := unit_ball_law_probability (Space := Space)
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards [unit_ball_law_ae] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (show ‖x‖ < 1 by simpa only [mem_ball, dist_zero_right] using hx).le

omit [Nontrivial Space] in
theorem unit_ball_law_endpoint_gap {r : ℝ} (hr : 1 < r) (e : Space) (he : ‖e‖ = 1) :
    (r-1)*innerSpaceMean (unitBallLaw Space) (unitBallLaw Space) ≤
      2*(1-(r^dimₑ)⁻¹)*(distancePotential (unitBallLaw Space) e - innerSpaceMean (unitBallLaw Space) (unitBallLaw Space) + r-1) := by
  let μ : Measure Space := unitBallLaw Space
  let g (x : Space) := r • x
  let ν := μ.map g
  let ω := (unitCap Space) • (volume : Measure Space)
  let P := distancePotential μ
  let A := ball (0:Space) r \ ball 0 1
  let m : ℝ := innerSpaceMean μ μ
  let rD := r^dimₑ
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrD : 0 < rD := pow_pos hr0 _
  let _ : IsProbabilityMeasure μ := unit_ball_law_probability (Space := Space)
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hg.aemeasurable
  have hμ : Integrable (fun x : Space => ‖x‖) μ := unit_ball_law_first_moment
  have hν : Integrable (fun x : Space => ‖x‖) ν := by
    change Integrable (fun x : Space => ‖x‖) (μ.map g)
    apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
    change Integrable (fun x : Space => ‖r • x‖) μ
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] using hμ.const_mul r
  have hm : innerSpaceMean μ μ = m := rfl
  have hνm : innerSpaceMean ν ν = r*m := by
    rw [show ν = μ.map (fun x : Space => r • x) from rfl, innerSpaceMean_smul_dilation μ hr0, hm]
  have hdef := distance_mean_deficit ν μ hν hμ
  rw [hνm, hm, potential_integral μ μ hμ hμ, hm] at hdef
  change r*m-m ≤ 2*((∫ x : Space, P x ∂ν)-m) at hdef
  have hvol (t : ℝ) (ht : 0 < t) : ω (ball (0:Space) t) = ENNReal.ofReal (t^dimₑ) := by
    unfold ω
    rw [Measure.smul_apply, smul_eq_mul, volume_ball_scale ht, unitCap]
    rw [mul_left_comm, ENNReal.inv_mul_cancel
      (unit_volume_pos (Space := Space)).ne' (unit_volume_lt_top (Space := Space)).ne, mul_one]
  have hsub : ball (0:Space) 1 ⊆ ball 0 r := ball_subset_ball hr.le
  have hAvol : ω.real A = rD-1 := by
    unfold A
    rw [measureReal_sdiff hsub isOpen_ball.measurableSet (by rw [hvol r hr0]; exact ENNReal.ofReal_ne_top),
      measureReal_def, measureReal_def, hvol r hr0, hvol 1 one_pos]
    simp [ENNReal.toReal_ofReal, hrD.le, rD]
  have hBound (x : Space) (hx : x ∈ A) : P x ≤ P e + r-1 := by
    have hxR : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx.1
    have hx1 : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx.2 (by simpa only [mem_ball,dist_zero_right] using h))
    have hEq : P x = P (‖x‖ • e) := by
      apply potential_eq_of_norm_eq μ unit_ball_law_invariant
      rw [norm_smul, he, Real.norm_of_nonneg (norm_nonneg _), mul_one]
    have hd : dist (‖x‖ • e) e = ‖x‖-1 := by
      rw [dist_eq_norm, show ‖x‖ • e - e = (‖x‖-1) • e by rw [sub_smul,one_smul],
        norm_smul, he,
        Real.norm_of_nonneg (sub_nonneg.mpr hx1), mul_one]
    have hh := (potential_lipschitz μ hμ).dist_le_mul (‖x‖ • e) e
    rw [NNReal.coe_one, one_mul, hd, Real.dist_eq] at hh
    change |P (‖x‖ • e)-P e| ≤ _ at hh
    rw [← hEq] at hh
    linarith [le_abs_self (P x-P e)]
  have hI : IntegrableOn P (ball 0 r) ω := by
    have hc : Continuous P := (potential_lipschitz μ hμ).continuous
    have hi : IntegrableOn P (ball 0 r) (volume : Measure Space) :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    change Integrable P (((unitCap Space) • (volume : Measure Space)).restrict (ball 0 r))
    rw [Measure.restrict_smul]
    exact hi.smul_measure (ENNReal.inv_ne_top.mpr (unit_volume_pos (Space := Space)).ne')
  have hIA : IntegrableOn P A ω := hI.mono_set sdiff_subset
  have hC : Integrable (fun _ : Space => P e+r-1) (ω.restrict A) := by
    let _ : IsFiniteMeasure (ω.restrict (ball 0 r)) := ⟨by
      rw [Measure.restrict_apply_univ,hvol r hr0]; exact ENNReal.ofReal_lt_top⟩
    let _ : IsFiniteMeasure (ω.restrict A) := isFiniteMeasure_of_le _
      (Measure.restrict_mono sdiff_subset le_rfl)
    exact integrable_const _
  have hU : (∫ x in A, P x ∂ω) ≤ (rD-1)*(P e+r-1) := by
    have hh := integral_mono_ae hIA hC
      ((ae_restrict_mem (MeasurableSet.diff isOpen_ball.measurableSet isOpen_ball.measurableSet)).mono
        hBound)
    rw [MeasureTheory.integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, hAvol, smul_eq_mul] at hh
    exact hh
  have hsplit : (∫ x in ball 0 r, P x ∂ω) = (∫ x in A, P x ∂ω) + m := by
    have h := setIntegral_sdiff isOpen_ball.measurableSet hI hsub
    have h1 : (∫ x in ball 0 1, P x ∂ω) = m := by
      rw [← unit_ball_law_as_restrict (Space := Space)]
      exact (potential_integral μ μ hμ hμ).trans hm
    rw [h1] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hνcap : ν = ENNReal.ofReal (rD⁻¹) • ω.restrict (ball 0 r) := unit_ball_dilate_map hr0
  have hνP : (∫ x : Space, P x ∂ν) ≤ (rD⁻¹)*((rD-1)*(P e+r-1)+m) := by
    rw [hνcap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hrD.le),
      smul_eq_mul, hsplit]
    exact mul_le_mul_of_nonneg_left (add_le_add hU le_rfl) (inv_nonneg.mpr hrD.le)
  have htmp : rD⁻¹*((rD-1)*(P e+r-1)+m)-m =
      (1-rD⁻¹)*(P e-m+r-1) := by field_simp [hrD.ne']; ring
  change (r-1)*m ≤ 2*(1-rD⁻¹)*(P e-m+r-1)
  calc
    (r-1)*m = r*m-m := by ring
    _ ≤ 2*((∫ x : Space, P x ∂ν)-m) := hdef
    _ ≤ 2*(rD⁻¹*((rD-1)*(P e+r-1)+m)-m) := by gcongr
    _ = 2*(1-rD⁻¹)*(P e-m+r-1) := by rw [htmp, mul_assoc]


theorem weighted_radial_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Space in ball 0 R, f ‖z‖) =
      ((dimₑ : ℝ) * (volume : Measure Space).real (ball 0 1)) * ∫ u : ℝ in (0:ℝ)..R, u^(dimₑ-1)*f u := by
  let F := (Iio R).indicator f
  have hEq : (∫ z : Space in ball 0 R, f ‖z‖) = ∫ z : Space, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : Space => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:Space) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:Space) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hI : (∫ u : ℝ in Ioi 0, u^(dimₑ-1) * F u) = (∫ u : ℝ in (0:ℝ)..R, u^(dimₑ-1)*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^(dimₑ-1)*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^(dimₑ-1)*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^(dimₑ-1)*F u = (Iio R).indicator (fun u => u^(dimₑ-1)*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring


theorem radial_integral_unit_ball_law (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖ ∂(unitBallLaw Space)) = (dimₑ : ℝ) * (∫ u in (0:ℝ)..1, u^(dimₑ-1)*f u) := by
  rw [unitBallLaw, MeasureTheory.integral_smul_measure, weighted_radial_ball_integral _ zero_le_one]
  rw [unitCap, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  have h : 0 < ((volume : Measure Space) (ball 0 1)).toReal := ENNReal.toReal_pos (unit_volume_pos (Space := Space)).ne' (unit_volume_lt_top (Space := Space)).ne
  field_simp


theorem unit_ball_center_potential :
    distancePotential (unitBallLaw Space) 0 = (dimₑ : ℝ) / ((dimₑ : ℝ) + 1) := by
  unfold distancePotential
  simp only [zero_sub, norm_neg]
  rw [radial_integral_unit_ball_law (fun u : ℝ => u)]
  have hd : 0 < dimₑ := Module.finrank_pos
  simp_rw [← pow_succ, show dimₑ-1+1=dimₑ by omega]
  rw [integral_pow]
  norm_num
  ring
theorem sphere_closedBall_restrict_eq_ball (r : ℝ) :
    (volume : Measure Space).restrict (closedBall (0:Space) r) = volume.restrict (ball 0 r) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (Measure.addHaar_sphere volume (0:Space) r)
    intro x hx
    rw [mem_sphere, dist_zero_right]
    exact le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hx.1)
      (le_of_not_gt (fun h => hx.2 (by simpa only [mem_ball, dist_zero_right] using h)))
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]

theorem unit_ball_law_as_closed_restrict :
    (unitBallLaw Space) = ((unitCap Space) • (volume : Measure Space)).restrict (closedBall 0 1) := by
  rw [unitBallLaw, Measure.restrict_smul, sphere_closedBall_restrict_eq_ball]

omit [Nontrivial Space] in
theorem unitCap_ne_zero : (unitCap Space) ≠ 0 := by
  unfold unitCap
  exact ENNReal.inv_ne_zero.mpr (unit_volume_lt_top (Space := Space)).ne

omit [Nontrivial Space] in
theorem unitCap_lt_top : (unitCap Space) < ∞ := by
  unfold unitCap
  exact ENNReal.inv_lt_top.mpr (unit_volume_pos (Space := Space))

omit [Nontrivial Space] in
theorem unit_ball_law_centered_capped : CenteredCappedLaw (unitCap Space) (unitBallLaw Space) := by
  have hM : ((unitCap Space) • (volume : Measure Space)) (ball 0 1) = 1 := by
    have h := unit_ball_law_probability (Space := Space).measure_univ
    rwa [unit_ball_law_as_restrict, Measure.restrict_apply_univ] at h
  rw [unit_ball_law_as_restrict (Space := Space)]
  exact symmetric_cap_restrict_feasible (unitCap Space) (ball 0 1) isOpen_ball.measurableSet 1
    (fun x hx => (show ‖x‖ < 1 by simpa only [mem_ball, dist_zero_right] using hx).le)
    (fun x => by simp [mem_ball, dist_zero_right]) hM

def SufficientMean (d : ℕ) (m : ℝ) : Prop :=
    1 < 2 * m * (m + m / (2 * (d : ℝ)) - (d : ℝ) / (d + 1))

theorem unit_ball_law_cost_boundary_violated (e : Space) (he : ‖e‖ = 1)
    (hmean : SufficientMean dimₑ (innerSpaceMean (unitBallLaw Space) (unitBallLaw Space))) :
    let μ := (unitBallLaw Space)
    let f (x : Space) := ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x
    f e < f 0 := by
  have hd : 0 < dimₑ := Module.finrank_pos
  have hm : 0 < innerSpaceMean (unitBallLaw Space) (unitBallLaw Space) := innerSpaceMean_pos_of_centeredCappedLaw unit_ball_law_centered_capped
  have h := Steinerberger28.noBall_of_mean dimₑ hd (innerSpaceMean (unitBallLaw Space) (unitBallLaw Space)) (distancePotential (unitBallLaw Space) e) hm
    (fun r hr => by
      rw [inv_pow]
      have hh := unit_ball_law_endpoint_gap hr e he
      nlinarith only [hh])
    hmean
  have h' := lt_of_not_ge h
  intro μ f
  change ‖e‖^2 - 2*innerSpaceMean (unitBallLaw Space) (unitBallLaw Space)*distancePotential (unitBallLaw Space) e <
    ‖(0:Space)‖^2 - 2*innerSpaceMean (unitBallLaw Space) (unitBallLaw Space)*distancePotential (unitBallLaw Space) 0
  rw [he, unit_ball_center_potential]
  norm_num
  linarith only [h']

theorem unit_ball_law_not_minimizer (hd : 4 ≤ dimₑ)
    (hmean : SufficientMean dimₑ (innerSpaceMean (unitBallLaw Space) (unitBallLaw Space))) :
    ¬ (∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
      pairDistanceVariance (unitBallLaw Space) ≤ pairDistanceVariance ν) := by
  intro hmin
  let μ := (unitBallLaw Space)
  let hμ := unit_ball_law_centered_capped (Space := Space)
  let _ : IsProbabilityMeasure μ := hμ.probability
  let ω := (unitCap Space) • (volume : Measure Space)
  obtain ⟨φ,hCont,hProfile⟩ := potential_radial_profile μ hμ.firstMoment unit_ball_law_invariant
  let ψ (s : ℝ) := s - 2*innerSpaceMean μ μ*φ s
  let f (x : Space) := ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x
  have hψ : Continuous ψ := continuous_id.sub (continuous_const.mul hCont)
  have hf : Continuous f := by
    exact (continuous_norm.pow 2).sub
      (continuous_const.mul (potential_lipschitz μ hμ.firstMoment).continuous)
  have hcost (x : Space) : f x = ψ (‖x‖^2) := by
    unfold f ψ
    rw [hProfile x]
  obtain ⟨e, he⟩ := exists_norm_eq Space (show 0 ≤ (1:ℝ) by norm_num)
  let p (s : ℝ) := VarianceKernelAverage.kernelAverage μ (fun w : Space => ‖w‖) (Real.sqrt s • e)
  let K := 2*innerSpaceMean μ μ
  have hK : 0 < K := mul_pos (by norm_num) (innerSpaceMean_pos_of_centeredCappedLaw hμ)
  have hp : StrictConcaveOn ℝ (Ici 0) p :=
    VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius μ hμ.firstMoment
      hd unit_ball_law_invariant e he
  have hEq {s : ℝ} (hs : 0 ≤ s) : ψ s = s-K*p s := by
    have hn : ‖Real.sqrt s • e‖^2 = s := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    have hh := hcost (Real.sqrt s • e)
    unfold f at hh
    rw [hn] at hh
    exact hh.symm
  have hsconv : StrictConvexOn ℝ (Ici 0) ψ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hz := (convex_Ici (0:ℝ)) hx hy ha.le hb.le hab
    have hp' := hp.2 hx hy hxy ha hb hab
    rw [hEq hz, hEq hx, hEq hy]
    simp only [smul_eq_mul] at hp' ⊢
    nlinarith [mul_lt_mul_of_pos_left hp' hK]
  have hcoerce := coercive_adjusted_radial_profile μ hμ.firstMoment ψ hcost
  obtain ⟨τ,hMass,hCompact,hNonempty⟩ :=
    radial_coercive_unit_threshold (E := Space) (unitCap Space) unitCap_lt_top unitCap_ne_zero ψ hψ hcoerce hsconv
  obtain ⟨b,hb⟩ := hCompact.exists_isGreatest hNonempty
  let S := {x : Space | ψ (‖x‖^2) ≤ τ}
  have hS : S = {x : Space | f x ≤ τ} := by
    ext x
    change (ψ (‖x‖^2) ≤ τ ↔ f x ≤ τ)
    rw [hcost x]
  have hSm : MeasurableSet S := by rw [hS]; exact (isClosed_Iic.preimage hf).measurableSet
  have hν := symmetric_cap_restrict_feasible (unitCap Space) S hSm (Real.sqrt b)
    (fun x hx => Real.le_sqrt_of_sq_le (hb.2 ⟨sq_nonneg ‖x‖, hx⟩))
    (fun x => by simp [S]) hMass
  let ν := ω.restrict S
  let _ : IsProbabilityMeasure ν := hν.probability
  have hfa : Integrable f μ := hμ.h₂.sub
    ((integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment).const_mul _)
  have hfb : Integrable f ν := hν.h₂.sub
    ((integrable_distancePotential ν μ hν.firstMoment hμ.firstMoment).const_mul _)
  have hbt := capped_linear_cost_bathtub μ ω S hSm hμ.cap f τ hfa hfb
    (fun x hx => (hcost x).trans_le hx)
    (fun x hx => lt_of_not_ge (fun hh => hx ((hcost x).symm.trans_le hh)))
  have heq := hbt.2 (pair_variance_minimizer_first_variation hμ hν hmin)
  have hsub : ω.restrict {x | f x ≤ τ} = ω.restrict (closedBall 0 1) := by
    rw [← hS, ← heq]
    exact unit_ball_law_as_closed_restrict
  exact (not_lt_of_ge (VarianceHole.center_le_boundary_of_sublevel_eq_unitBall f hf τ
    (unitCap Space) unitCap_ne_zero hsub e he))
    (unit_ball_law_cost_boundary_violated e he hmean)




omit [Nontrivial Space] in
theorem ballLaw_dilate_centeredCap {c : ℝ≥0∞} {α : Measure Space}
    (hα : CenteredCappedLaw c α) {r : ℝ} (hr : 0 < r) :
    CenteredCappedLaw (c*(ENNReal.ofReal (r^dimₑ))⁻¹) (α.map (fun x : Space => r • x)) := by
  let _ := hα.probability
  let g (x : Space) := r • x
  have hg : Measurable g := by unfold g; fun_prop
  change CenteredCappedLaw _ (α.map g)
  refine ⟨α.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · have h := Measure.map_mono hα.cap hg
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne',
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ENNReal.ofReal_inv_of_pos (pow_pos hr _),
      smul_smul] at h
    exact h
  · exact finite_second_moment_map_positive_smul α hr hα.h₂
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    change (∫ x : Space, r • x ∂α) = 0
    rw [MeasureTheory.integral_smul, hα.centered, smul_zero]

theorem no_centered_ball_minimizer_of_mean {c : ℝ≥0∞} {μ : Measure Space}
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 4 ≤ dimₑ) (hmean : SufficientMean dimₑ (innerSpaceMean (unitBallLaw Space) (unitBallLaw Space)))
    {r : ℝ} (hr : 0 < r) :
    μ ≠ (c • (volume : Measure Space)).restrict (closedBall 0 r) := by
  intro hball
  let ω := c • (volume : Measure Space)
  have hball' : μ = ω.restrict (ball 0 r) := by
    rw [hball, Measure.restrict_smul, sphere_closedBall_restrict_eq_ball, ← Measure.restrict_smul]
  let _ := hμ.probability
  have hMass : c*(ENNReal.ofReal (r^dimₑ)*((volume : Measure Space) (ball 0 1))) = 1 := by
    have h := measure_univ (μ := μ)
    rwa [hball', Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, volume_ball_scale hr] at h
  have hVol0 : ((volume : Measure Space) (ball 0 1)) ≠ 0 := (unit_volume_pos (Space := Space)).ne'
  have hpow0 : ENNReal.ofReal (r^dimₑ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have hcap : (unitCap Space)*(ENNReal.ofReal (r^dimₑ))⁻¹ = c := by
    have hm := congrArg (fun t : ℝ≥0∞ => t*(((volume : Measure Space) (ball 0 1)))⁻¹ *
      (ENNReal.ofReal (r^dimₑ))⁻¹) hMass
    calc
      _ = 1 * (((volume : Measure Space) (ball 0 1)))⁻¹ * (ENNReal.ofReal (r^dimₑ))⁻¹ := by simp [unitCap]
      _ = (c*(ENNReal.ofReal (r^dimₑ)*((volume : Measure Space) (ball 0 1)))) *
          (((volume : Measure Space) (ball 0 1)))⁻¹ * (ENNReal.ofReal (r^dimₑ))⁻¹ := hm.symm
      _ = c * (ENNReal.ofReal (r^dimₑ) * (ENNReal.ofReal (r^dimₑ))⁻¹) *
          (((volume : Measure Space) (ball 0 1)) * (((volume : Measure Space) (ball 0 1)))⁻¹) := by ac_rfl
      _ = c := by
        rw [ENNReal.mul_inv_cancel hVol0 (unit_volume_lt_top (Space := Space)).ne,
          ENNReal.mul_inv_cancel hpow0 ENNReal.ofReal_ne_top, mul_one, mul_one]
  have hmap : (unitBallLaw Space).map (fun x : Space => r • x) = μ := by
    rw [unit_ball_dilate_map (Space := Space) hr, Measure.restrict_smul, smul_smul, mul_comm, ENNReal.ofReal_inv_of_pos (pow_pos hr _), hcap,
      ← Measure.restrict_smul, ← hball']
  apply unit_ball_law_not_minimizer hd hmean
  intro β hβ
  let β' := β.map (fun x : Space => r • x)
  have hβ' : CenteredCappedLaw c β' := by
    rw [← hcap]
    exact ballLaw_dilate_centeredCap hβ hr
  have h := hmin β' hβ'
  rw [← hmap] at h
  let _ := hβ.probability
  let _ := unit_ball_law_probability (Space := Space)
  change pairDistanceVariance ((unitBallLaw Space).map (fun x : Space => r • x)) ≤
    pairDistanceVariance (β.map (fun x : Space => r • x)) at h
  rw [pairDistanceVariance_map_positive_smul (unitBallLaw Space) hr,
    pairDistanceVariance_map_positive_smul β hr] at h
  exact (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr)).mp h

/-- Under the sufficient unit ball mean condition, every attained centered minimizer is a concentric
constant-density shell whose inner and outer radii are both positive and distinct. -/
theorem centered_minimizer_shell_positive_hole_of_mean
    {c : ℝ≥0∞} {μ : Measure Space} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 4 ≤ dimₑ) (hmean : SufficientMean dimₑ (innerSpaceMean (unitBallLaw Space) (unitBallLaw Space))) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      μ = (c • (volume : Measure Space)).restrict {x : Space | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  obtain ⟨a,b,ha,hab,hEq⟩ := pair_variance_minimizer_shell_dim_ge_four_pos_width hc hc₀ hμ hmin
    hd
  refine ⟨a,b,lt_of_le_of_ne ha ?_,hab,hEq⟩
  intro hz
  subst a
  have hr : 0 < Real.sqrt b := Real.sqrt_pos.2 hab
  have hset : {x : Space | (0:ℝ) ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} = closedBall 0 (Real.sqrt b) := by
    ext x
    rw [mem_closedBall, dist_zero_right]
    simp only [mem_ofPred_eq, sq_nonneg, true_and]
    exact (Real.le_sqrt (norm_nonneg _) hab.le).symm
  rw [hset] at hEq
  exact no_centered_ball_minimizer_of_mean hμ hmin hd hmean hr hEq



/-- The remaining hypothesis is the identification of the geometric mean with
the Gamma expression. No geometric dilation or boundary hypothesis is needed. -/
theorem centered_minimizer_shell_positive_hole_of_gamma_identity
    {c : ℝ≥0∞} {μ : Measure Space} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 5 ≤ dimₑ) (hId : innerSpaceMean (unitBallLaw Space) (unitBallLaw Space) = Steinerberger28.gammaMean dimₑ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      μ = (c • (volume : Measure Space)).restrict {x : Space | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  apply centered_minimizer_shell_positive_hole_of_mean hc hc₀ hμ hmin (by omega)
  unfold SufficientMean
  rw [hId]
  apply Steinerberger28.sufficient_of_lower dimₑ hd
  refine Steinerberger28.lower_of_recurrence Steinerberger28.gammaMean
    Steinerberger28.gammaMean_one.ge ?_ Steinerberger28.gammaMean_step dimₑ (by omega)
  rw [Steinerberger28.gammaMean_two, le_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_d4]

end VarianceDGeFive
#print axioms VarianceDGeFive.centered_minimizer_shell_positive_hole_of_gamma_identity
#print axioms VarianceDGeFive.unit_ball_law_endpoint_gap
#print axioms VarianceDGeFive.unit_ball_center_potential
#print axioms VarianceDGeFive.centered_minimizer_shell_positive_hole_of_mean

namespace VarianceDGeFive
open VarianceCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translation and Tonelli express the two-point distance mean through
the volume of a lens: no Gamma evaluation or dimension recurrence here. -/
theorem unit_ball_mean_lintegral_overlap :
    ENNReal.ofReal (innerSpaceMean (unitBallLaw E) (unitBallLaw E)) =
    (unitCap E)^2 * ∫⁻ z : E, ENNReal.ofReal ‖z‖ *
       (volume : Measure E) (ball 0 1 ∩ ball (-z) 1) := by
  let B : Set E := ball 0 1
  let v : Measure E := volume
  let μ : Measure E := unitBallLaw E
  let _ : IsProbabilityMeasure μ := unit_ball_law_probability (Space := E)
  let c := unitCap E
  let A : Set (E × E) := Prod.snd ⁻¹' B ∩ (fun p : E × E => p.1 + p.2) ⁻¹' B
  let F : E × E → ℝ≥0∞ := A.indicator (fun p => ENNReal.ofReal ‖p.1‖)
  let f : E × E → ℝ := fun p => ‖p.1-p.2‖
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hA : MeasurableSet A :=
    (measurable_snd hB).inter ((measurable_fst.add measurable_snd) hB)
  have hF : Measurable F := (by fun_prop : Measurable (fun p : E × E => ENNReal.ofReal ‖p.1‖)).indicator hA
  have hI : Integrable f (μ.prod μ) := by
    have h₁ : Integrable (fun x : E => ‖x‖) μ := unit_ball_law_first_moment
    apply ((h₁.comp_fst μ).add (h₁.comp_snd μ)).mono' (by unfold f; fun_prop)
    exact Filter.Eventually.of_forall fun p => by
      change ‖‖p.1-p.2‖‖ ≤ _
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le _ _
  have hprod : μ.prod μ = (c^2) • (v.prod v).restrict (B ×ˢ B) := by
    change (c • v.restrict B).prod (c • v.restrict B) = _
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, smul_smul, pow_two]
  have hcomp : (fun p : E × E => F (p.1 - p.2, p.2)) =
      (B ×ˢ B).indicator (fun p => ENNReal.ofReal (f p)) := by
    ext p
    have he : ((p.1 - p.2,p.2) : E × E) ∈ A ↔ p ∈ B ×ˢ B := by
      simp [A, and_comm]
    by_cases hp : p ∈ B ×ˢ B
    · rw [show F (p.1 - p.2,p.2) = ENNReal.ofReal ‖p.1-p.2‖ from indicator_of_mem (he.mpr hp) _,
        indicator_of_mem hp]
    · rw [show F (p.1 - p.2,p.2) = 0 from indicator_of_notMem (mt he.mp hp) _, indicator_of_notMem hp]
  have hchange := (measurePreserving_sub_prod v v).lintegral_comp hF
  rw [show (fun p : E × E => F (p.1 - p.2, p.2)) =
      (B ×ˢ B).indicator (fun p => ENNReal.ofReal (f p)) from hcomp,
      lintegral_indicator (hB.prod hB)] at hchange
  have hs (z : E) : (∫⁻ y : E, F (z,y) ∂v) = ENNReal.ofReal ‖z‖ * v (B ∩ ball (-z) 1) := by
    have heq : (fun y : E => F (z,y)) =
        (B ∩ ball (-z) 1).indicator (fun _ => ENNReal.ofReal ‖z‖) := by
      ext y
      have he : ((z,y) : E × E) ∈ A ↔ y ∈ B ∩ ball (-z) 1 := by
        simp [A, B, mem_ball, dist_eq_norm, add_comm]
      by_cases hy : y ∈ B ∩ ball (-z) 1
      · rw [show F (z,y) = ENNReal.ofReal ‖z‖ from indicator_of_mem (he.mpr hy) _, indicator_of_mem hy]
      · rw [show F (z,y) = 0 from indicator_of_notMem (mt he.mp hy) _, indicator_of_notMem hy]
    rw [heq, lintegral_indicator_const (hB.inter isOpen_ball.measurableSet)]
  change ENNReal.ofReal (∫ p : E × E, f p ∂μ.prod μ) =
    c^2 * ∫⁻ z : E, ENNReal.ofReal ‖z‖ * v (B ∩ ball (-z) 1) ∂v
  rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun p => norm_nonneg _)),
    hprod, lintegral_smul_measure, smul_eq_mul, hchange, lintegral_prod F hF.aemeasurable]
  simp_rw [hs]

end VarianceDGeFive
#print axioms VarianceDGeFive.unit_ball_mean_lintegral_overlap

namespace VarianceDGeFive
open VarianceCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unit_lens_norm_eq {x y : E} (h : ‖x‖ = ‖y‖) :
    (volume : Measure E) (ball 0 1 ∩ ball x 1) = volume (ball 0 1 ∩ ball y 1) := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x - y} : Set E)).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub h
  have hpre : L ⁻¹' (ball (0:E) 1 ∩ ball y 1) = ball 0 1 ∩ ball x 1 := by
    ext z
    change (L z ∈ ball 0 1 ∧ L z ∈ ball y 1) ↔ _
    rw [← hL]
    simp only [mem_inter_iff, mem_ball, dist_zero_right, L.dist_map, L.norm_map]
  have hv := L.measurePreserving.map_eq
  have hh := congrArg (fun μ : Measure E => μ (ball 0 1 ∩ ball y 1)) hv
  rwa [Measure.map_apply L.continuous.measurable (isOpen_ball.inter isOpen_ball).measurableSet, hpre] at hh

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_lens_empty {z : E} (hz : 2 ≤ ‖z‖) : ball 0 1 ∩ ball z 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro y hy
  have h0 : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy.1
  have h1 : ‖y-z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy.2
  have h2 : ‖z‖ ≤ ‖y‖ + ‖y-z‖ := by
    simpa only [show y-(y-z)=z by abel] using norm_sub_le y (y-z)
  linarith

theorem unit_ball_mean_radial_overlap [Nontrivial E] (e : E) (he : ‖e‖ = 1) :
    innerSpaceMean (unitBallLaw E) (unitBallLaw E) =
      (unitCap E).toReal^2 * ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 1)) *
      ∫ t : ℝ in (0:ℝ)..2, t^(Module.finrank ℝ E - 1) *
         (t * (volume : Measure E).real (ball 0 1 ∩ ball (t • e) 1)) := by
  let v : Measure E := volume
  let B : Set E := ball 0 1
  let N (z : E) := v (B ∩ ball (-z) 1)
  have hNf (z : E) : N z ≠ ∞ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (unit_volume_lt_top (Space := E)))
  have hNm : Measurable N := by
    let A : Set (E × E) := Prod.snd ⁻¹' B ∩ (fun p : E × E => p.1 + p.2) ⁻¹' B
    have hB : MeasurableSet B := isOpen_ball.measurableSet
    have hA : MeasurableSet A :=
      (measurable_snd hB).inter ((measurable_fst.add measurable_snd) hB)
    have hh := measurable_measure_prodMk_left (ν := v) hA
    convert hh using 1
    funext z
    apply congrArg v
    ext y
    simp [A, B, mem_ball, dist_eq_norm, add_comm]
  let f (z : E) := ‖z‖ * (N z).toReal
  have hfm : Measurable f := by
    exact continuous_norm.measurable.mul (ENNReal.measurable_toReal.comp hNm)
  have hfn (z : E) : 0 ≤ f z := by unfold f; positivity
  have hi : (∫ z, f z ∂v) = (∫⁻ z, ENNReal.ofReal ‖z‖ * N z ∂v).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfn) hfm.aestronglyMeasurable]
    simp_rw [f, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal (hNf _)]
  have hmean : 0 ≤ innerSpaceMean (unitBallLaw E) (unitBallLaw E) :=
    integral_nonneg (fun p => norm_nonneg _)
  have hh := congrArg ENNReal.toReal (unit_ball_mean_lintegral_overlap (E := E))
  change (ENNReal.ofReal (innerSpaceMean (unitBallLaw E) (unitBallLaw E))).toReal =
    ((unitCap E)^2 * ∫⁻ z : E, ENNReal.ofReal ‖z‖ * N z ∂v).toReal at hh
  rw [ENNReal.toReal_ofReal hmean, ENNReal.toReal_mul, ENNReal.toReal_pow, ← hi] at hh
  have hsupport : ∀ z : E, f z ≠ 0 → z ∈ ball 0 2 := by
    intro z hz
    by_contra! h
    have hr : 2 ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right] using h
    have he' : B ∩ ball (-z) 1 = ∅ := unit_lens_empty (by simpa using hr)
    exact hz (by simp [f, N, he'])
  have hcut : (∫ z, f z ∂v) = ∫ z in ball 0 2, f z ∂v := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    by_cases hz : z ∈ ball (0:E) 2
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      exact not_not.mp (mt (hsupport z) hz)
  have hrad (z : E) : f z = ‖z‖ * v.real (B ∩ ball (‖z‖ • e) 1) := by
    have hEq := unit_lens_norm_eq (x := -z) (y := ‖z‖ • e)
      (by simp [norm_smul, he])
    simp only [f, N, measureReal_def]
    rw [hEq]
  rw [hh, hcut]
  simp_rw [hrad, v, B]
  rw [weighted_radial_ball_integral (fun t : ℝ =>
    t * (volume : Measure E).real (ball 0 1 ∩ ball (t • e) 1)) (by norm_num : (0:ℝ) ≤ 2)]
  ring

end VarianceDGeFive
#print axioms VarianceDGeFive.unit_ball_mean_radial_overlap

namespace VarianceDGeFive
open scoped Pointwise
variable (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

abbrev SlicedSpace := WithLp 2 (T × ℝ)

abbrev lensAxis : SlicedSpace T := WithLp.toLp 2 (0,1)

omit [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] in
theorem lensAxis_norm : ‖lensAxis T‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (lensAxis T)
  change ‖lensAxis T‖^2 = ‖(0:T)‖^2 + ‖(1:ℝ)‖^2 at h
  exact (sq_eq_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)).mp
    (by simpa only [norm_zero, norm_one, zero_pow (by decide : 2 ≠ 0), one_pow, zero_add] using h)

omit [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] in
theorem lens_slice_cap_mem (s t : ℝ) (hs : 0 ≤ s) (ht : s / 2 ≤ t) (z : T) :
    WithLp.toLp 2 (z,t) ∈ ball (0:SlicedSpace T) 1 ∩ ball (s • lensAxis T) 1 ↔
    t < 1 ∧ z ∈ ball 0 (Real.sqrt (1-t^2)) := by
  have h0 : ‖(WithLp.toLp 2 (z,t) : SlicedSpace T)‖^2 = ‖z‖^2 + t^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z‖^2 + ‖t‖^2 = _
    rw [Real.norm_eq_abs, sq_abs]
  have h1 : ‖(WithLp.toLp 2 (z,t) : SlicedSpace T) - s • lensAxis T‖^2 =
      ‖z‖^2 + (t-s)^2 := by
    rw [lensAxis, ← WithLp.toLp_smul, ← WithLp.toLp_sub,
      show ((z,t) - s • (0,1) : T × ℝ) = (z,t-s) by simp]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z‖^2 + ‖t-s‖^2 = _
    rw [Real.norm_eq_abs, sq_abs]
  have ht0 : 0 ≤ t := by linarith
  have hcompare : (t-s)^2 ≤ t^2 := by nlinarith [mul_nonneg hs (show 0 ≤ 2*t-s by linarith)]
  simp only [mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, Real.lt_sqrt (norm_nonneg z)]
  constructor
  · intro h
    have hx := h.1
    have hh : ‖z‖^2+t^2 < 1 := by rw [← h0]; nlinarith [norm_nonneg (WithLp.toLp 2 (z,t) : SlicedSpace T)]
    exact ⟨by nlinarith [sq_nonneg ‖z‖], by linarith⟩
  · intro h
    have hs0 : ‖(WithLp.toLp 2 (z,t) : SlicedSpace T)‖^2 < 1 := by rw [h0]; linarith [h.2]
    have hs1 : ‖(WithLp.toLp 2 (z,t) : SlicedSpace T) - s • lensAxis T‖^2 < 1 := by
      rw [h1]
      linarith [h.2]
    exact ⟨by nlinarith, by nlinarith⟩

theorem lens_cap_volume (s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure (T × ℝ))
      {p : T × ℝ | s / 2 ≤ p.2 ∧ WithLp.toLp 2 p ∈ ball (0:SlicedSpace T) 1 ∩ ball (s • lensAxis T) 1} =
    ∫⁻ t : ℝ in Ico (s/2) 1, (volume : Measure T) (ball 0 (Real.sqrt (1-t^2))) := by
  let K : Set (T × ℝ) := {p : T × ℝ |
    s / 2 ≤ p.2 ∧ WithLp.toLp 2 p ∈ ball (0:SlicedSpace T) 1 ∩ ball (s • lensAxis T) 1}
  have hK : MeasurableSet K :=
    (measurable_snd measurableSet_Ici).inter
      ((WithLp.prod_continuous_toLp 2 T ℝ).measurable (isOpen_ball.inter isOpen_ball).measurableSet)
  change (volume : Measure (T × ℝ)) K = _
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hK, ← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ico (s/2) 1
  · rw [indicator_of_mem ht]
    congr 1
    ext z
    change ((s/2 ≤ t) ∧ WithLp.toLp 2 (z,t) ∈
      ball (0:SlicedSpace T) 1 ∩ ball (s • lensAxis T) 1) ↔ _
    rw [lens_slice_cap_mem T s t hs ht.1]
    simp [ht.1, ht.2]
  · rw [indicator_of_notMem ht]
    have heq : (fun z : T => (z,t)) ⁻¹' K = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro z hz
      have hp : (s/2 ≤ t) ∧ WithLp.toLp 2 (z,t) ∈
        ball (0:SlicedSpace T) 1 ∩ ball (s • lensAxis T) 1 := hz
      exact ht ⟨hp.1, ((lens_slice_cap_mem T s t hs hp.1 z).mp hp.2).1⟩
    rw [heq, measure_empty]

end VarianceDGeFive
#print axioms VarianceDGeFive.lens_slice_cap_mem
#print axioms VarianceDGeFive.lens_cap_volume

namespace VarianceDGeFive
variable (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

/-- Reflection through the midpoint shows that the lens consists of
two congruent caps, with a null shared hyperplane. -/
theorem lens_volume_twice_cap (s : ℝ) :
    (volume : Measure (SlicedSpace T)) (ball 0 1 ∩ ball (s • lensAxis T) 1) =
      2 * (volume : Measure (T × ℝ))
        {p : T × ℝ | s/2 ≤ p.2 ∧ WithLp.toLp 2 p ∈
          ball (0:SlicedSpace T) 1 ∩ ball (s • lensAxis T) 1} := by
  let g := @WithLp.toLp 2 (T × ℝ)
  let f (p : T × ℝ) : T × ℝ := (-p.1,s-p.2)
  let L : Set (SlicedSpace T) := ball 0 1 ∩ ball (s • lensAxis T) 1
  let D := g ⁻¹' L
  let K := Prod.snd ⁻¹' Ici (s/2) ∩ D
  have hg : MeasurePreserving g (volume : Measure (T × ℝ))
      (volume : Measure (SlicedSpace T)) := WithLp.volume_preserving_toLp T ℝ
  have hf₁ := Measure.measurePreserving_neg (volume : Measure T)
  have hf₂ : MeasurePreserving (fun x : ℝ => s - x) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) s).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hf : MeasurePreserving f (volume : Measure (T × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact hf₁.prod hf₂
  have hLm : MeasurableSet L := isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
  have hKm : MeasurableSet K := (measurable_snd measurableSet_Ici).inter (hg.measurable hLm)
  have hflip (p : T × ℝ) : f p ∈ D ↔ p ∈ D := by
    have h₁ : g (f p) = s • lensAxis T - g p := by
      change WithLp.toLp 2 (-p.1,s-p.2) = s • WithLp.toLp 2 (0,1) - WithLp.toLp 2 p
      rw [← WithLp.toLp_smul, ← WithLp.toLp_sub,
        show (s • (0,1) - p : T × ℝ) = (-p.1,s-p.2) by ext <;> simp]
    change g (f p) ∈ L ↔ g p ∈ L
    rw [h₁]
    simp only [L, mem_inter_iff, mem_ball, dist_eq_norm, sub_zero,
      show s • lensAxis T - g p - s • lensAxis T = -(g p) by abel, norm_neg]
    rw [norm_sub_rev (s • lensAxis T) (g p), and_comm]
  have hu : D = K ∪ f ⁻¹' K := by
    ext p
    change p ∈ D ↔ ((s/2 ≤ p.2) ∧ p ∈ D) ∨ ((s/2 ≤ (f p).2) ∧ f p ∈ D)
    rw [hflip]
    change p ∈ D ↔ (s/2 ≤ p.2 ∧ p ∈ D) ∨ (s/2 ≤ s-p.2 ∧ p ∈ D)
    by_cases h : s / 2 ≤ p.2
    · tauto
    · have h' : s / 2 ≤ s-p.2 := by linarith
      tauto
  have hi : (volume : Measure (T × ℝ)) (K ∩ f ⁻¹' K) = 0 := by
    apply measure_mono_null (t := (univ : Set T) ×ˢ {s/2})
    · intro p hp
      refine ⟨mem_univ _, ?_⟩
      have h₁ : s/2 ≤ p.2 := hp.1.1
      have h₂ : s/2 ≤ s-p.2 := hp.2.1
      simpa using (show p.2 = s/2 by linarith)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
  have hmk : (volume : Measure (T × ℝ)) (f ⁻¹' K) = volume K :=
    hf.measure_preimage hKm.nullMeasurableSet
  change (volume : Measure (SlicedSpace T)) L = _
  rw [← hg.measure_preimage hLm.nullMeasurableSet, show g ⁻¹' L = D from rfl, hu,
      measure_union₀ (hf.measurable hKm).nullMeasurableSet hi, hmk]
  exact (two_mul _).symm

theorem lens_volume_slice (s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure (SlicedSpace T)) (ball 0 1 ∩ ball (s • lensAxis T) 1) =
      2 * (∫⁻ t : ℝ in Ico (s/2) 1, ENNReal.ofReal ((Real.sqrt (1-t^2))^
         Module.finrank ℝ T)) * (volume : Measure T) (ball 0 1) := by
  rw [lens_volume_twice_cap, lens_cap_volume T s hs, mul_assoc]
  congr 1
  let V := (volume : Measure T) (ball 0 1)
  let G (t : ℝ) := ENNReal.ofReal ((Real.sqrt (1-t^2))^Module.finrank ℝ T)
  change (∫⁻ t : ℝ in Ico (s/2) 1, (volume : Measure T) (ball 0 (Real.sqrt (1-t^2)))) =
    (∫⁻ t : ℝ in Ico (s/2) 1, G t) * V
  have hm : Measurable G := by unfold G; fun_prop
  rw [mul_comm, ← lintegral_const_mul V hm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with t ht
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have htR : 0 < Real.sqrt (1-t^2) := Real.sqrt_pos.mpr (by nlinarith [ht.2])
  exact (volume_ball_scale (Space := T) htR).trans (mul_comm _ _)

theorem lens_volume_real_slice (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 2) :
    (volume : Measure (SlicedSpace T)).real (ball 0 1 ∩ ball (s • lensAxis T) 1) =
      2 * (volume : Measure T).real (ball 0 1) *
        (∫ t : ℝ in s/2..1, (Real.sqrt (1-t^2))^Module.finrank ℝ T) := by
  let G (t : ℝ) := (Real.sqrt (1-t^2))^Module.finrank ℝ T
  have hG : Continuous G := by unfold G; fun_prop
  have hG0 : ∀ t : ℝ, 0 ≤ G t := by intro t; unfold G; positivity
  have hi : (∫⁻ t : ℝ in Ico (s/2) 1, ENNReal.ofReal (G t)).toReal =
      ∫ t : ℝ in s/2..1, G t := by
    rw [restrict_Ico_eq_restrict_Ioc, integral_of_le (by linarith : s/2 ≤ 1)]
    exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG0)
      hG.measurable.aestronglyMeasurable).symm
  rw [measureReal_def, lens_volume_slice T s hs, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change (2:ℝ≥0∞).toReal * (∫⁻ t : ℝ in Ico (s/2) 1, ENNReal.ofReal (G t)).toReal *
    ((volume : Measure T) (ball 0 1)).toReal = _
  rw [hi]
  norm_num [measureReal_def]
  ring

end VarianceDGeFive
#print axioms VarianceDGeFive.lens_volume_twice_cap
#print axioms VarianceDGeFive.lens_volume_slice
#print axioms VarianceDGeFive.lens_volume_real_slice

namespace VarianceDGeFive
open scoped Interval

/-- The lens quadrature collapses to one beta-type integral. -/
theorem nested_lens_quadrature (d : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ s : ℝ in (0:ℝ)..2, s^d * (∫ t : ℝ in s/2..1, g t)) =
      (2:ℝ)^(d+1) / (d+1) * ∫ t : ℝ in (0:ℝ)..1, t^(d+1) * g t := by
  let H (s : ℝ) := ∫ t : ℝ in s/2..1, g t
  let H' (s : ℝ) := -(g (s/2))/2
  let W (s : ℝ) := s^(d+1)/((d:ℝ)+1)
  have hH (s : ℝ) : HasDerivAt H (H' s) s := by
    have hh := intervalIntegral.integral_hasDerivAt_left (a := s/2) (b := 1)
      (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hh' := (hasDerivAt_id s).div_const (2:ℝ)
    convert hh.comp s hh' using 1 <;> first | rfl | dsimp [H, H', Function.comp_apply]; ring
  have hW (s : ℝ) : HasDerivAt W (s^d) s := by
    have hn : ((d:ℝ)+1) ≠ 0 := by positivity
    have h := ((hasDerivAt_id s).pow (d+1)).div_const ((d:ℝ)+1)
    convert h using 1 <;> first | rfl | simp [Nat.cast_succ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_inv_cancel₀ hn]
  have hHH : IntervalIntegrable H' volume 0 2 := by
    apply Continuous.intervalIntegrable
    unfold H'
    fun_prop
  have hWW : IntervalIntegrable (fun x : ℝ => x^d) volume 0 2 :=
    (continuous_id.pow d).intervalIntegrable _ _
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun x _ => hH x) (fun x _ => hW x) hHH hWW
  have h0 : W 0 = 0 := by simp [W, pow_succ]
  have h2 : H 2 = 0 := by norm_num [H]
  simp [smul_eq_mul, h0, h2] at h
  have hh : (∫ x : ℝ in (0:ℝ)..2, -(W x * H' x)) =
      (2:ℝ)^(d+1) / (d+1) * ∫ t : ℝ in (0:ℝ)..1, t^(d+1) * g t := by
    have heq (x : ℝ) : -(W x * H' x) =
        ((2:ℝ)^(d+1) / (d+1) / 2) * ((x/2)^(d+1) * g (x/2)) := by
      unfold W H'
      rw [div_pow]
      field_simp
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul]
    have hscale := intervalIntegral.integral_comp_div
      (f := fun t : ℝ => t^(d+1)*g t) (a := 0) (b := 2) (c := 2) (by norm_num)
    norm_num [smul_eq_mul] at hscale ⊢
    rw [hscale]
    ring
  rw [intervalIntegral.integral_neg] at hh
  change (∫ x : ℝ in (0:ℝ)..2, x^d * H x) = _
  have hh' : -(∫ x : ℝ in (0:ℝ)..2, H' x * W x) =
    (2:ℝ)^(d+1) / (d+1) * ∫ t : ℝ in (0:ℝ)..1, t^(d+1) * g t := by
    simpa only [mul_comm] using hh
  simpa only [mul_comm] using h.trans hh'

end VarianceDGeFive
#print axioms VarianceDGeFive.nested_lens_quadrature

namespace VarianceDGeFive

theorem real_beta_kernel (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ in (0:ℝ)..1, t^(a-1) * (1-t)^(b-1)) =
       Real.Gamma a * Real.Gamma b / Real.Gamma (a+b) := by
  have hG : Real.Gamma (a+b) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a:ℂ)) (t := (b:ℂ))
    (by simpa using ha) (by simpa using hb)
  let J : ℝ := ∫ t : ℝ in (0:ℝ)..1, t^(a-1) * (1-t)^(b-1)
  have hβ : Complex.betaIntegral (a:ℂ) (b:ℂ) = (J : ℂ) := by
    unfold J
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc 0 1 := by simpa [uIcc_of_le zero_le_one] using ht
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow ht'.1,
      Complex.ofReal_cpow (sub_nonneg.mpr ht'.2), Complex.ofReal_sub, Complex.ofReal_one]
  rw [eq_div_iff hG]
  have h' := h.symm
  rw [hβ, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h'
  change J * Real.Gamma (a+b) = Real.Gamma a * Real.Gamma b
  rw [mul_comm J]
  exact_mod_cast h'

theorem sqrt_power_beta (d : ℕ) (hd : 1 ≤ d) :
    (∫ t : ℝ in (0:ℝ)..1, t^(d+1)*(Real.sqrt (1-t^2))^(d-1)) =
      Real.Gamma ((d:ℝ)/2+1)*Real.Gamma (((d:ℝ)+1)/2) /
        (2*Real.Gamma ((d:ℝ)+3/2)) := by
  let a : ℝ := (d:ℝ)/2
  let b : ℝ := ((d:ℝ)-1)/2
  let G (t : ℝ) := t^a * (1-t)^b
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hG : Continuous G := by
    unfold G
    apply (Real.continuous_rpow_const (by unfold a; positivity)).mul
    exact (Real.continuous_rpow_const (by unfold b; linarith)).comp (by fun_prop)
  have hF (x : ℝ) (_hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
    have h : HasDerivAt (fun y : ℝ => y^2) (2*x^(2-1:ℕ)*1) x :=
      (hasDerivAt_id x).pow 2
    simpa using h
  have hsub := intervalIntegral.integral_comp_mul_deriv hF
    (show ContinuousOn (fun x : ℝ => 2*x) (uIcc (0:ℝ) 1) by fun_prop) hG
  norm_num only [zero_pow (by decide : 2 ≠ 0), one_pow] at hsub
  have hEq : (∫ x : ℝ in (0:ℝ)..1, (G ∘ (fun x : ℝ => x^2)) x * (2*x)) =
    ∫ x : ℝ in (0:ℝ)..1, 2*(x^(d+1)*(Real.sqrt (1-x^2))^(d-1)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc 0 1 := by simpa [uIcc_of_le zero_le_one] using hx
    have hq : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg hx'.1 (sub_nonneg.mpr hx'.2)]
    have he₁ : (x^2)^a = x^d := by
      rw [← Real.rpow_natCast x (2:ℕ), ← Real.rpow_mul hx'.1,
        show (↑(2:ℕ):ℝ)*a = d by unfold a; ring, Real.rpow_natCast]
    have he₂ : (Real.sqrt (1-x^2))^(d-1) = (1-x^2)^b := by
      rw [← Real.rpow_natCast (Real.sqrt (1-x^2)) (d-1), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hq, Nat.cast_sub hd]
      congr 1
      unfold b
      ring
    change ((x^2)^a * (1-x^2)^b)*(2*x) = 2*(x^(d+1)*(Real.sqrt (1-x^2))^(d-1))
    rw [he₁, he₂, pow_succ x d]
    ring
  rw [hEq, intervalIntegral.integral_const_mul] at hsub
  have hb := real_beta_kernel (a+1) (b+1) (by unfold a; positivity)
    (by unfold b; linarith)
  simp only [add_sub_cancel_right] at hb
  change (∫ t : ℝ in (0:ℝ)..1, G t) = _ at hb
  rw [hb] at hsub
  have h₁ : b + 1 = ((d:ℝ)+1)/2 := by unfold b; ring
  have h₂ : a+1+(b+1) = (d:ℝ)+3/2 := by unfold a b; ring
  rw [h₂,h₁] at hsub
  unfold a at hsub
  calc
    _ = 2 * (∫ t : ℝ in (0:ℝ)..1, t^(d+1)*(Real.sqrt (1-t^2))^(d-1)) / 2 := by ring
    _ = _ := by rw [hsub]; ring

end VarianceDGeFive
#print axioms VarianceDGeFive.sqrt_power_beta

namespace VarianceDGeFive
open VarianceCut
variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

theorem unit_ball_mean_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E') :
    innerSpaceMean (unitBallLaw E) (unitBallLaw E) =
      innerSpaceMean (unitBallLaw E') (unitBallLaw E') := by
  have hv := L.measurePreserving
  have hpre : L ⁻¹' ball (0:E') 1 = ball (0:E) 1 := by
    ext x
    simp [mem_ball, dist_zero_right]
  have hcap : unitCap E = unitCap E' := by
    unfold unitCap
    rw [← hpre]
    congr 1
    exact hv.measure_preimage isOpen_ball.measurableSet.nullMeasurableSet
  have hmap : (unitBallLaw E).map L = unitBallLaw E' := by
    unfold unitBallLaw
    rw [Measure.map_smul, hcap]
    congr 1
    ext U hU
    rw [Measure.map_apply hv.measurable hU, Measure.restrict_apply (hv.measurable hU),
      Measure.restrict_apply hU, ← hpre, ← Set.preimage_inter]
    exact hv.measure_preimage (hU.inter isOpen_ball.measurableSet).nullMeasurableSet
  let μ := unitBallLaw E
  let _ : IsProbabilityMeasure (unitBallLaw E) := unit_ball_law_probability (Space := E)
  change innerSpaceMean μ μ = innerSpaceMean (unitBallLaw E') (unitBallLaw E')
  unfold innerSpaceMean
  rw [← hmap, Measure.map_prod_map _ _ hv.measurable hv.measurable,
    integral_map (hv.measurable.prodMap hv.measurable).aemeasurable (by fun_prop)]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    change ‖p.1-p.2‖ = ‖L p.1-L p.2‖
    rw [← L.map_sub, L.norm_map]

theorem slicedSpace_finrank (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] : Module.finrank ℝ (SlicedSpace T) = Module.finrank ℝ T + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (T × ℝ)).finrank_eq, Module.finrank_prod]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_slicedSpace_isometry (d : ℕ) (hd : Module.finrank ℝ E = d+1) :
    Nonempty (E ≃ₗᵢ[ℝ] SlicedSpace (EuclideanSpace ℝ (Fin d))) := by
  have h : Module.finrank ℝ E = Module.finrank ℝ (SlicedSpace (EuclideanSpace ℝ (Fin d))) := by
    rw [hd, slicedSpace_finrank]
    simp
  exact ⟨(stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ _) (finCongr h)⟩

end VarianceDGeFive
#print axioms VarianceDGeFive.unit_ball_mean_linearIsometryEquiv
#print axioms VarianceDGeFive.exists_slicedSpace_isometry

namespace VarianceDGeFive
open VarianceCut
variable (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] [Nontrivial T]

theorem slicedSpace_mean_gamma :
    innerSpaceMean (unitBallLaw (SlicedSpace T)) (unitBallLaw (SlicedSpace T)) =
      Steinerberger28.gammaMean (Module.finrank ℝ (SlicedSpace T)) := by
  let E := SlicedSpace T
  let d := Module.finrank ℝ E
  let n := Module.finrank ℝ T
  let V := (volume : Measure E).real (ball 0 1)
  let W := (volume : Measure T).real (ball 0 1)
  let G (t : ℝ) := (Real.sqrt (1-t^2))^(d-1)
  have hg : Continuous G := by unfold G; fun_prop
  have hdim : d = n+1 := slicedSpace_finrank T
  have hn : n = d-1 := by omega
  have hd0 : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : 1 ≤ d := by omega
  change innerSpaceMean (unitBallLaw E) (unitBallLaw E) = Steinerberger28.gammaMean d
  rw [unit_ball_mean_radial_overlap (lensAxis T) (lensAxis_norm T)]
  change (unitCap E).toReal^2 * ((d:ℝ)*V) *
      (∫ s : ℝ in (0:ℝ)..2, s^(d-1) *
        (s * (volume : Measure (SlicedSpace T)).real (ball 0 1 ∩ ball (s • lensAxis T) 1))) = _
  have hI : (∫ s : ℝ in (0:ℝ)..2, s^(d-1) *
        (s * (volume : Measure (SlicedSpace T)).real (ball 0 1 ∩ ball (s • lensAxis T) 1))) =
    (2*W) * (∫ s : ℝ in (0:ℝ)..2, s^d * (∫ t : ℝ in s/2..1, G t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] using hs
    change s^(d-1)*(s*(volume : Measure (SlicedSpace T)).real
      (ball 0 1 ∩ ball (s • lensAxis T) 1)) = (2*W)*(s^d*(∫ t : ℝ in s/2..1, G t))
    rw [lens_volume_real_slice T s hs'.1 hs'.2]
    change s^(d-1) * (s * (2*W*(∫ t : ℝ in s/2..1, (Real.sqrt (1-t^2))^n))) = _
    have hp : s^(d-1)*s = s^d := by rw [← pow_succ, show d-1+1=d by omega]
    rw [hn, ← hp]
    ring
  rw [hI, nested_lens_quadrature d G hg]
  unfold G
  rw [sqrt_power_beta d hd1]
  have hV : V = (Real.sqrt Real.pi)^d / Real.Gamma ((d:ℝ)/2+1) := by
    unfold V
    rw [measureReal_def]
    rw [InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)]
  have hW : W = (Real.sqrt Real.pi)^(d-1) / Real.Gamma (((d:ℝ)+1)/2) := by
    have h : W = (Real.sqrt Real.pi)^n / Real.Gamma ((n:ℝ)/2+1) := by
      unfold W
      rw [measureReal_def]
      rw [InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)]
    have hd' : (d:ℝ) = (n:ℝ)+1 := by exact_mod_cast hdim
    have ha : (n:ℝ)/2+1 = ((d:ℝ)+1)/2 := by rw [hd']; ring
    rwa [ha, hn] at h
  have hCap : (unitCap E).toReal = V⁻¹ := by
    rw [unitCap, ENNReal.toReal_inv]
    rfl
  rw [hCap, hV, hW, Steinerberger28.gammaMean]
  change _ = (2:ℝ)^(d+1)*((d:ℝ)/(d+1))*Real.Gamma ((d:ℝ)/2+1)^2 /
    (Real.sqrt Real.pi*Real.Gamma ((d:ℝ)+3/2))
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hG₁ : 0 < Real.Gamma ((d:ℝ)/2+1) := Real.Gamma_pos_of_pos (by positivity)
  have hG₂ : 0 < Real.Gamma (((d:ℝ)+1)/2) := Real.Gamma_pos_of_pos (by positivity)
  have hG₃ : 0 < Real.Gamma ((d:ℝ)+3/2) := Real.Gamma_pos_of_pos (by positivity)
  have hPow : (Real.sqrt Real.pi)^d = (Real.sqrt Real.pi)^(d-1) * Real.sqrt Real.pi := by
    rw [← pow_succ, show d-1+1=d by omega]
  rw [hPow]
  field_simp

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unit_ball_mean_gamma (hd : 2 ≤ Module.finrank ℝ E) :
    innerSpaceMean (unitBallLaw E) (unitBallLaw E) =
      Steinerberger28.gammaMean (Module.finrank ℝ E) := by
  let d := Module.finrank ℝ E - 1
  have heq : Module.finrank ℝ E = d+1 := by dsimp [d]; omega
  obtain ⟨L⟩ := exists_slicedSpace_isometry d heq
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by dsimp [d]; omega)
  rw [unit_ball_mean_linearIsometryEquiv L, slicedSpace_mean_gamma]
  rw [slicedSpace_finrank, heq]
  simp

theorem centered_minimizer_shell_positive_hole_dim_ge_five
    {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 5 ≤ Module.finrank ℝ E) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact centered_minimizer_shell_positive_hole_of_gamma_identity hc hc₀ hμ hmin hd
    (unit_ball_mean_gamma (by omega))

end General
end VarianceDGeFive
#print axioms VarianceDGeFive.unit_ball_mean_gamma
#print axioms VarianceDGeFive.centered_minimizer_shell_positive_hole_dim_ge_five
open MeasureTheory Set
open scoped ENNReal

namespace VarianceTail

theorem capacity_replacement {X : Type*} [MeasurableSpace X]
    (μ ρ : Measure X) [IsProbabilityMeasure μ] (S T : Set X)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    (hμ : μ ≤ ρ) (hcap : 1 ≤ ρ S) (hfin : ρ S < ∞) :
    ∃ σ : Measure X, σ univ = μ Tᶜ ∧ σ Sᶜ = 0 ∧
      μ.restrict T + σ ≤ ρ ∧ (μ.restrict T + σ) Tᶜ = 0 ∧
      IsProbabilityMeasure (μ.restrict T + σ) := by
  let η := ρ.restrict S - μ.restrict S
  let a := μ Tᶜ
  let b := η univ
  have hres : μ.restrict S ≤ ρ.restrict S := Measure.restrict_mono_measure hμ S
  have hadd : η + μ.restrict S = ρ.restrict S :=
    Measure.sub_add_cancel_of_le hres
  have hbs : b + μ S = ρ S := by
    have h := congrArg (fun m : Measure X => m univ) hadd
    simpa [b, Measure.add_apply, Measure.restrict_apply_univ] using h
  have hab : a ≤ b := by
    have hp := congrArg (fun m : Measure X => m univ)
      (μ.restrict_add_restrict_compl hT)
    have hp' : μ T + a = 1 := by
      simpa [a, Measure.add_apply, Measure.restrict_apply_univ] using hp
    apply ENNReal.le_of_add_le_add_right (measure_ne_top μ S)
    calc
      a + μ S ≤ a + μ T := add_le_add le_rfl (measure_mono hST)
      _ = 1 := by simpa [add_comm] using hp'
      _ ≤ b + μ S := hbs ▸ hcap
  have hηρ : η ≤ ρ.restrict S := Measure.sub_le
  have hbtop : b ≠ ∞ := ne_of_lt <| calc
    b ≤ ρ.restrict S univ := hηρ univ
    _ = ρ S := Measure.restrict_apply_univ _
    _ < ∞ := hfin
  let σ : Measure X := (a / b) • η
  have hsm : σ univ = a := by
    change a / b * b = a
    exact ENNReal.div_mul_cancel' (fun e => le_antisymm (e ▸ hab) bot_le)
      (fun e => (hbtop e).elim)
  have hσ : σ ≤ η := by
    have hr : a / b ≤ 1 := by
      by_cases hb : b = 0
      · have ha : a = 0 := le_antisymm (hb ▸ hab) bot_le
        simp [ha]
      · exact (ENNReal.div_le_iff hb hbtop).2 (by simpa using hab)
    intro u
    change a / b * η u ≤ η u
    calc
      _ ≤ 1 * η u := by gcongr
      _ = _ := one_mul _
  have hσS : σ Sᶜ = 0 := by
    apply le_antisymm _ bot_le
    calc
      σ Sᶜ ≤ ρ.restrict S Sᶜ := (hσ.trans hηρ) _
      _ = 0 := by simp [Measure.restrict_apply hS.compl]
  have hdom : μ.restrict T + σ ≤ ρ := calc
    μ.restrict T + σ ≤ μ + η :=
      add_le_add Measure.restrict_le_self hσ
    _ = μ.restrict Sᶜ + ρ.restrict S := by
      conv_lhs => rw [← μ.restrict_compl_add_restrict hS]
      rw [add_assoc, add_comm (μ.restrict S), hadd]
    _ ≤ ρ.restrict Sᶜ + ρ.restrict S :=
      add_le_add (Measure.restrict_mono_measure hμ _) le_rfl
    _ = ρ := ρ.restrict_compl_add_restrict hS
  refine ⟨σ, hsm, hσS, hdom, ?_, ⟨?_⟩⟩
  · have hσT : σ Tᶜ = 0 :=
      le_antisymm ((measure_mono (compl_subset_compl.mpr hST)).trans_eq hσS) bot_le
    simp [Measure.add_apply, Measure.restrict_apply hT.compl, hσT]
  · rw [Measure.add_apply, Measure.restrict_apply_univ, hsm]
    have hp := congrArg (fun m : Measure X => m univ)
      (μ.restrict_add_restrict_compl hT)
    simpa [a, Measure.add_apply, Measure.restrict_apply_univ] using hp

#print axioms VarianceTail.capacity_replacement

end VarianceTail

open MeasureTheory Set

namespace VarianceTail

theorem no_increase_from_tail_moment_identities
    {X : Type*} [MeasurableSpace X] (σ τ : Measure X)
    [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (r P : X → ℝ) (R m p0 V V' δ : ℝ)
    (hR : 0 ≤ R) (hm : 0 ≤ m) (hmass : σ univ = τ univ)
    (hrτ : Integrable r τ)
    (hsσ : Integrable (fun x => r x ^ 2) σ)
    (hsτ : Integrable (fun x => r x ^ 2) τ)
    (hpσ : Integrable P σ) (hpτ : Integrable P τ)
    (hσ : ∀ᵐ x ∂σ, 0 ≤ r x ∧ r x ≤ R)
    (hτ : ∀ᵐ x ∂τ, R + 2*m ≤ r x)
    (hPσ : ∀ᵐ x ∂σ, -2*r x ≤ P x - p0)
    (hPτ : ∀ᵐ x ∂τ, P x - p0 ≤ 2*r x)
    (hδ : δ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ)
    (hV : V' - V ≤ 2 * ((∫ x, r x ^ 2 ∂σ) - ∫ x, r x ^ 2 ∂τ) - 2*m*δ - δ^2) :
    V' ≤ V := by
  let a := τ.real univ
  have hreal : σ.real univ = a := congrArg ENNReal.toReal hmass
  have hmass' : (∫ _ : X, p0 ∂σ) = ∫ _ : X, p0 ∂τ := by
    simp [hreal, a]
  have hδ' : δ = (∫ x, (P x - p0) ∂σ) - ∫ x, (P x - p0) ∂τ := by
    rw [integral_sub hpσ (integrable_const p0), integral_sub hpτ (integrable_const p0),
      hmass', hδ]
    ring
  have hP1 : -2*R*a ≤ ∫ x, (P x - p0) ∂σ := by
    have b := integral_mono_ae (integrable_const (-2*R))
      (hpσ.sub (integrable_const p0))
      (hσ.and hPσ |>.mono fun x hx => show -2*R ≤ P x-p0 by linarith [hx.1.2, hx.2])
    simpa [MeasureTheory.integral_const, hreal, smul_eq_mul, mul_comm] using b
  have hP2 : (∫ x, (P x - p0) ∂τ) ≤ 2 * ∫ x, r x ∂τ := by
    have b := integral_mono_ae (hpτ.sub (integrable_const p0)) (hrτ.const_mul 2) hPτ
    simpa [MeasureTheory.integral_const_mul] using b
  have hQ1 : (∫ x, r x ^ 2 ∂σ) ≤ R^2*a := by
    have b := integral_mono_ae hsσ (integrable_const (R^2))
      (hσ.mono fun x hx => show r x ^ 2 ≤ R^2 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 hR)])
    simpa [MeasureTheory.integral_const, hreal, smul_eq_mul, mul_comm] using b
  have hQ2 : (R^2+2*m*R)*a + 2*m*(∫ x, r x ∂τ) ≤ ∫ x, r x ^ 2 ∂τ := by
    have b := integral_mono_ae ((integrable_const (R^2+2*m*R)).add (hrτ.const_mul (2*m)))
      hsτ (hτ.mono fun x hx => show R^2+2*m*R+2*m*r x ≤ r x^2 by
        have h₁ : 0 ≤ r x + R := by linarith [hx]
        have h₂ : 0 ≤ r x-R-2*m := by linarith [hx]
        nlinarith [mul_nonneg h₁ h₂])
    change (∫ x, (R^2+2*m*R) + (2*m)*r x ∂τ) ≤ _ at b
    rw [integral_add (integrable_const _) (hrτ.const_mul _), MeasureTheory.integral_const,
      MeasureTheory.integral_const_mul, smul_eq_mul] at b
    change a*(R^2+2*m*R) + 2*m*(∫ x, r x ∂τ) ≤ _ at b
    linarith
  have hD : -2*R*a - 2*(∫ x, r x ∂τ) ≤ δ := by linarith
  have hDM := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2*m)
  nlinarith [sq_nonneg δ]

#print axioms VarianceTail.no_increase_from_tail_moment_identities

end VarianceTail

namespace VarianceCut

section TailMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem pair_square_sub_centroid (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ) (h₂ : Integrable (fun z : E => ‖z‖^2) μ) :
    (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) =
      2 * (∫ z, ‖z‖^2 ∂μ) - 2 * ‖∫ z : E, z ∂μ‖^2 := by
  have hid : Integrable (fun z : E => z) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 h₁
  have hi : Integrable (fun p : E × E => (@inner ℝ E _ p.1 p.2)) (μ.prod μ) :=
    (h₁.mul_prod h₁).mono' (by fun_prop) (Filter.Eventually.of_forall (by
      intro p
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _))
  let b := ∫ z : E, z ∂μ
  have hz : (∫ p : E × E, (@inner ℝ E _ p.1 p.2) ∂μ.prod μ) = ‖b‖^2 := by
    rw [integral_prod _ hi]
    have he (x : E) : (∫ y : E, (@inner ℝ E _ x y) ∂μ) = (@inner ℝ E _ x b) := by
      simpa [innerSL_apply_apply, b] using (innerSL ℝ x).integral_comp_comm hid
    simp_rw [he]
    calc
      (∫ x : E, (@inner ℝ E _ x b) ∂μ) = ∫ x : E, (@inner ℝ E _ b x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
      _ = ‖b‖^2 := by rw [he b, real_inner_self_eq_norm_sq]
  have hs : Integrable (fun p : E × E => ‖p.1‖^2 - 2*(@inner ℝ E _ p.1 p.2)) (μ.prod μ) :=
    (h₂.comp_fst μ).sub (hi.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add hs (h₂.comp_snd μ)]
  rw [integral_sub (show Integrable (fun p : E × E => ‖p.1‖^2) (μ.prod μ)
    from h₂.comp_fst μ) (hi.const_mul 2), MeasureTheory.integral_const_mul, hz]
  rw [integral_prod _ (h₂.comp_fst μ), integral_prod _ (h₂.comp_snd μ)]
  simp [b]
  ring

theorem distancePotential_deviation_at_origin (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ) (x : E) :
    |distancePotential μ x - distancePotential μ 0| ≤ ‖x‖ := by
  change |(∫ y : E, ‖x-y‖ ∂μ) - ∫ y : E, ‖(0:E)-y‖ ∂μ| ≤ ‖x‖
  rw [← integral_sub (integrable_potential_slice μ x h₁)
    (integrable_potential_slice μ 0 h₁), ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : E, ‖x‖ ∂μ := integral_mono_ae
      ((integrable_potential_slice μ x h₁).sub (integrable_potential_slice μ 0 h₁)).norm
      (integrable_const _) (Filter.Eventually.of_forall fun y => by
        change ‖‖x-y‖ - ‖(0:E)-y‖‖ ≤ ‖x‖
        rw [Real.norm_eq_abs, zero_sub, norm_neg]
        simpa [sub_neg_eq_add] using abs_norm_sub_norm_le (x - y) (-y))
    _ = _ := by simp

theorem mean_replacement_identity (μ ν ι σ τ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = ι + τ) (hν : ν = ι + σ)
    (hμ₁ : Integrable (fun z : E => ‖z‖) μ)
    (hν₁ : Integrable (fun z : E => ‖z‖) ν) :
    innerSpaceMean ν ν - innerSpaceMean μ μ =
      (∫ x, (distancePotential μ x + distancePotential ν x) ∂σ) -
      ∫ x, (distancePotential μ x + distancePotential ν x) ∂τ := by
  have hfμ : Integrable (fun x => distancePotential μ x + distancePotential ν x) μ :=
    (integrable_distancePotential μ μ hμ₁ hμ₁).add
      (integrable_distancePotential μ ν hμ₁ hν₁)
  have hfν : Integrable (fun x => distancePotential μ x + distancePotential ν x) ν :=
    (integrable_distancePotential ν μ hν₁ hμ₁).add
      (integrable_distancePotential ν ν hν₁ hν₁)
  let P := fun x => distancePotential μ x + distancePotential ν x
  have hι : ι ≤ μ := hμ ▸ Measure.le_add_right (le_refl ι)
  have hτ : τ ≤ μ := hμ ▸ Measure.le_add_left (le_refl τ)
  have hσ : σ ≤ ν := hν ▸ Measure.le_add_left (le_refl σ)
  have hsplitμ : (∫ x, P x ∂μ) = (∫ x, P x ∂ι) + ∫ x, P x ∂τ := by
    rw [hμ, integral_add_measure (hfμ.mono_measure hι) (hfμ.mono_measure hτ)]
  have hsplitν : (∫ x, P x ∂ν) = (∫ x, P x ∂ι) + ∫ x, P x ∂σ := by
    rw [hν, integral_add_measure (hfμ.mono_measure hι) (hfν.mono_measure hσ)]
  have hmu : (∫ x, P x ∂μ) = innerSpaceMean μ μ + innerSpaceMean μ ν := by
    unfold P
    rw [integral_add (integrable_distancePotential μ μ hμ₁ hμ₁)
      (integrable_distancePotential μ ν hμ₁ hν₁), potential_integral μ μ hμ₁ hμ₁,
      potential_integral μ ν hμ₁ hν₁]
  have hnu : (∫ x, P x ∂ν) = innerSpaceMean μ ν + innerSpaceMean ν ν := by
    unfold P
    rw [integral_add (integrable_distancePotential ν μ hν₁ hμ₁)
      (integrable_distancePotential ν ν hν₁ hν₁), potential_integral ν μ hν₁ hμ₁,
      potential_integral ν ν hν₁ hν₁, innerSpaceMean_symm ν μ]
  change _ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ
  linarith

end TailMoments
end VarianceCut

#print axioms VarianceCut.pair_square_sub_centroid
#print axioms VarianceCut.distancePotential_deviation_at_origin
#print axioms VarianceCut.mean_replacement_identity

namespace VarianceCut

section ActualTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem capped_tail_variance_nonincrease {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) (hc : c < ∞) (R L : ℝ) (hR : 0 ≤ R)
    (hL : R + 2 * innerSpaceMean μ μ ≤ L)
    (hcap : 1 ≤ (c • (volume : Measure E)) (Metric.closedBall 0 R)) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν ≤ c • (volume : Measure E) ∧
      ν (Metric.closedBall 0 L)ᶜ = 0 ∧ pairDistanceVariance ν ≤ pairDistanceVariance μ := by
  let := h.probability
  let S := Metric.closedBall (0:E) R
  let T := Metric.closedBall (0:E) L
  let ρ := c • (volume : Measure E)
  let m := innerSpaceMean μ μ
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hSL : R ≤ L := by linarith
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet
  have hST : S ⊆ T := Metric.closedBall_subset_closedBall hSL
  have hcapfin : ρ S < ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc (isCompact_closedBall (0:E) R).measure_lt_top
  obtain ⟨σ, hmass, hσS, hdom, hsupp, hprob⟩ :=
    VarianceTail.capacity_replacement μ ρ S T hS hT hST h.cap hcap hcapfin
  let ι := μ.restrict T
  let τ := μ.restrict Tᶜ
  let ν := ι+σ
  let : IsProbabilityMeasure ν := hprob
  have hσν : σ ≤ ν := Measure.le_add_left (le_refl _)
  let : IsFiniteMeasure σ := MeasureTheory.isFiniteMeasure_of_le _ hσν
  have hιμ : ι ≤ μ := Measure.restrict_le_self
  have hτμ : τ ≤ μ := Measure.restrict_le_self
  have hμsplit : μ = ι + τ := (μ.restrict_add_restrict_compl hT).symm
  have hσr : ∀ᵐ x ∂σ, 0 ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
    have hAE : ∀ᵐ x ∂σ, x ∈ S := by rwa [ae_iff]
    filter_upwards [hAE] with x hx
    exact ⟨norm_nonneg _, by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx⟩
  have hτr : ∀ᵐ x ∂τ, R+2*m ≤ ‖x‖ := by
    filter_upwards [ae_restrict_mem hT.compl] with x hx
    have hlt : L < ‖x‖ := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hx
    exact hL.trans hlt.le
  have hσ₂ : Integrable (fun x : E => ‖x‖^2) σ := by
    apply (integrable_const (R^2)).mono' (by fun_prop)
    filter_upwards [hσr] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 hR)]
  have hν₂ : Integrable (fun x : E => ‖x‖^2) ν :=
    (h.h₂.mono_measure hιμ).add_measure hσ₂
  have hν₁ : Integrable (fun x : E => ‖x‖) ν := by
    apply ((integrable_const (1:ℝ)).add hν₂).mono' (by fun_prop)
    exact Filter.Eventually.of_forall (by
      intro x
      change ‖‖x‖‖ ≤ 1 + ‖x‖^2
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1/2)])
  let P := fun x => distancePotential μ x + distancePotential ν x
  have hPσ : Integrable P σ :=
    ((integrable_distancePotential ν μ hν₁ h.firstMoment).add
      (integrable_distancePotential ν ν hν₁ hν₁)).mono_measure hσν
  have hPτ : Integrable P τ :=
    ((integrable_distancePotential μ μ h.firstMoment h.firstMoment).add
      (integrable_distancePotential μ ν h.firstMoment hν₁)).mono_measure hτμ
  have hdlo (x : E) : -2 * ‖x‖ ≤ P x - P 0 := by
    have a := neg_le_of_abs_le (distancePotential_deviation_at_origin μ h.firstMoment x)
    have b := neg_le_of_abs_le (distancePotential_deviation_at_origin ν hν₁ x)
    dsimp [P]
    linarith
  have hdhi (x : E) : P x - P 0 ≤ 2 * ‖x‖ := by
    have a := le_of_abs_le (distancePotential_deviation_at_origin μ h.firstMoment x)
    have b := le_of_abs_le (distancePotential_deviation_at_origin ν hν₁ x)
    dsimp [P]
    linarith
  let δ := innerSpaceMean ν ν - m
  have hδ : δ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ :=
    mean_replacement_identity μ ν ι σ τ hμsplit rfl h.firstMoment hν₁
  have hQμ : (∫ x : E, ‖x‖^2 ∂μ) = (∫ x : E, ‖x‖^2 ∂ι)+(∫ x : E, ‖x‖^2 ∂τ) := by
    rw [hμsplit, integral_add_measure (h.h₂.mono_measure hιμ) (h.h₂.mono_measure hτμ)]
  have hQν : (∫ x : E, ‖x‖^2 ∂ν) = (∫ x : E, ‖x‖^2 ∂ι)+(∫ x : E, ‖x‖^2 ∂σ) :=
    integral_add_measure (h.h₂.mono_measure hιμ) hσ₂
  have hV : pairDistanceVariance ν - pairDistanceVariance μ ≤
      2*((∫ x : E, ‖x‖^2 ∂σ)-(∫ x : E, ‖x‖^2 ∂τ))-2*m*δ-δ^2 := by
    rw [pairDistanceVariance, pairDistanceVariance, pair_square_sub_centroid ν hν₁ hν₂,
      centered_pair_square μ h.firstMoment h.h₂ h.centered, hQμ, hQν]
    dsimp [m, δ]
    nlinarith [sq_nonneg (‖∫ z : E, z ∂ν‖)]
  exact ⟨ν, hprob, hdom, hsupp,
    VarianceTail.no_increase_from_tail_moment_identities σ τ (fun x => ‖x‖) P
      R m (P 0) (pairDistanceVariance μ) (pairDistanceVariance ν) δ hR hm
      (by simpa [τ, Measure.restrict_apply_univ] using hmass) (h.firstMoment.mono_measure hτμ)
      hσ₂ (h.h₂.mono_measure hτμ) hPσ hPτ hσr hτr
      (Filter.Eventually.of_forall hdlo) (Filter.Eventually.of_forall hdhi) hδ hV⟩

end ActualTail
end VarianceCut

#print axioms VarianceCut.capped_tail_variance_nonincrease

/- SPDX-License-Identifier: MIT -/

open MeasureTheory Set Metric
open scoped BigOperators
namespace DistanceVarianceCoercive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dist_affine_scale (x y c : E) (r : ℝ) (hr : 0 < r) :
    dist y (x + r • c) = r * dist (r⁻¹ • (y-x)) c := by
  have hEq : y = x + r • (r⁻¹ • (y-x)) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  conv_lhs => rw [hEq]
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]

private theorem scaled_cover (T : Finset E)
    (hT : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4)) (x : E)
    (r : ℝ) (hr : 0 < r) :
    closedBall x (2*r) ⊆ ⋃ c ∈ T, ball (x + r • c) (r/4) := by
  intro y hy
  have hy' : ‖y-x‖ ≤ 2*r := by
    rwa [mem_closedBall, dist_eq_norm] at hy
  have H : (r⁻¹ • (y-x)) ∈ closedBall (0:E) 2 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ r⁻¹*(2*r) := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp
  obtain ⟨c,hcT,hc⟩ := mem_iUnion₂.mp (hT H)
  apply mem_iUnion₂.mpr
  refine ⟨c,hcT,?_⟩
  rw [mem_ball, dist_affine_scale x y c r hr]
  rw [mem_ball] at hc
  exact (mul_lt_mul_of_pos_left hc hr).trans_le (by norm_num [div_eq_mul_inv, mul_comm])

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private theorem some_ball_large (μ : Measure E) [IsProbabilityMeasure μ]
    (hD : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ))
    (m : ℝ) (hm : m = ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ) (hpos : 0 < m) :
    ∃ x : E, 1/4 ≤ μ.real (closedBall x (2*m)) := by
  by_contra! H
  have hpoint : ∀ᵐ x ∂μ, 3*m/2 ≤ ∫ y : E, dist x y ∂μ := by
    filter_upwards [hD.prod_right_ae] with x hx
    let S : Set E := (closedBall x (2*m))ᶜ
    have hS : MeasurableSet S := measurableSet_closedBall.compl
    have hV : 3/4 ≤ μ.real S := by
      rw [show μ.real S = 1-μ.real (closedBall x (2*m)) by
        rw [show S = (closedBall x (2*m))ᶜ from rfl, measureReal_compl measurableSet_closedBall]
        simp [Measure.real]]
      linarith [H x]
    have hcmp : ∀ y : E, S.indicator (fun _ : E ↦ 2*m) y ≤ dist x y := by
      intro y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        have U : 2*m < dist y x := lt_of_not_ge hy
        rw [dist_comm]
        exact U.le
      · rw [indicator_of_notMem hy]
        positivity
    calc
      _ ≤ μ.real S * (2*m) := by nlinarith
      _ = ∫ y : E, S.indicator (fun _ : E ↦ 2*m) y ∂μ := by
        rw [MeasureTheory.integral_indicator hS, setIntegral_const, smul_eq_mul]
      _ ≤ _ := integral_mono ((integrable_const _).indicator hS) hx hcmp
  have hc : (3*m/2) ≤ ∫ x : E, ∫ y : E, dist x y ∂μ ∂μ := by
    simpa [Measure.real] using
      integral_mono_ae (integrable_const (3*m/2)) hD.integral_prod_left hpoint
  rw [← integral_prod _ hD, ← hm] at hc
  linarith

omit [BorelSpace E] in
private theorem large_cell (μ : Measure E) [IsProbabilityMeasure μ] (T : Finset E)
    (hT : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4))
    (x : E) (m : ℝ) (hpos : 0 < m)
    (hx : 1/4 ≤ μ.real (closedBall x (2*m))) :
    ∃ c : E, 1/(4*(T.card+1):ℝ) ≤ μ.real (ball c (m/4)) := by
  by_contra! H
  have hcover := scaled_cover T hT x m hpos
  have hμ : μ.real (closedBall x (2*m)) ≤
      ∑ c ∈ T, μ.real (ball (x + m • c) (m/4)) :=
    (measureReal_mono hcover (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have hu : (∑ c ∈ T, μ.real (ball (x + m • c) (m/4))) ≤
      ∑ _c ∈ T, (1/(4*(T.card+1):ℝ)) :=
    Finset.sum_le_sum (fun c _ ↦ (H (x + m • c)).le)
  simp only [Finset.sum_const, nsmul_eq_mul] at hu
  have Z := (hx.trans (hμ.trans hu))
  have Z' : (1:ℝ)/4 ≤ (T.card:ℝ)/(4*(T.card+1)) := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using Z
  have R := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(T.card+1))).mp Z'
  linarith

/-- Any normed space with a compact radius-two ball has a uniform positive
variance-to-mean-squared constant for pairwise distances under probability laws. -/
theorem uniform_distance_variance (hcompact : IsCompact (closedBall (0:E) 2)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      let m := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
      Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) →
      Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) →
      κ*m^2 ≤ ∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ := by
  classical
  obtain ⟨S,_,hS,hCov⟩ := hcompact.finite_cover_balls (show (0:ℝ) < 1/4 by norm_num)
  let T := hS.toFinset
  have hTCov : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4) := by
    simpa [T] using hCov
  let b : ℝ := 1/(4*(T.card+1):ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b^2/4,by positivity,?_⟩
  intro μ _ m hD hV
  have hm₀ : 0 ≤ m := integral_nonneg (fun _ ↦ dist_nonneg)
  rcases eq_or_lt_of_le hm₀ with he | hp
  · simp only [← he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    exact integral_nonneg (fun _ ↦ sq_nonneg _)
  obtain ⟨x,hx⟩ := some_ball_large μ hD m rfl hp
  obtain ⟨c,hc⟩ := large_cell μ T hTCov x m hp hx
  let A := ball c (m/4)
  have hMeas : MeasurableSet (A ×ˢ A) := measurableSet_ball.prod measurableSet_ball
  have hDt : ∀ p : E × E, (A ×ˢ A).indicator (fun _ ↦ m^2/4) p ≤
      (dist p.1 p.2-m)^2 := by
    intro p
    by_cases h : p ∈ A ×ˢ A
    · rw [indicator_of_mem h]
      have h₁ : dist p.1 c < m/4 := h.1
      have h₂ : dist p.2 c < m/4 := h.2
      have hdist := dist_triangle_right p.1 p.2 c
      nlinarith [sq_nonneg (dist p.1 p.2-m), mul_nonneg (show 0 ≤ m/2-dist p.1 p.2 by linarith)
        (show 0 ≤ 3*m/2-dist p.1 p.2 by linarith)]
    · rw [indicator_of_notMem h]
      positivity
  have hcmp := integral_mono ((integrable_const (m^2/4)).indicator hMeas) hV hDt
  rw [MeasureTheory.integral_indicator hMeas, setIntegral_const, smul_eq_mul, measureReal_prod_prod] at hcmp
  have hh : b ≤ μ.real A := hc
  have hs : b^2 ≤ (μ.real A)^2 := pow_le_pow_left₀ hb.le hh 2
  calc
    b^2/4*m^2 = b^2*(m^2/4) := by ring
    _ ≤ (μ.real A)^2*(m^2/4) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by simpa only [pow_two] using hcmp

omit [NormedSpace ℝ E] [BorelSpace E] in
private theorem variance_dist_eq_second_sub (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℝ) (hm : m = ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ)
    (hD : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ))
    (hD2 : Integrable (fun p : E × E ↦ (dist p.1 p.2)^2) (μ.prod μ)) :
    (∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ) =
      (∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ)-m^2 := by
  have he : ∀ p : E × E, (dist p.1 p.2-m)^2 =
      (dist p.1 p.2)^2 - (2*m)*dist p.1 p.2 + m^2 := by intro p; ring
  have hInt := hD2.sub (hD.const_mul (2*m))
  have HH := integral_add hInt (integrable_const (m^2))
  simp only [Pi.sub_apply] at HH
  simp_rw [he]
  rw [HH, integral_sub hD2 (hD.const_mul (2*m)),
    MeasureTheory.integral_const_mul, ← hm]
  simp [Measure.real]
  ring

/-- Uniform control of the raw second moment of pairwise distance by its variance. -/
theorem distance_variance_controls_second (hcompact : IsCompact (closedBall (0:E) 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      let m := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
      Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) →
      Integrable (fun p : E × E ↦ (dist p.1 p.2)^2) (μ.prod μ) →
      (∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ) ≤
        C * ((∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ) - m^2) := by
  obtain ⟨κ,hκ,h⟩ := uniform_distance_variance hcompact
  refine ⟨1+κ⁻¹,by positivity,?_⟩
  intro μ _ m hD hD2
  have hInt : Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) := by
    have HI := (hD2.sub (hD.const_mul (2*m))).add (integrable_const (m^2))
    apply HI.congr
    filter_upwards [] with p
    change (dist p.1 p.2)^2 - (2*m)*dist p.1 p.2 + m^2 = (dist p.1 p.2-m)^2
    ring
  have H := h μ hD hInt
  change κ*m^2 ≤ _ at H
  rw [variance_dist_eq_second_sub μ m rfl hD hD2] at H
  have K := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hκ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at K
  linarith

end DistanceVarianceCoercive
#print axioms DistanceVarianceCoercive.distance_variance_controls_second
#print axioms DistanceVarianceCoercive.uniform_distance_variance

/- SPDX-License-Identifier: MIT -/

open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace DistanceVarianceTight

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform second moment bounds imply weak relative compactness of probability laws. -/
theorem compact_closure_of_uniform_second (S : Set (ProbabilityMeasure E)) (B : ℝ≥0)
    (hB : ∀ μ ∈ S, (∫⁻ x : E, ENNReal.ofReal (‖x‖^2) ∂(μ : Measure E)) ≤ (B:ℝ≥0∞)) :
    IsCompact (closure S) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · subst ε
    exact ⟨∅,isCompact_empty,fun _ _ ↦ le_top⟩
  have hepos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let R := Real.sqrt ((B:ℝ)/ε.toReal)+1
  have hp : 0 < R := by dsimp [R]; positivity
  refine ⟨closedBall (0:E) R,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hF : Measurable (fun x : E ↦ ENNReal.ofReal (‖x‖^2)) := by fun_prop
  have H := meas_ge_le_lintegral_div (μ := (μ : Measure E)) hF.aemeasurable
    (show ENNReal.ofReal (R^2) ≠ 0 by positivity)
    (show ENNReal.ofReal (R^2) ≠ ∞ by finiteness)
  have hsub : (closedBall (0:E) R)ᶜ ⊆ {x : E | ENNReal.ofReal (R^2) ≤ ENNReal.ofReal (‖x‖^2)} := by
    intro x hx
    have hdist : R < ‖x‖ := by
      have J : ¬ dist x 0 ≤ R := hx
      simpa using lt_of_not_ge J
    simpa using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp.le hdist.le 2)
  calc
    _ ≤ _ := (measure_mono hsub).trans H
    _ ≤ (B:ℝ≥0∞) / ENNReal.ofReal (R^2) := ENNReal.div_le_div_right (hB μ hμ) _
    _ ≤ ε := by
      apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp))) (by finiteness)).2
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hepos.le]
      have haux : (B:ℝ)/ε.toReal ≤ R^2 := by
        dsimp [R]
        have hb : 0 ≤ (B:ℝ)/ε.toReal := by positivity
        have heq := Real.sq_sqrt hb
        nlinarith [Real.sqrt_nonneg ((B:ℝ)/ε.toReal)]
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal ((div_le_iff₀ hepos).mp haux |>.trans_eq (mul_comm _ _))

end DistanceVarianceTight
#print axioms DistanceVarianceTight.compact_closure_of_uniform_second

open Filter
open scoped Topology
namespace DistanceVarianceTight

/-- Weak limits preserve domination by a fixed outer-regular measure. -/
theorem measure_cap_of_weak_limit {X ι : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    (cap : Measure X) [Measure.OuterRegular cap]
    (L : Filter ι) [L.NeBot] (P : ι → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (hμ : Tendsto P L (𝓝 μ))
    (hcap : ∀ᶠ i in L, (P i : Measure X) ≤ cap) : (μ : Measure X) ≤ cap := by
  apply Measure.le_iff'.mpr
  intro A
  by_contra! hd
  obtain ⟨U,hAU,hU,hlt⟩ := A.exists_isOpen_lt_of_lt _ hd
  have hL : (L.liminf fun i ↦ (P i : Measure X) U) ≤ cap U := by
    simpa using (liminf_le_liminf (hcap.mono fun _ hi ↦ hi U))
  exact (not_le_of_gt hlt)
    ((measure_mono hAU).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hU).trans hL))

end DistanceVarianceTight
#print axioms DistanceVarianceTight.measure_cap_of_weak_limit


open Filter
open scoped Topology
namespace DistanceVarianceTight

section Compact
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [CompactSpace X] in
theorem isClosed_measure_cap (cap : Measure X) [Measure.OuterRegular cap] :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) ≤ cap} := by
  let S : Set (ProbabilityMeasure X) := {μ | (μ : Measure X) ≤ cap}
  change IsClosed S
  apply isClosed_of_closure_subset
  intro μ hμ
  let : (𝓝[S] μ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hμ
  have ht : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) (𝓝[S] μ) (𝓝 μ) := nhdsWithin_le_nhds
  exact measure_cap_of_weak_limit cap (𝓝[S] μ) id μ ht self_mem_nhdsWithin

noncomputable def compactKernelVariance (f : C(X × X, ℝ))
    (μ : ProbabilityMeasure X) : ℝ :=
  (∫ p, (f p)^2 ∂((μ.prod μ) : Measure (X × X))) -
      (∫ p, f p ∂((μ.prod μ) : Measure (X × X)))^2

theorem continuous_compactKernelVariance (f : C(X × X, ℝ)) :
    Continuous (compactKernelVariance f) := by
  have hprod : Continuous (fun μ : ProbabilityMeasure X ↦ μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  let fsq : C(X × X, ℝ) := ⟨fun x ↦ (f x)^2, f.continuous.pow 2⟩
  have hi := (ProbabilityMeasure.continuous_integral_continuousMap f).comp hprod
  have hsq := (ProbabilityMeasure.continuous_integral_continuousMap fsq).comp hprod
  exact hsq.sub (hi.pow 2)

theorem exists_compact_capped_variance_min
    (cap : Measure X) [Measure.OuterRegular cap] (f : C(X × X, ℝ))
    (h : ∃ μ : ProbabilityMeasure X, (μ : Measure X) ≤ cap) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) ≤ cap ∧
      ∀ ν : ProbabilityMeasure X, (ν : Measure X) ≤ cap →
        compactKernelVariance f μ ≤ compactKernelVariance f ν := by
  obtain ⟨μ,hμ,hmin⟩ := (isClosed_measure_cap cap).isCompact.exists_isMinOn
    h (continuous_compactKernelVariance f).continuousOn
  exact ⟨μ,hμ,fun ν hν ↦ hmin hν⟩

end Compact
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_compact_capped_variance_min

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def pairDistVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(μ.prod μ)) -
    (∫ p : E × E, dist p.1 p.2 ∂(μ.prod μ)) ^ 2

theorem exists_supported_capped_variance_min (K : Set E) (hK : IsCompact K)
    (cap : Measure E)
    [Measure.OuterRegular (cap.comap (Subtype.val : K → E))]
    (h : ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → (ν : Measure E) Kᶜ = 0 →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → E := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet
  have hKf : range f = K := Subtype.range_coe
  let k : C(K × K, ℝ) :=
    ⟨fun p ↦ dist (f p.1) (f p.2), (continuous_subtype_val.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)⟩
  let push (μ : ProbabilityMeasure K) : ProbabilityMeasure E :=
    μ.map hf.measurable.aemeasurable
  let pull (ν : ProbabilityMeasure E) (hv : (ν : Measure E) Kᶜ = 0) : ProbabilityMeasure K :=
    ⟨(ν : Measure E).comap f, ⟨by
      rw [hf.comap_apply, image_univ, hKf]
      have hv' : ∀ᵐ x ∂(ν : Measure E), x ∈ K := by rw [ae_iff]; exact hv
      rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hv', measure_univ]⟩⟩
  have pull_le {ν : ProbabilityMeasure E} (hν : (ν : Measure E) ≤ cap)
      (hs : (ν : Measure E) Kᶜ = 0) :
      (pull ν hs : Measure K) ≤ cap.comap f := by
    apply Measure.le_iff'.mpr
    intro A
    change (ν : Measure E).comap f A ≤ cap.comap f A
    simp only [hf.comap_apply]
    exact hν _
  have push_pull (ν : ProbabilityMeasure E) (hs : (ν : Measure E) Kᶜ = 0) :
      (push (pull ν hs) : Measure E) = (ν : Measure E) := by
    change ((ν : Measure E).comap f).map f = (ν : Measure E)
    rw [hf.map_comap, hKf]
    exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hs)
  have cost (μ : ProbabilityMeasure K) :
      pairDistVariance (push μ : Measure E) = compactKernelVariance k μ := by
    change (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(((μ : Measure K).map f).prod
      ((μ : Measure K).map f))) -
      (∫ p : E × E, dist p.1 p.2 ∂(((μ : Measure K).map f).prod
      ((μ : Measure K).map f))) ^ 2 = _
    rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
    rw [(hf.prodMap hf).integral_map, (hf.prodMap hf).integral_map]
    rfl
  obtain ⟨ν,hν,hs⟩ := h
  obtain ⟨μ,hμ,hmin⟩ := exists_compact_capped_variance_min (cap.comap f) k
    ⟨pull ν hs, pull_le hν hs⟩
  refine ⟨push μ, ?_, ?_, ?_⟩
  · change (μ : Measure K).map f ≤ cap
    exact ((Measure.map_mono hμ hf.measurable).trans (by
      rw [hf.map_comap]
      exact Measure.restrict_le_self))
  · change (μ : Measure K).map f Kᶜ = 0
    rw [hf.map_apply]
    have hh : f ⁻¹' Kᶜ = ∅ := by
      ext x
      simp [f]
    rw [hh, measure_empty]
  · intro ρ hρ hρs
    rw [cost, ← push_pull ρ hρs, cost]
    exact hmin _ (pull_le hρ hρs)
end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_supported_capped_variance_min

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem exists_supported_capped_variance_min_of_finite (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (h : ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → (ν : Measure E) Kᶜ = 0 →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  let : IsFiniteMeasure (cap.comap (Subtype.val : K → E)) := ⟨by
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet, image_univ, Subtype.range_coe]
    exact hc⟩
  exact exists_supported_capped_variance_min K hK cap h
end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_supported_capped_variance_min_of_finite

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- It suffices to replace competitors no worse than the reference law by
capped laws of compact support with no increase in variance. -/
theorem exists_global_capped_variance_min_of_replacement (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ cap)
    (hrefs : (ref : Measure E) Kᶜ = 0)
    (hreplace : ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap →
      pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E) →
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        pairDistVariance (σ : Measure E) ≤ pairDistVariance (ν : Measure E)) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  obtain ⟨μ,hμ,hμs,hmin⟩ := exists_supported_capped_variance_min_of_finite K hK cap hc
    ⟨ref,href,hrefs⟩
  refine ⟨μ,hμ,hμs,?_⟩
  intro ν hν
  by_cases hle : pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E)
  · obtain ⟨σ,hσ,hσs,hvar⟩ := hreplace ν hν hle
    exact (hmin σ hσ hσs).trans hvar
  · exact (hmin ref href hrefs).trans (le_of_lt (lt_of_not_ge hle))

end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_global_capped_variance_min_of_replacement

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- It suffices to replace competitors no worse than the reference law by
capped laws of compact support with no increase in variance. -/
theorem exists_global_capped_variance_min_of_good_replacement (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (Good : ProbabilityMeasure E → Prop)
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ cap)
    (hrefs : (ref : Measure E) Kᶜ = 0)
    (hgood : ∀ μ : ProbabilityMeasure E, (μ : Measure E) Kᶜ = 0 → Good μ)
    (hreplace : ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → Good ν →
      pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E) →
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        pairDistVariance (σ : Measure E) ≤ pairDistVariance (ν : Measure E)) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧ Good μ ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → Good ν →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  obtain ⟨μ,hμ,hμs,hmin⟩ := exists_supported_capped_variance_min_of_finite K hK cap hc
    ⟨ref,href,hrefs⟩
  refine ⟨μ,hμ,hμs,hgood μ hμs,?_⟩
  intro ν hν hνg
  by_cases hle : pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E)
  · obtain ⟨σ,hσ,hσs,hvar⟩ := hreplace ν hν hνg hle
    exact (hmin σ hσ hσs).trans hvar
  · exact (hmin ref href hrefs).trans (le_of_lt (lt_of_not_ge hle))

end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_global_capped_variance_min_of_good_replacement

namespace DistanceVarianceTight
section CompactMoments
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem secondMoment_of_compact_support {K : Set E} (hK : IsCompact K)
    (μ : ProbabilityMeasure E) (hs : (μ : Measure E) Kᶜ = 0) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (μ : Measure E) := by
  let := μ.prop
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hμ : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hs
  apply (integrable_const ((max 0 R) ^ 2) : Integrable (fun _ : E ↦ (max 0 R) ^ 2)
    (μ : Measure E)).mono' (by fun_prop)
  filter_upwards [hμ] with x hx
  have hxR : ‖x‖ ≤ R := by simpa [dist_zero_right] using hR hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg x, le_max_right 0 R]
end CompactMoments
end DistanceVarianceTight
#print axioms DistanceVarianceTight.secondMoment_of_compact_support

namespace DistanceVarianceTight
section Center
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem recenter_capped_variance (cap : Measure E)
    (hinv : ∀ a : E, cap.map (fun x ↦ x + a) = cap)
    (μ : ProbabilityMeasure E) (hcap : (μ : Measure E) ≤ cap)
    (h₂ : Integrable (fun x : E ↦ ‖x‖^2) (μ : Measure E)) :
    ∃ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap ∧
      Integrable (fun x : E ↦ ‖x‖^2) (ν : Measure E) ∧
      (∫ x : E, x ∂(ν : Measure E)) = 0 ∧
      pairDistVariance (ν : Measure E) = pairDistVariance (μ : Measure E) := by
  let m : E := ∫ x : E, x ∂(μ : Measure E)
  let e := MeasurableEquiv.addRight (-m)
  let f : E → E := e
  have hf : MeasurableEmbedding f := e.measurableEmbedding
  let ν : ProbabilityMeasure E := μ.map hf.measurable.aemeasurable
  let := μ.prop
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · change (μ : Measure E).map f ≤ cap
    exact (Measure.map_mono hcap hf.measurable).trans_eq (hinv (-m))
  · change Integrable (fun x : E ↦ ‖x‖^2) ((μ : Measure E).map f)
    rw [hf.integrable_map_iff]
    have hm : Integrable (fun x : E ↦ 2 * ‖x‖ ^ 2 + 2 * ‖m‖ ^ 2) (μ : Measure E) :=
      (h₂.const_mul 2).add (integrable_const _)
    have hg : Measurable (fun x : E ↦ ‖x‖ ^ 2) := by fun_prop
    apply hm.mono' (hg.comp hf.measurable).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖x + -m‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖x + -m‖ ≤ ‖x‖ + ‖m‖ := by simpa using norm_add_le x (-m)
    nlinarith [norm_nonneg (x + -m), norm_nonneg x, norm_nonneg m, sq_nonneg (‖x‖ - ‖m‖)]
  · change (∫ x : E, x ∂((μ : Measure E).map f)) = 0
    rw [hf.integral_map]
    have hx : Integrable (fun x : E ↦ x) (μ : Measure E) := by
      refine (integrable_norm_iff (measurable_id.aestronglyMeasurable : AEStronglyMeasurable
        (fun x : E ↦ x) (μ : Measure E))).mp ?_
      apply (h₂.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
      filter_upwards [] with x
      change ‖‖x‖‖ ≤ ‖x‖ ^ 2 + 1
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    change (∫ x : E, x + -m ∂(μ : Measure E)) = 0
    rw [integral_add hx (integrable_const _), MeasureTheory.integral_const]
    simp [m]
  · unfold pairDistVariance
    change (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(((μ : Measure E).map f).prod
      ((μ : Measure E).map f))) -
      (∫ p : E × E, dist p.1 p.2 ∂(((μ : Measure E).map f).prod
      ((μ : Measure E).map f))) ^ 2 = _
    rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
    rw [(hf.prodMap hf).integral_map, (hf.prodMap hf).integral_map]
    change (∫ p : E × E, dist (p.1 + -m) (p.2 + -m)^2 ∂((μ : Measure E).prod μ)) -
      (∫ p : E × E, dist (p.1 + -m) (p.2 + -m) ∂((μ : Measure E).prod μ))^2 = _
    simp [dist_eq_norm]
end Center
end DistanceVarianceTight
#print axioms DistanceVarianceTight.recenter_capped_variance


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem pairDistVariance_agrees (μ : Measure E) :
    DistanceVarianceTight.pairDistVariance μ = pairDistanceVariance μ := by
  simp only [DistanceVarianceTight.pairDistVariance, pairDistanceVariance, innerSpaceMean, dist_eq_norm]

theorem uniform_centered_mean_coercivity :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {c : ℝ≥0∞} {μ : Measure E}, CenteredCappedLaw c μ →
      κ * (innerSpaceMean μ μ)^2 ≤ pairDistanceVariance μ := by
  obtain ⟨κ,hκ,hco⟩ := DistanceVarianceCoercive.uniform_distance_variance
    (isCompact_closedBall (0 : E) 2)
  refine ⟨κ,hκ,?_⟩
  intro c μ hμ
  let := hμ.probability
  let m : ℝ := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
  have hd : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) := by
    apply ((hμ.firstMoment.comp_fst μ).add (hμ.firstMoment.comp_snd μ)).mono' (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact norm_sub_le _ _
  have hd2 : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) (μ.prod μ) := by
    apply (((hμ.h₂.comp_fst μ).const_mul 2).add ((hμ.h₂.comp_snd μ).const_mul 2)).mono'
      (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2 ^ 2‖ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le p.1 p.2
    rw [← dist_eq_norm] at h
    nlinarith [dist_nonneg (x := p.1) (y := p.2), norm_nonneg p.1, norm_nonneg p.2,
      sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have heq (p : E × E) : (dist p.1 p.2-m)^2 =
      (dist p.1 p.2 ^ 2 - (2*m) * dist p.1 p.2) + m^2 := by ring
  have hi := (hd2.sub (hd.const_mul (2*m))).add (integrable_const (m^2))
  have hv : Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) :=
    hi.congr (Filter.Eventually.of_forall fun p ↦ (heq p).symm)
  have H := hco μ hd hv
  change κ * m^2 ≤ ∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ at H
  simp_rw [heq] at H
  have HI := integral_add (hd2.sub (hd.const_mul (2*m))) (integrable_const (m^2))
  simp only [Pi.sub_apply] at HI
  rw [HI, integral_sub hd2 (hd.const_mul (2*m)), MeasureTheory.integral_const_mul] at H
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at H
  have hm : m = innerSpaceMean μ μ := by simp only [m, innerSpaceMean, dist_eq_norm]
  rw [hm] at H
  rw [pairDistanceVariance]
  simp only [dist_eq_norm] at H
  rw [← show innerSpaceMean μ μ = (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ) from rfl] at H
  nlinarith

private theorem cap_translate (c : ℝ≥0∞) (a : E) :
    (c • (volume : Measure E)).map (fun x ↦ x+a) = c • (volume : Measure E) := by
  rw [Measure.map_smul, map_add_right_eq_self]

theorem exists_centered_capped_minimizer_of_reference {c : ℝ≥0∞} (hc : c < ∞)
    (R : ℝ) (hR : 0 ≤ R)
    (hrefcap : 1 ≤ (c • (volume : Measure E)) (closedBall 0 R))
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ c • (volume : Measure E))
    (hrefs : (ref : Measure E) (closedBall 0 R)ᶜ = 0) :
    ∃ μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨κ,hκ,hco⟩ := uniform_centered_mean_coercivity (E := E)
  let V := pairDistanceVariance (ref : Measure E)
  let M := Real.sqrt (max 0 (V / κ))
  let L := R + 2*M
  let K := closedBall (0:E) L
  let cap : Measure E := c • (volume : Measure E)
  have hML : 0 ≤ M := Real.sqrt_nonneg _
  have hRL : R ≤ L := by dsimp [L]; linarith
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKfin : cap K < ∞ := by
    change (c • (volume : Measure E)) K < ∞
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc hK.measure_lt_top
  have hrefK : (ref : Measure E) Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (closedBall_subset_closedBall hRL)) hrefs
  let Good : ProbabilityMeasure E → Prop := fun ν ↦
    Integrable (fun x : E ↦ ‖x‖^2) (ν : Measure E)
  have hgood (ν : ProbabilityMeasure E) (h : (ν : Measure E) Kᶜ = 0) : Good ν :=
    DistanceVarianceTight.secondMoment_of_compact_support hK ν h
  have hrepl (ν : ProbabilityMeasure E) (hν : (ν : Measure E) ≤ cap) (hν₂ : Good ν)
      (hvar : DistanceVarianceTight.pairDistVariance (ν : Measure E) ≤
        DistanceVarianceTight.pairDistVariance (ref : Measure E)) :
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        DistanceVarianceTight.pairDistVariance (σ : Measure E) ≤
          DistanceVarianceTight.pairDistVariance (ν : Measure E) := by
    obtain ⟨ν',hν'cap,hν'₂,hν'0,hν'eq⟩ :=
      DistanceVarianceTight.recenter_capped_variance cap (cap_translate c) ν hν hν₂
    have hn : CenteredCappedLaw c (ν' : Measure E) :=
      ⟨ν'.prop,hν'cap,hν'₂,hν'0⟩
    rw [pairDistVariance_agrees, pairDistVariance_agrees] at hν'eq hvar
    have hnV : pairDistanceVariance (ν' : Measure E) ≤ V := hν'eq.trans_le hvar
    let m := innerSpaceMean (ν' : Measure E) (ν' : Measure E)
    have hm : 0 ≤ m := integral_nonneg (fun _ ↦ norm_nonneg _)
    have hmsq : m^2 ≤ M^2 := by
      have hh : κ*m^2 ≤ V := (hco hn).trans hnV
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact ((le_div_iff₀ hκ).mpr (by simpa [mul_comm] using hh)).trans (le_max_right _ _)
    have htail : R + 2*m ≤ L := by dsimp [L]; nlinarith
    obtain ⟨σ,hσ,hσc,hσs,hσv⟩ := capped_tail_variance_nonincrease hn hc R L hR htail hrefcap
    refine ⟨⟨σ,hσ⟩,hσc,hσs,?_⟩
    rw [pairDistVariance_agrees, pairDistVariance_agrees]
    exact hσv.trans_eq hν'eq
  obtain ⟨μ,hμc,_,hμ₂,hmin⟩ :=
    DistanceVarianceTight.exists_global_capped_variance_min_of_good_replacement
      K hK cap hKfin Good ref href hrefK hgood hrepl
  obtain ⟨μ',hμ'cap,hμ'₂,hμ'0,hμ'eq⟩ :=
    DistanceVarianceTight.recenter_capped_variance cap (cap_translate c) μ hμc hμ₂
  refine ⟨μ', ⟨μ'.prop,hμ'cap,hμ'₂,hμ'0⟩, ?_⟩
  intro ν hν
  have hv := hmin ⟨ν,hν.probability⟩ hν.cap hν.h₂
  rw [pairDistVariance_agrees, pairDistVariance_agrees] at hμ'eq hv
  exact hμ'eq.trans_le hv

end VarianceCut
#print axioms VarianceCut.exists_centered_capped_minimizer_of_reference

open MeasureTheory Set
open scoped ENNReal

namespace VarianceTail

theorem exists_capped_unit_ball_radius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 0 < Module.finrank ℝ E) {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (c • (volume : Measure E)) (Metric.closedBall 0 r) = 1 := by
  let d := Module.finrank ℝ E
  let V := (volume : Measure E) (Metric.closedBall 0 1)
  let u := c * V
  have hV₀ : 0 < V := Metric.measure_closedBall_pos volume (0 : E) zero_lt_one
  have hVfin : V < ∞ := (isCompact_closedBall (0:E) 1).measure_lt_top
  have hu₀ : u ≠ 0 := mul_ne_zero hc₀ hV₀.ne'
  have hufin : u ≠ ∞ := (ENNReal.mul_lt_top hc hVfin).ne
  have hui₀ : u⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hufin
  have huifin : u⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hu₀
  let r := (u⁻¹).toReal ^ (d:ℝ)⁻¹
  have hp : 0 < (u⁻¹).toReal := ENNReal.toReal_pos hui₀ huifin
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  refine ⟨r, hr, ?_⟩
  have hpower : r ^ d = (u⁻¹).toReal :=
    Real.rpow_inv_natCast_pow hp.le (Nat.ne_of_gt hd)
  rw [Measure.smul_apply, smul_eq_mul, Measure.addHaar_closedBall' _ _ hr.le]
  change c * (ENNReal.ofReal (r ^ d) * V) = _
  rw [hpower, ENNReal.ofReal_toReal huifin, mul_left_comm c, ← show u = c * V from rfl]
  exact ENNReal.inv_mul_cancel hu₀ hufin

#print axioms VarianceTail.exists_capped_unit_ball_radius

end VarianceTail


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_centered_capped_minimizer
    (hd : 0 < Module.finrank ℝ E) {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃ μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨R,hR,hmass⟩ := VarianceTail.exists_capped_unit_ball_radius (E:=E) hd hc hc₀
  let cap : Measure E := c • (volume : Measure E)
  let K := closedBall (0:E) R
  let ref : ProbabilityMeasure E := ⟨cap.restrict K, ⟨by rwa [Measure.restrict_apply_univ]⟩⟩
  have href : (ref : Measure E) ≤ cap := Measure.restrict_le_self
  have hzero : (ref : Measure E) Kᶜ = 0 := by
    change cap.restrict K Kᶜ = 0
    rw [Measure.restrict_apply' isClosed_closedBall.measurableSet, compl_inter_self, measure_empty]
  exact exists_centered_capped_minimizer_of_reference hc R hR.le hmass.ge ref href hzero

end VarianceCut
#print axioms VarianceCut.exists_centered_capped_minimizer

open MeasureTheory Set
open scoped ENNReal
namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def pairVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) -
    (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ)^2

noncomputable def uniformOn (v : ℝ≥0∞) (S : Set E) : Measure E :=
  (v⁻¹ • (volume : Measure E)).restrict S

structure CappedCentered (c : ℝ≥0∞) (μ : Measure E) : Prop where
  probability : IsProbabilityMeasure μ
  cap : μ ≤ c • (volume : Measure E)
  second : Integrable (fun x : E => ‖x‖^2) μ
  centered : (∫ x : E, x ∂μ) = 0

def SetCompetitor (v : ℝ≥0∞) (S : Set E) : Prop :=
  MeasurableSet S ∧ (volume : Measure E) S = v ∧
  Integrable (fun z : E × E => ‖z.1 - z.2‖^2) ((uniformOn v S).prod (uniformOn v S))

theorem variance_map_add (μ : Measure E) [IsProbabilityMeasure μ] (b : E) :
    pairVariance (μ.map (fun x : E => x + b)) = pairVariance μ := by
  have hf : Measurable (fun x : E => x + b) := by fun_prop
  have hp : Measurable (Prod.map (fun x : E => x + b) (fun x : E => x + b)) :=
    hf.prodMap hf
  unfold pairVariance
  rw [Measure.map_prod_map μ μ hf hf]
  rw [integral_map hp.aemeasurable (show Measurable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) by fun_prop).aestronglyMeasurable,
    integral_map hp.aemeasurable (show Measurable (fun p : E × E => ‖p.1 - p.2‖) by fun_prop).aestronglyMeasurable]
  simp [Prod.map]

theorem uniformOn_probability (v : ℝ≥0∞) (S : Set E) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hS : (volume : Measure E) S = v) : IsProbabilityMeasure (uniformOn v S) := by
  constructor
  rw [uniformOn, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, hS,
    ENNReal.inv_mul_cancel hv hvt]

theorem uniformOn_cap (v : ℝ≥0∞) (S : Set E) :
    uniformOn v S ≤ v⁻¹ • (volume : Measure E) :=
  Measure.restrict_le_self

theorem uniformOn_translate (v : ℝ≥0∞) (S : Set E) (b : E) :
    (uniformOn v S).map (fun x : E => x + b) =
      uniformOn v ((fun x : E => x - b) ⁻¹' S) := by
  let T : E ≃ᵐ E := MeasurableEquiv.addRight b
  have hT : (T : E → E) = fun x : E => x + b := rfl
  rw [← hT]
  unfold uniformOn
  have hs : T ⁻¹' ((fun x : E => x - b) ⁻¹' S) = S := by
    ext x
    simp [hT]
  calc
    _ = ((v⁻¹ • (volume : Measure E)).restrict (T ⁻¹' ((fun x : E => x - b) ⁻¹' S))).map T := by rw [hs]
    _ = _ := by
      rw [← T.measurableEmbedding.restrict_map, Measure.map_smul, hT, (measurePreserving_add_right volume b).map_eq]

theorem recenter_cap (c : ℝ≥0∞) (μ : Measure E) [IsProbabilityMeasure μ]
    (hcap : μ ≤ c • (volume : Measure E)) (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    CappedCentered c (μ.map (fun x : E => x + -(∫ z : E, z ∂μ))) := by
  let b := -(∫ z : E, z ∂μ)
  let f := fun x : E => x + b
  have hf : Measurable f := by dsimp [f]; fun_prop
  change CappedCentered c (μ.map f)
  refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_, ?_⟩
  · have hh := Measure.map_mono hcap hf
    rwa [Measure.map_smul, show μ.map f = μ.map f from rfl,
      show Measure.map f (volume : Measure E) = volume from
      (measurePreserving_add_right volume b).map_eq] at hh
  · apply (integrable_map_measure (by fun_prop) hf.aemeasurable).2
    refine ((h₂.const_mul 2).add (integrable_const (2 * ‖b‖^2))).mono' (by fun_prop) ?_
    filter_upwards with x
    change ‖(‖x+b‖ ^ 2 : ℝ)‖ ≤ 2 * ‖x‖^2 + 2 * ‖b‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_add_le x b, norm_nonneg (x+b), add_nonneg (norm_nonneg x) (norm_nonneg b),
      sq_nonneg (‖x‖-‖b‖), mul_nonneg (sub_nonneg.mpr (norm_add_le x b))
        (show 0 ≤ ‖x‖ + ‖b‖ + ‖x+b‖ by positivity)]
  · have hnorm : Integrable (fun x : E => ‖x‖) μ := by
      refine ((integrable_const (1 : ℝ)).add h₂).mono' (by fun_prop) ?_
      filter_upwards with x
      change ‖(‖x‖ : ℝ)‖ ≤ 1 + ‖x‖ ^ 2
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖-1/2)]
    have hi : Integrable (fun x : E => x) μ := (integrable_norm_iff (by fun_prop)).mp hnorm
    rw [integral_map hf.aemeasurable (by fun_prop)]
    change (∫ x : E, x + b ∂μ) = 0
    rw [integral_add hi (integrable_const b)]
    simp [b]

theorem second_iff_pair_second (μ : Measure E) [IsProbabilityMeasure μ] :
    Integrable (fun x : E => ‖x‖^2) μ ↔
      Integrable (fun z : E × E => ‖z.1 - z.2‖^2) (μ.prod μ) := by
  constructor
  · intro h
    refine (((h.comp_fst μ).const_mul 2).add ((h.comp_snd μ).const_mul 2)).mono'
      ((show Measurable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) by fun_prop).aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖(‖z.1-z.2‖^2 : ℝ)‖ ≤ 2 * ‖z.1‖^2 + 2 * ‖z.2‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖z.1‖-‖z.2‖), mul_nonneg (sub_nonneg.mpr (norm_sub_le z.1 z.2))
      (show 0 ≤ ‖z.1‖ + ‖z.2‖ + ‖z.1-z.2‖ by positivity)]
  · intro h
    obtain ⟨y,hy⟩ := h.prod_left_ae.exists
    refine ((hy.const_mul 2).add (integrable_const (2 * ‖y‖^2))).mono' (by fun_prop) ?_
    filter_upwards with x
    change ‖(‖x‖^2 : ℝ)‖ ≤ 2 * ‖x-y‖^2 + 2 * ‖y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
    nlinarith [sq_nonneg (‖x-y‖-‖y‖), mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ ‖x-y‖ + ‖y‖ + ‖x‖ by positivity)]

def shell (a b : ℝ) : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shell_measurable (a b : ℝ) : MeasurableSet (shell (E := E) a b) := by
  have h : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
  exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

theorem uniformOn_same_law_ae (v : ℝ≥0∞) (hv : v ≠ ∞)
    {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : uniformOn v S = uniformOn v T) : S =ᵐ[(volume : Measure E)] T := by
  have aux {P Q : Set E} (hp : MeasurableSet P) (hq : MeasurableSet Q)
      (heq : uniformOn v P = uniformOn v Q) : (volume : Measure E) (P \ Q) = 0 := by
    have h₀ := congrArg (fun m : Measure E => m (P \ Q)) heq
    rw [uniformOn, uniformOn, Measure.restrict_apply (hp.diff hq),
      Measure.restrict_apply (hp.diff hq), Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, inter_eq_left.mpr sdiff_subset] at h₀
    have hempty : (P \ Q) ∩ Q = ∅ := by ext x; simp
    rw [hempty, measure_empty, mul_zero] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (ENNReal.inv_ne_zero.mpr hv)
  exact ae_eq_set.mpr ⟨aux hS hT h, aux hT hS h.symm⟩

theorem global_capped_minimizer_to_sets_positive_hole (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (μ : Measure E) (hμ : CappedCentered v⁻¹ μ)
    (hmin : ∀ ν : Measure E, CappedCentered v⁻¹ ν → pairVariance μ ≤ pairVariance ν)
    (hshape : ∀ ν : Measure E, CappedCentered v⁻¹ ν →
      (∀ ξ : Measure E, CappedCentered v⁻¹ ξ → pairVariance ν ≤ pairVariance ξ) →
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ ν = uniformOn v (shell a b)) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  obtain ⟨a,b,ha,hab,hEq⟩ := hshape μ hμ hmin
  let S₀ : Set E := shell a b
  have hμS : μ = uniformOn v S₀ := hEq
  let : IsProbabilityMeasure μ := hμ.probability
  have hV : (volume : Measure E) S₀ = v := by
    have e := measure_univ (μ := μ)
    rw [hμS, uniformOn, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at e
    have e' := congrArg (fun u : ℝ≥0∞ => v * u) e
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hv hvt, one_mul, mul_one] using e'
  have hS₀ : SetCompetitor v S₀ := by
    refine ⟨shell_measurable a b, hV, ?_⟩
    rw [← hμS]
    exact (second_iff_pair_second μ).mp hμ.second
  have comp : ∀ S : Set E, SetCompetitor v S →
      ∃ z : E, ∃ ν : Measure E, CappedCentered v⁻¹ ν ∧
        ν = uniformOn v ((fun x : E => x - z) ⁻¹' S) ∧
          pairVariance ν = pairVariance (uniformOn v S) := by
    intro S h
    let σ := uniformOn v S
    let z := ∫ x : E, x ∂σ
    let : IsProbabilityMeasure σ := uniformOn_probability v S hv hvt h.2.1
    refine ⟨-z, σ.map (fun x : E => x + -z), ?_, uniformOn_translate v S (-z),
      variance_map_add σ (-z)⟩
    exact recenter_cap v⁻¹ σ (uniformOn_cap v S) ((second_iff_pair_second σ).mpr h.2.2)
  refine ⟨⟨a,b,ha,hab,hS₀,?_⟩, ?_⟩
  · intro S hS
    obtain ⟨z,ν,hν,_,hvar⟩ := comp S hS
    rw [← hμS, ← hvar]
    exact hmin ν hν
  · intro S hS hsmin
    obtain ⟨z,ν,hν,hνS,hvar⟩ := comp S hS
    have hνmin : ∀ ξ : Measure E, CappedCentered v⁻¹ ξ → pairVariance ν ≤ pairVariance ξ := by
      intro ξ hξ
      rw [hvar]
      exact (hsmin S₀ hS₀).trans (hμS ▸ hmin ξ hξ)
    obtain ⟨a',b',ha',hab',heq⟩ := hshape ν hν hνmin
    have hae : ((fun x : E => x-z) ⁻¹' S) =ᵐ[(volume : Measure E)] shell a' b' :=
      uniformOn_same_law_ae v hvt ((by fun_prop : Measurable (fun x : E => x-z)) hS.1)
        (shell_measurable a' b') (hνS.symm.trans heq)
    have hp : MeasurePreserving (fun x : E => x+z) volume volume :=
      measurePreserving_add_right volume z
    have he := hp.quasiMeasurePreserving.tendsto_ae.eventually hae
    refine ⟨-z,a',b',ha',hab',?_⟩
    filter_upwards [he] with x hx
    change (x + z - z ∈ S) = (x + z ∈ shell a' b') at hx
    change (x ∈ S) = (x - (-z) ∈ shell a' b')
    simpa only [add_sub_cancel_right, sub_neg_eq_add] using hx

end DistanceVarianceSet
#print axioms DistanceVarianceSet.global_capped_minimizer_to_sets_positive_hole

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A positive-hole spherical shell cannot agree a.e. with a convex set. -/
theorem convex_not_ae_eq_positive_hole_shell {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : Set E} (hconv : Convex ℝ K) :
    ¬ (K =ᵐ[(volume : Measure E)] {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}) := by
  intro hAE
  let A : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  let U : Set E := {x : E | a < ‖x‖^2 ∧ ‖x‖^2 < b}
  have hUopen : IsOpen U :=
    (isOpen_Ioi.preimage (continuous_norm.pow 2)).inter
      (isOpen_Iio.preimage (continuous_norm.pow 2))
  have hclos : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null ?_ (hconv.addHaar_frontier volume), ?_⟩
    · exact fun x hx => ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hAB : closure K =ᵐ[(volume : Measure E)] A := hclos.trans hAE
  have hUc : U ⊆ closure K := by
    intro x hx
    by_contra hxc
    let T := U ∩ (closure K)ᶜ
    have hT : IsOpen T := hUopen.inter isClosed_closure.isOpen_compl
    have hzne : T.Nonempty := ⟨x, hx, hxc⟩
    have hsub : T ⊆ A \ closure K := fun _ hy => ⟨⟨hy.1.1.le,hy.1.2.le⟩,hy.2⟩
    exact (hT.measure_pos volume hzne).ne' (measure_mono_null hsub (ae_eq_set.mp hAB).2)
  obtain ⟨e,he⟩ := exists_norm_eq E (Real.sqrt_nonneg ((a+b)/2))
  have hesq : ‖e‖^2 = (a+b)/2 := by rw [he, Real.sq_sqrt (by linarith)]
  have heU : e ∈ U := ⟨by rw [hesq]; linarith, by rw [hesq]; linarith⟩
  have hnU : -e ∈ U := by simpa [U] using heU
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hUopen e heU
  let d := min (ε/2) (Real.sqrt a)
  have hd : 0 < d := lt_min (by positivity) (Real.sqrt_pos.mpr ha)
  let B : Set E := ball 0 d
  have hBclos : B ⊆ closure K := by
    intro z hz
    have hnorm : ‖z‖ < d := by simpa only [B,mem_ball,dist_zero_right] using hz
    have hε' : 2*‖z‖ < ε := by
      have hh := hnorm.trans_le (min_le_left (ε/2) (Real.sqrt a))
      linarith
    have hx : (2:ℝ) • z + e ∈ closure K := by
      apply hUc (hεU ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
      simpa using hε'
    have hzEq : (1/2:ℝ) • ((2:ℝ) • z + e) + (1/2:ℝ) • (-e) = z := by module
    rw [← hzEq]
    exact hconv.closure hx (hUc hnU) (by norm_num) (by norm_num) (by norm_num)
  have hBA : B ⊆ closure K \ A := by
    intro z hz
    refine ⟨hBclos hz, ?_⟩
    have hnorm : ‖z‖ < d := by simpa only [B,mem_ball,dist_zero_right] using hz
    have hh := hnorm.trans_le (min_le_right (ε/2) (Real.sqrt a))
    have hsq : ‖z‖^2 < a := by
      have h := pow_lt_pow_left₀ hh (norm_nonneg z) (by decide : (2:ℕ) ≠ 0)
      rwa [Real.sq_sqrt ha.le] at h
    exact fun hz => (not_le_of_gt hsq) hz.1
  exact (measure_ball_pos (volume : Measure E) 0 hd).ne'
    (measure_mono_null hBA (ae_eq_set.mp hAB).1)

end VarianceDFive
#print axioms VarianceDFive.convex_not_ae_eq_positive_hole_shell
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical
namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def pairEvariance (μ : Measure E) : ℝ≥0∞ :=
  evariance (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ)

theorem pairEvariance_eq (μ : Measure E) [IsProbabilityMeasure μ] :
    pairEvariance μ = if Integrable (fun p : E × E => ‖p.1 - p.2‖^2) (μ.prod μ)
      then ENNReal.ofReal (pairVariance μ) else ∞ := by
  classical
  have hM : AEStronglyMeasurable (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) := by fun_prop
  have hI := memLp_two_iff_integrable_sq hM
  unfold pairEvariance
  split_ifs with h
  · have hp := hI.mpr h
    rw [← hp.ofReal_variance_eq, variance_eq_sub hp]
    rfl
  · exact evariance_eq_top hM (fun q => h (hI.mp q))

theorem pairVariance_nonneg (μ : Measure E) [IsProbabilityMeasure μ]
    (h : Integrable (fun p : E × E => ‖p.1 - p.2‖^2) (μ.prod μ)) :
    0 ≤ pairVariance μ := by
  have hM : AEStronglyMeasurable (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) := by fun_prop
  have hEq := variance_eq_sub ((memLp_two_iff_integrable_sq hM).mpr h)
  rw [← show variance (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) = pairVariance μ from hEq]
  exact variance_nonneg _ _

end DistanceVarianceSet

namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal
open MeasureTheory Set

theorem prescribed_volume_dim_ge_five_positive_hole_shell_from_capped_existence
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : 5 ≤ Module.finrank ℝ E)
    (hex : ∃ μ : Measure E, VarianceCut.CenteredCappedLaw v⁻¹ μ ∧
      ∀ ν : Measure E, VarianceCut.CenteredCappedLaw v⁻¹ ν →
        VarianceCut.pairDistanceVariance μ ≤ VarianceCut.pairDistanceVariance ν) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  obtain ⟨μ, hμ, hmin⟩ := hex
  refine global_capped_minimizer_to_sets_positive_hole v hv hvt μ
    ⟨hμ.probability,hμ.cap,hμ.h₂,hμ.centered⟩ (fun ν hν => ?_) ?_
  · exact hmin ν ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
  · intro ν hν hνmin
    exact VarianceDGeFive.centered_minimizer_shell_positive_hole_dim_ge_five
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)) (ENNReal.inv_ne_zero.mpr hvt)
      ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
      (fun ξ hξ => hνmin ξ ⟨hξ.probability,hξ.cap,hξ.h₂,hξ.centered⟩) hd

end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_dim_ge_five_positive_hole_shell_from_capped_existence


namespace DistanceVarianceSet
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem prescribed_volume_dim_ge_five_positive_hole_shell_minimizer_and_all_optima
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : 5 ≤ Module.finrank ℝ E) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  exact prescribed_volume_dim_ge_five_positive_hole_shell_from_capped_existence v hv hvt hd
    (VarianceCut.exists_centered_capped_minimizer (show 0 < Module.finrank ℝ E from by omega)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)) (ENNReal.inv_ne_zero.mpr hvt))

end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_dim_ge_five_positive_hole_shell_minimizer_and_all_optima





namespace DistanceVarianceSet
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem optimizer_dim_ge_five_no_convex_representative
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : 5 ≤ Module.finrank ℝ E) {S : Set E} (hS : SetCompetitor v S)
    (hmin : ∀ T : Set E, SetCompetitor v T →
      pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T))
    {K : Set E} (hK : Convex ℝ K) :
    ¬ (K =ᵐ[(volume : Measure E)] S) := by
  intro hKS
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨z,a,b,ha,hab,h⟩ :=
    (prescribed_volume_dim_ge_five_positive_hole_shell_minimizer_and_all_optima v hv hvt hd).2 S hS hmin
  let K' : Set E := (fun x : E => x + z) ⁻¹' K
  have hK' : Convex ℝ K' := by
    intro x hx y hy p q hp hq hpq
    change (p • x + q • y) + z ∈ K
    have hx' : x + z ∈ K := hx
    have hy' : y + z ∈ K := hy
    have hh := hK hx' hy' hp hq hpq
    have heq : p • (x + z) + q • (y + z) = (p • x + q • y) + z := by
      simp only [smul_add]
      rw [add_add_add_comm, ← add_smul, hpq, one_smul]
    rwa [heq] at hh
  have hp : MeasurePreserving (fun x : E => x + z) volume volume :=
    measurePreserving_add_right volume z
  apply VarianceDFive.convex_not_ae_eq_positive_hole_shell ha hab hK'
  filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually (hKS.trans h)] with x hx
  change (x + z ∈ K) = (x + z - z ∈ shell a b) at hx
  change (x + z ∈ K) = (a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b)
  simpa only [add_sub_cancel_right, shell, mem_ofPred_eq] using hx
end DistanceVarianceSet
#print axioms DistanceVarianceSet.optimizer_dim_ge_five_no_convex_representative


namespace DistanceVarianceSet
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem prescribed_volume_dim_ge_five_positive_hole_evariance_minimizer_and_all_optima
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) (hd : 5 ≤ Module.finrank ℝ E) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairEvariance (uniformOn v (shell (E := E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
        pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
      (∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨⟨a,b,ha,hab,hB,hmin⟩,hclass⟩ :=
    prescribed_volume_dim_ge_five_positive_hole_shell_minimizer_and_all_optima (E:=E) v hv hvt hd
  let B := shell (E:=E) a b
  have probability (S : Set E) (hvol : (volume : Measure E) S = v) :
      IsProbabilityMeasure (uniformOn v S) := uniformOn_probability v S hv hvt hvol
  let _ := probability B hB.2.1
  have hbeq : pairEvariance (uniformOn v B) = ENNReal.ofReal (pairVariance (uniformOn v B)) := by
    rw [pairEvariance_eq, if_pos hB.2.2]
  refine ⟨⟨a,b,ha,hab,hB,?_⟩, ?_⟩
  · intro S hS hvol
    let _ := probability S hvol
    rw [show shell a b = B from rfl, hbeq, pairEvariance_eq]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (hmin S ⟨hS,hvol,h⟩)
    · exact le_top
  · intro S hS hvol hopt
    let _ := probability S hvol
    have hfin : Integrable (fun p : E × E => ‖p.1 - p.2‖^2)
        ((uniformOn v S).prod (uniformOn v S)) := by
      by_contra hn
      have hh := hopt B hB.1 hB.2.1
      rw [hbeq, pairEvariance_eq, if_neg hn] at hh
      exact ENNReal.ofReal_ne_top (top_unique hh)
    have hSC : SetCompetitor v S := ⟨hS,hvol,hfin⟩
    have hopt' : ∀ T : Set E, SetCompetitor v T →
        pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T) := by
      intro T hT
      let _ := probability T hT.2.1
      have hh := hopt T hT.1 hT.2.1
      rw [pairEvariance_eq, pairEvariance_eq, if_pos hfin, if_pos hT.2.2] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (pairVariance_nonneg _ hT.2.2)).mp hh
    exact ⟨hclass S hSC hopt', fun _ hK =>
      optimizer_dim_ge_five_no_convex_representative v hv hvt hd hSC hopt' hK⟩
end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_dim_ge_five_positive_hole_evariance_minimizer_and_all_optima
