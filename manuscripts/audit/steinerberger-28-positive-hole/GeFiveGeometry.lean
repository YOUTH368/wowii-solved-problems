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
