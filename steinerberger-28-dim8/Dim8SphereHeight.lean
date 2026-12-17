import UniqueVerifiedCoupledGamma

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDEight

abbrev Transverse := EuclideanSpace ℝ (Fin 7)
abbrev Space := WithLp 2 (Transverse × ℝ)
abbrev toSpace := @WithLp.toLp 2 (Transverse × ℝ)

theorem slice_mem_unit_ball (z : Transverse) (t : ℝ) :
    toSpace (z,t) ∈ ball (0:Space) 1 ↔
      t ∈ Ioo (-1:ℝ) 1 ∧ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) := by
  have hn : ‖toSpace (z,t)‖^2 = ‖z‖^2 + t^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z‖^2 + ‖t‖^2 = ‖z‖^2 + t^2
    rw [Real.norm_eq_abs, sq_abs]
  simp only [mem_ball, dist_zero_right, mem_Ioo, Real.lt_sqrt (norm_nonneg z)]
  constructor
  · intro h
    have hs : ‖toSpace (z,t)‖^2 < 1 := by nlinarith [norm_nonneg (toSpace (z,t))]
    rw [hn] at hs
    have ht : t^2 < 1 := by nlinarith [sq_nonneg ‖z‖]
    have ht' : |t| < 1 := by nlinarith [abs_nonneg t, sq_abs t]
    exact ⟨abs_lt.mp ht', by linarith⟩
  · rintro ⟨_,hz⟩
    have hs : ‖toSpace (z,t)‖^2 < 1 := by rw [hn]; linarith
    nlinarith [norm_nonneg (toSpace (z,t))]

/-- Slicing the open Euclidean eight-ball at real height t produces the open
seven-ball of radius sqrt(1-t²). The formula includes the exact volume
preserving product normalization. -/
theorem volume_integral_unit_ball_slices (f : Space → ℝ) (hf : Continuous f) :
    (∫ p in ball (0:Space) 1, f p) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)) := by
  let g := toSpace
  let B := g ⁻¹' ball (0:Space) 1
  let K := closedBall (0:Transverse) 1 ×ˢ Icc (-1:ℝ) 1
  have hgp : MeasurePreserving g (volume : Measure (Transverse×ℝ)) (volume : Measure Space) :=
    WithLp.volume_preserving_toLp Transverse ℝ
  have hB : MeasurableSet B := hgp.measurable isOpen_ball.measurableSet
  have hF : Continuous (fun p : Transverse×ℝ => f (g p)) := hf.comp (WithLp.prod_continuous_toLp 2 Transverse ℝ)
  have hBK : B ⊆ K := by
    intro p hp
    obtain ⟨ht,hz⟩ := (slice_mem_unit_ball p.1 p.2).mp hp
    have hz' : ‖p.1‖^2 < 1-p.2^2 :=
      (Real.lt_sqrt (norm_nonneg _)).mp (by simpa only [mem_ball, dist_zero_right] using hz)
    have hz'' : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz'', ⟨ht.1.le,ht.2.le⟩⟩
  have hI : Integrable (B.indicator (fun p => f (g p))) (volume : Measure (Transverse×ℝ)) :=
    (integrable_indicator_iff hB).mpr
      ((hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set hBK)
  have hIP : Integrable (B.indicator (fun p => f (g p))) ((volume : Measure Transverse).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, ← hgp.map_eq,
    integral_map hgp.measurable.aemeasurable (hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)]
  have hEq : (∫ p : Transverse×ℝ, (ball (0:Space) 1).indicator f (g p)) =
      ∫ p : Transverse×ℝ, B.indicator (fun p => f (g p)) p := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun p => ?_)
    change (ball (0:Space) 1).indicator f (g p) = B.indicator (fun p => f (g p)) p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem (show g p ∈ ball (0:Space) 1 from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show g p ∉ ball (0:Space) 1 from hp)]
  rw [hEq, Measure.volume_eq_prod, integral_prod_symm _ hIP,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem ht, ← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    have hiff : (z,t) ∈ B ↔ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) :=
      (slice_mem_unit_ball z t).trans (by simp [ht])
    change B.indicator (fun p => f (g p)) (z,t) =
      (ball (0:Transverse) (Real.sqrt (1-t^2))).indicator (fun z => f (toSpace (z,t))) z
    by_cases hz : z ∈ ball (0:Transverse) (Real.sqrt (1-t^2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  · rw [indicator_of_notMem ht]
    have hZ (z : Transverse) : (z,t) ∉ B := fun hp => ht ((slice_mem_unit_ball z t).mp hp).1
    simp only [indicator_of_notMem (hZ _), integral_zero]

end VarianceDEight
#print axioms VarianceDEight.volume_integral_unit_ball_slices

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDEight

theorem finrank_transverse : Module.finrank ℝ Transverse = 7 := by simp [Transverse]

theorem finrank_space : Module.finrank ℝ Space = 8 := by
  rw [(WithLp.linearEquiv 2 ℝ (Transverse×ℝ)).finrank_eq, Module.finrank_prod,
    finrank_transverse, Module.finrank_self]

theorem volume_ball_seven (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Transverse) (ball 0 r) = ENNReal.ofReal (16*Real.pi^3/105*r^7) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 3) finrank_transverse,
    finrank_transverse, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  norm_num [Nat.doubleFactorial]
  ring

theorem volume_ball_eight_unit : (volume : Measure Space) (ball 0 1) =
    ENNReal.ofReal (Real.pi^4/24) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 4) finrank_space]
  norm_num [finrank_space]

noncomputable def normalizedBallEight : Measure Space :=
  (ENNReal.ofReal (Real.pi^4/24))⁻¹ • volume.restrict (ball (0:Space) 1)
theorem vertical_integral_normalized_ball_eight (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p : Space, f p.snd ∂normalizedBallEight) =
      (128/(35*Real.pi):ℝ) * (∫ t in (-1:ℝ)..1, ((1-t^2)^(7/2:ℝ))*f t) := by
  rw [normalizedBallEight, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices (fun p : Space => f p.snd) (hf.comp (WithLp.continuous_snd 2 Transverse ℝ))]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)).snd) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, (16*Real.pi^3/105)*(((1-t^2)^(7/2:ℝ))*f t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hb : 0 ≤ 1-t^2 := by
      have ht' : |t| < 1 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    change (∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f t) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_seven _ (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 16*Real.pi^3/105*(Real.sqrt (1-t^2))^7),
      show (Real.sqrt (1-t^2))^7 = (1-t^2)^(7/2:ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hb]; congr 1; norm_num]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^4/24 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring


end VarianceDEight

open MeasureTheory Set Metric Filter intervalIntegral
open scoped ENNReal Interval
namespace VarianceDEight
open DistanceVariancePolar VarianceDGeFive

theorem normalizedBallEight_eq_volumeShell :
    normalizedBallEight=volumeShellMeasure Space 0 1 := by
  rw [volumeShellMeasure_zero_one]
  unfold normalizedBallEight unitBallLaw unitCap
  rw [volume_ball_eight_unit]

theorem sphere_height_ball_moment (k : ℕ) :
    (∫ x : Space, x.snd^k ∂sphereAmbientLaw Space) =
      ((k:ℝ)+8)/8 * (∫ x : Space, x.snd^k ∂normalizedBallEight) := by
  let M := ∫ x : Space, x.snd^k ∂sphereAmbientLaw Space
  have hM :
      M=∫ ω : sphere (0:Space) 1, ω.1.snd^k ∂sphereLaw Space := by
    unfold M sphereAmbientLaw
    exact integral_map measurable_subtype_coe.aemeasurable
      ((by fun_prop : Continuous (fun x : Space => x.snd^k)).aestronglyMeasurable)
  have hball : (∫ x : Space, x.snd^k ∂normalizedBallEight) =
      (∫ s : ℝ in (0:ℝ)..1, s^((k:ℝ)/8)) * M := by
    rw [normalizedBallEight_eq_volumeShell,
      integral_shell_volumeCoordinate_continuous Space (show (0:ℝ)≤0 by exact le_rfl)
      (show (0:ℝ)≤1 by norm_num) _ (by fun_prop),finrank_space,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs₀ : 0 ≤ s := by rw [uIcc_of_le zero_le_one] at hs; exact hs.1
    rw [hM]
    change (∫ ω : sphere (0:Space) 1, (((s^((8:ℝ)⁻¹)) • ω.1).snd)^k ∂sphereLaw Space) =
      s^((k:ℝ)/8)*(∫ ω : sphere (0:Space) 1, ω.1.snd^k ∂sphereLaw Space)
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with ω
    change ((s^((8:ℝ)⁻¹))*ω.1.snd)^k=s^((k:ℝ)/8)*ω.1.snd^k
    rw [mul_pow,← Real.rpow_mul_natCast hs₀]
    congr 2
    ring
  rw [hball,integral_rpow (Or.inl (show (-1:ℝ)<(k:ℝ)/8 by linarith [show (0:ℝ) ≤ (k:ℝ)/8 by positivity])),
    Real.one_rpow,Real.zero_rpow (by positivity : (k:ℝ)/8+1≠0),sub_zero]
  change M=((k:ℝ)+8)/8*(1/((k:ℝ)/8+1)*M)
  have hk : ((k:ℝ)/8+1) ≠ 0 := by positivity
  field_simp [hk]

theorem sphere_height_monomial (k : ℕ) :
    (∫ x : Space, x.snd^k ∂(sphereAmbientLaw Space)) =
      (16/(5*Real.pi):ℝ) * ∫ t in (-1:ℝ)..1, (1-t^2)^(5/2:ℝ)*t^k := by
  have hm : (∫ x : Space, x.snd^k ∂(sphereAmbientLaw Space)) =
      ((k:ℝ)+8)/8 * ((128/(35*Real.pi):ℝ)*∫ t in (-1:ℝ)..1, (1-t^2)^(7/2:ℝ)*t^k) := by
    rw [sphere_height_ball_moment k,vertical_integral_normalized_ball_eight (fun t => t^k) (by fun_prop)]
  let F (t : ℝ) := t^(k+1)*(1-t^2)^(7/2:ℝ)
  have hD (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) 1) : HasDerivAt F
      (((k:ℝ)+8)*((1-t^2)^(7/2:ℝ)*t^k)-7*((1-t^2)^(5/2:ℝ)*t^k)) t := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have ht' := abs_le.mpr ht
    have hb : 0 ≤ 1-t^2 := by nlinarith [abs_nonneg t, sq_abs t]
    have hQ : HasDerivAt (fun z : ℝ => 1-z^2) (-2*t) t := by
      convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2) using 1 <;> first | rfl | norm_num
    have h := ((hasDerivAt_id t).pow (k+1)).mul
      ((Real.hasDerivAt_rpow_const (x:=1-t^2) (p:=7/2) (Or.inr (by norm_num))).comp t hQ)
    convert h using 1 <;> try rfl
    simp only [Pi.pow_apply,Function.comp_apply,id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [show (7/2:ℝ)-1=5/2 by norm_num,show (7/2:ℝ)=5/2+1 by norm_num,
      Real.rpow_add_of_nonneg hb (by norm_num) (by norm_num),Real.rpow_one,pow_succ]
    ring
  have hcon₁ : Continuous (fun t : ℝ => (1-t^2)^(7/2:ℝ)*t^k) := by fun_prop (disch := positivity)
  have hcon₂ : Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ)*t^k) := by fun_prop (disch := positivity)
  have hm' := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    (((hcon₁.const_mul ((k:ℝ)+8)).sub (hcon₂.const_mul 7)).intervalIntegrable (-1) 1)
  rw [intervalIntegral.integral_sub ((hcon₁.const_mul ((k:ℝ)+8)).intervalIntegrable (-1) 1)
    ((hcon₂.const_mul 7).intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm'
  norm_num [F, Real.zero_rpow (by norm_num : (7/2:ℝ) ≠ 0)] at hm'
  rw [hm]
  field_simp [Real.pi_ne_zero]
  linarith

theorem normalized_sphere_eight_continuous_integrable {f : Space → ℝ} (hf : Continuous f) :
    Integrable f (sphereAmbientLaw Space) := by
  let _ : IsProbabilityMeasure (sphereAmbientLaw Space) := sphereAmbientLaw_probability Space
  have hs : ∀ᵐ x ∂(sphereAmbientLaw Space), x ∈ sphere (0:Space) 1 :=
    (sphereAmbientLaw_ae_unit Space).mono (fun _ h => mem_sphere_zero_iff_norm.mpr h)
  rw [← Measure.restrict_eq_self_of_ae_mem hs, ← IntegrableOn]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)

theorem sphere_height_polynomial (p : Polynomial ℝ) :
    (∫ x : Space, p.eval x.snd ∂(sphereAmbientLaw Space)) =
      (16/(5*Real.pi):ℝ) * ∫ t in (-1:ℝ)..1, ((1-t^2)^(5/2:ℝ))*p.eval t := by
  refine p.induction_on' ?_ ?_
  · intro p q hp hq
    have hiP := normalized_sphere_eight_continuous_integrable (f:=fun x : Space => p.eval x.snd)
      (p.continuous.comp (by fun_prop))
    have hiQ := normalized_sphere_eight_continuous_integrable (f:=fun x : Space => q.eval x.snd)
      (q.continuous.comp (by fun_prop))
    have hP : Continuous (fun t : ℝ => ((1-t^2)^(5/2:ℝ))*p.eval t) :=
      (by fun_prop (disch := positivity) : Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ))).mul p.continuous
    have hQ : Continuous (fun t : ℝ => ((1-t^2)^(5/2:ℝ))*q.eval t) :=
      (by fun_prop (disch := positivity) : Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ))).mul q.continuous
    simp_rw [Polynomial.eval_add,mul_add]
    rw [MeasureTheory.integral_add hiP hiQ,
      intervalIntegral.integral_add (hP.intervalIntegrable (-1) 1) (hQ.intervalIntegrable (-1) 1),
      hp,hq]
    ring
  · intro k a
    simp_rw [Polynomial.eval_monomial, show ∀ x : ℝ, ((1-x^2)^(5/2:ℝ))*(a*x^k) = a*(((1-x^2)^(5/2:ℝ))*x^k) by intro; ring]
    rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul, sphere_height_monomial]
    ring

theorem sphere_eight_height_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : Space, f x.snd ∂(sphereAmbientLaw Space)) =
      (16/(5*Real.pi):ℝ) * ∫ t in (-1:ℝ)..1, ((1-t^2)^(5/2:ℝ))*f t := by
  let σ := (sphereAmbientLaw Space)
  let _ : IsProbabilityMeasure σ := sphereAmbientLaw_probability Space
  let lhs := ∫ x : Space, f x.snd ∂σ
  let rhs := (16/(5*Real.pi):ℝ) * ∫ t in (-1:ℝ)..1, ((1-t^2)^(5/2:ℝ))*f t
  change lhs = rhs
  by_contra hne
  let ε := |lhs-rhs|/3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hε
  have hsp : ∀ᵐ x ∂σ, x.snd ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [sphereAmbientLaw_ae_unit Space] with x hx
    apply abs_le.mp
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx,Real.norm_eq_abs] at h
    nlinarith [sq_nonneg ‖x.fst‖,abs_nonneg x.snd]
  have hiF := normalized_sphere_eight_continuous_integrable (f:=fun x : Space => f x.snd)
    (hf.comp (by fun_prop))
  have hiP := normalized_sphere_eight_continuous_integrable (f:=fun x : Space => p.eval x.snd)
    (p.continuous.comp (by fun_prop))
  have hleft : |(∫ x : Space, p.eval x.snd ∂σ)-lhs| ≤ ε := by
    unfold lhs
    rw [← MeasureTheory.integral_sub hiP hiF, ← Real.norm_eq_abs]
    have hbnd : ∀ᵐ x ∂σ, ‖p.eval x.snd-f x.snd‖ ≤ ε :=
      hsp.mono (fun x hx => by rw [Real.norm_eq_abs]; exact (hp _ hx).le)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hbnd
  let g (t : ℝ) := ((1-t^2)^(5/2:ℝ))*(p.eval t-f t)
  have hg : Continuous g := (by fun_prop (disch := positivity) : Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ))).mul (p.continuous.sub hf)
  have hI := (intervalIntegral.norm_integral_le_integral_norm (f:=g) (μ:=volume) (by norm_num : (-1:ℝ) ≤ 1))
  have hcpos : 0 < (16/(5*Real.pi):ℝ) := by positivity
  have hW : (∫ t in (-1:ℝ)..1, (1-t^2)^(5/2:ℝ)) = (16/(5*Real.pi):ℝ)⁻¹ := by
    have hm := sphere_height_monomial 0
    simp only [pow_zero,mul_one,MeasureTheory.integral_const,Measure.real,measure_univ,
      ENNReal.toReal_one,one_smul] at hm
    rw [← one_div]
    apply (eq_div_iff hcpos.ne').mpr
    linarith only [hm]
  have hi := intervalIntegral.integral_mono_on (a:=(-1:ℝ)) (b:=1) (μ:=volume)
    (by norm_num) (hg.norm.intervalIntegrable (-1) 1)
    (((show Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ)) by fun_prop (disch := positivity)).const_mul ε).intervalIntegrable (-1) 1)
    (fun t ht => by
      have ht' : |t| ≤ 1 := abs_le.mpr ht
      have hw : 0 ≤ (1-t^2)^(5/2:ℝ) := Real.rpow_nonneg (by nlinarith [abs_nonneg t, sq_abs t]) _
      change ‖((1-t^2)^(5/2:ℝ))*(p.eval t-f t)‖ ≤ ε*((1-t^2)^(5/2:ℝ))
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hp _ ht).le hw)
  rw [intervalIntegral.integral_const_mul,hW] at hi
  have hright : |(16/(5*Real.pi):ℝ)*(∫ t in (-1:ℝ)..1, ((1-t^2)^(5/2:ℝ))*p.eval t)-rhs| ≤ ε := by
    have hk : (∫ t in (-1:ℝ)..1, g t) =
        (∫ t in (-1:ℝ)..1, ((1-t^2)^(5/2:ℝ))*p.eval t) - ∫ t in (-1:ℝ)..1, ((1-t^2)^(5/2:ℝ))*f t := by
      unfold g
      simp_rw [mul_sub]
      apply intervalIntegral.integral_sub
      · exact ((by fun_prop (disch := positivity) : Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ))).mul p.continuous).intervalIntegrable _ _
      · exact ((by fun_prop (disch := positivity) : Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ))).mul hf).intervalIntegrable _ _
    unfold rhs
    rw [← mul_sub,← hk,abs_mul, abs_of_nonneg hcpos.le,← Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left (hI.trans hi) hcpos.le
    have hc : (16/(5*Real.pi):ℝ)*(ε*(16/(5*Real.pi):ℝ)⁻¹)=ε := by
      calc
        _ = (16/(5*Real.pi):ℝ)*(16/(5*Real.pi):ℝ)⁻¹*ε := by ring
        _ = ε := by rw [mul_inv_cancel₀ hcpos.ne',one_mul]
    rwa [hc] at h
  have hpoly := sphere_height_polynomial p
  change (∫ x : Space, p.eval x.snd ∂σ) = _ at hpoly
  rw [← hpoly] at hright
  have hb := abs_sub_le lhs (∫ x : Space, p.eval x.snd ∂σ) rhs
  rw [abs_sub_comm lhs (∫ x : Space, p.eval x.snd ∂σ)] at hb
  dsimp [ε] at hleft hright
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]


end VarianceDEight

#print axioms VarianceDEight.sphere_eight_height_integral

