import UniqueVerifiedCoupledGamma
import UniqueSphereIsotropy

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceSphereHeight

abbrev Transverse (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Space (n : ℕ) := WithLp 2 (Transverse n × ℝ)
abbrev toSpace (n : ℕ) := @WithLp.toLp 2 (Transverse n × ℝ)
variable {n : ℕ}

theorem slice_mem_unit_ball (z : Transverse n) (t : ℝ) :
    toSpace n (z,t) ∈ ball (0:Space n) 1 ↔
      t ∈ Ioo (-1:ℝ) 1 ∧ z ∈ ball (0:Transverse n) (Real.sqrt (1-t^2)) := by
  have hn : ‖toSpace n (z,t)‖^2 = ‖z‖^2 + t^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z‖^2 + ‖t‖^2 = ‖z‖^2 + t^2
    rw [Real.norm_eq_abs, sq_abs]
  simp only [mem_ball, dist_zero_right, mem_Ioo, Real.lt_sqrt (norm_nonneg z)]
  constructor
  · intro h
    have hs : ‖toSpace n (z,t)‖^2 < 1 := by nlinarith [norm_nonneg (toSpace n (z,t))]
    rw [hn] at hs
    have ht : t^2 < 1 := by nlinarith [sq_nonneg ‖z‖]
    have ht' : |t| < 1 := by nlinarith [abs_nonneg t, sq_abs t]
    exact ⟨abs_lt.mp ht', by linarith⟩
  · rintro ⟨_,hz⟩
    have hs : ‖toSpace n (z,t)‖^2 < 1 := by rw [hn]; linarith
    nlinarith [norm_nonneg (toSpace n (z,t))]

/-- Slicing the open Euclidean ball at real height t produces the open
transverse ball of radius sqrt(1-t²). The formula includes the exact volume
preserving product normalization. -/
theorem volume_integral_unit_ball_slices (f : Space n → ℝ) (hf : Continuous f) :
    (∫ p in ball (0:Space n) 1, f p) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse n in ball (0:Transverse n) (Real.sqrt (1-t^2)), f (toSpace n (z,t)) := by
  let g := toSpace n
  let B := g ⁻¹' ball (0:Space n) 1
  let K := closedBall (0:Transverse n) 1 ×ˢ Icc (-1:ℝ) 1
  have hgp : MeasurePreserving g (volume : Measure (Transverse n×ℝ)) (volume : Measure (Space n)) :=
    WithLp.volume_preserving_toLp (Transverse n) ℝ
  have hB : MeasurableSet B := hgp.measurable isOpen_ball.measurableSet
  have hF : Continuous (fun p : Transverse n×ℝ => f (g p)) := hf.comp (WithLp.prod_continuous_toLp 2 (Transverse n) ℝ)
  have hBK : B ⊆ K := by
    intro p hp
    obtain ⟨ht,hz⟩ := (slice_mem_unit_ball p.1 p.2).mp hp
    have hz' : ‖p.1‖^2 < 1-p.2^2 :=
      (Real.lt_sqrt (norm_nonneg _)).mp (by simpa only [mem_ball, dist_zero_right] using hz)
    have hz'' : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz'', ⟨ht.1.le,ht.2.le⟩⟩
  have hI : Integrable (B.indicator (fun p => f (g p))) (volume : Measure (Transverse n×ℝ)) :=
    (integrable_indicator_iff hB).mpr
      ((hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set hBK)
  have hIP : Integrable (B.indicator (fun p => f (g p))) ((volume : Measure (Transverse n)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, ← hgp.map_eq,
    integral_map hgp.measurable.aemeasurable (hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)]
  have hEq : (∫ p : Transverse n×ℝ, (ball (0:Space n) 1).indicator f (g p)) =
      ∫ p : Transverse n×ℝ, B.indicator (fun p => f (g p)) p := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun p => ?_)
    change (ball (0:Space n) 1).indicator f (g p) = B.indicator (fun p => f (g p)) p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem (show g p ∈ ball (0:Space n) 1 from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show g p ∉ ball (0:Space n) 1 from hp)]
  rw [hEq, Measure.volume_eq_prod, integral_prod_symm _ hIP,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem ht, ← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    have hiff : (z,t) ∈ B ↔ z ∈ ball (0:Transverse n) (Real.sqrt (1-t^2)) :=
      (slice_mem_unit_ball z t).trans (by simp [ht])
    change B.indicator (fun p => f (g p)) (z,t) =
      (ball (0:Transverse n) (Real.sqrt (1-t^2))).indicator (fun z => f (toSpace n (z,t))) z
    by_cases hz : z ∈ ball (0:Transverse n) (Real.sqrt (1-t^2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  · rw [indicator_of_notMem ht]
    have hZ (z : Transverse n) : (z,t) ∉ B := fun hp => ht ((slice_mem_unit_ball z t).mp hp).1
    simp only [indicator_of_notMem (hZ _), integral_zero]


open VarianceDGeFive DistanceVariancePolar intervalIntegral
open scoped Interval

theorem finrank_transverse (n : ℕ) : Module.finrank ℝ (Transverse n) = n := by
  simp [Transverse]

theorem finrank_space (n : ℕ) : Module.finrank ℝ (Space n) = n+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (Transverse n×ℝ)).finrank_eq, Module.finrank_prod,
    finrank_transverse, Module.finrank_self]

def heightConstant (n : ℕ) : ℝ :=
  ((volume : Measure (Space n)) (ball 0 1)).toReal⁻¹ *
    ((volume : Measure (Transverse n)) (ball 0 1)).toReal

theorem vertical_integral_unitBallLaw (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p : Space n, f p.snd ∂unitBallLaw (Space n)) =
      heightConstant n * (∫ t in (-1:ℝ)..1, (1-t^2)^((n:ℝ)/2)*f t) := by
  rw [unitBallLaw, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices (fun p : Space n => f p.snd)
      (hf.comp (WithLp.continuous_snd 2 (Transverse n) ℝ))]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1,
        ∫ z : Transverse n in ball (0:Transverse n) (Real.sqrt (1-t^2)), f (toSpace n (z,t)).snd) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ((volume : Measure (Transverse n)) (ball 0 1)).toReal *
        ((1-t^2)^((n:ℝ)/2)*f t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hb : 0 < 1-t^2 := by
      have ht' : |t| < 1 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    change (∫ z : Transverse n in ball (0:Transverse n) (Real.sqrt (1-t^2)), f t) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_scale (Real.sqrt_pos.2 hb),
      finrank_transverse, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have he : (Real.sqrt (1-t^2))^n = (1-t^2)^((n:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      congr 1
      ring
    rw [he]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]
  simp only [heightConstant, unitCap, ENNReal.toReal_inv, smul_eq_mul]
  ring

theorem sphere_height_ball_moment (k : ℕ) :
    (∫ x : Space n, x.snd^k ∂sphereAmbientLaw (Space n)) =
      ((k:ℝ)+(n+1:ℕ))/(n+1:ℕ) * (∫ x : Space n, x.snd^k ∂unitBallLaw (Space n)) := by
  let d : ℝ := (n+1:ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  let M := ∫ x : Space n, x.snd^k ∂sphereAmbientLaw (Space n)
  have hM :
      M=∫ ω : sphere (0:Space n) 1, ω.1.snd^k ∂sphereLaw (Space n) := by
    unfold M sphereAmbientLaw
    exact integral_map measurable_subtype_coe.aemeasurable
      ((by fun_prop : Continuous (fun x : Space n => x.snd^k)).aestronglyMeasurable)
  have hball : (∫ x : Space n, x.snd^k ∂unitBallLaw (Space n)) =
      (∫ s : ℝ in (0:ℝ)..1, s^((k:ℝ)/d)) * M := by
    rw [← volumeShellMeasure_zero_one (Space n),
      integral_shell_volumeCoordinate_continuous (Space n) (show (0:ℝ)≤0 by exact le_rfl)
      (show (0:ℝ)≤1 by norm_num) _ (by fun_prop),finrank_space,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs₀ : 0 ≤ s := by rw [uIcc_of_le zero_le_one] at hs; exact hs.1
    rw [hM]
    change (∫ ω : sphere (0:Space n) 1, (((s^(d⁻¹)) • ω.1).snd)^k ∂sphereLaw (Space n)) =
      s^((k:ℝ)/d)*(∫ ω : sphere (0:Space n) 1, ω.1.snd^k ∂sphereLaw (Space n))
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with ω
    change ((s^(d⁻¹))*ω.1.snd)^k=s^((k:ℝ)/d)*ω.1.snd^k
    rw [mul_pow,← Real.rpow_mul_natCast hs₀]
    congr 2
    ring
  rw [hball,integral_rpow (Or.inl (show (-1:ℝ)<(k:ℝ)/d by linarith [show (0:ℝ) ≤ (k:ℝ)/d by positivity])),
    Real.one_rpow,Real.zero_rpow (by positivity : (k:ℝ)/d+1≠0),sub_zero]
  change M=((k:ℝ)+d)/d*(1/((k:ℝ)/d+1)*M)
  have hk : ((k:ℝ)/d+1) ≠ 0 := by positivity
  field_simp [hk,hd.ne']


def sphereWeight (n : ℕ) (t : ℝ) : ℝ := (1-t^2)^((n:ℝ)/2-1)

def sphereHeightConstant (n : ℕ) : ℝ := heightConstant n * (n:ℝ)/(n+1:ℕ)

theorem sphereWeight_continuous (hn : 2 ≤ n) : Continuous (sphereWeight n) := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.continuous_rpow_const (show 0 ≤ (n:ℝ)/2-1 by linarith)).comp (by fun_prop)

theorem height_moment_ibp (hn : 2 ≤ n) (k : ℕ) :
    ((k:ℝ)+(n+1:ℕ)) * (∫ t in (-1:ℝ)..1, (1-t^2)^((n:ℝ)/2)*t^k) =
      (n:ℝ) * ∫ t in (-1:ℝ)..1, sphereWeight n t*t^k := by
  let B := fun t : ℝ => (1-t^2)^((n:ℝ)/2)*t^k
  let S := fun t : ℝ => sphereWeight n t*t^k
  let F := fun t : ℝ => t^(k+1)*(1-t^2)^((n:ℝ)/2)
  have hB : Continuous B :=
    ((Real.continuous_rpow_const (show 0 ≤ (n:ℝ)/2 by positivity)).comp
      (by fun_prop : Continuous (fun t : ℝ => 1-t^2))).mul (by fun_prop)
  have hS : Continuous S := (sphereWeight_continuous hn).mul (by fun_prop)
  have hF : Continuous F :=
    (by fun_prop : Continuous (fun t : ℝ => t^(k+1))).mul
      ((Real.continuous_rpow_const (show 0 ≤ (n:ℝ)/2 by positivity)).comp (by fun_prop))
  have hD (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt F (((k:ℝ)+(n+1:ℕ))*B t - (n:ℝ)*S t) t := by
    have hm : 0 < 1-t := by linarith [ht.2]
    have hp : 0 < 1+t := by linarith [ht.1]
    have hw : 0 < 1-t^2 := by nlinarith [mul_pos hm hp]
    have dw : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      apply ((hasDerivAt_const t (1 : ℝ)).sub h2).congr_deriv
      ring
    have hh := ((hasDerivAt_id t).pow (k+1)).mul (dw.rpow_const
      (p := (n:ℝ)/2) (Or.inl hw.ne'))
    apply hh.congr_deriv
    simp only [B,S,sphereWeight,Pi.pow_apply,id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]
    have hs : (1-t^2)^((n:ℝ)/2) = (1-t^2)^((n:ℝ)/2-1)*(1-t^2) := by
      calc
        _ = (1-t^2)^((n:ℝ)/2-1+1) := by
          congr 1
          ring
        _ = _ := by rw [Real.rpow_add hw, Real.rpow_one]
    rw [pow_succ t k, hs]
    ring
  have hI₁ := (hB.const_mul ((k:ℝ)+(n+1:ℕ))).intervalIntegrable (μ := volume) (-1) 1
  have hI₂ := (hS.const_mul (n:ℝ)).intervalIntegrable (μ := volume) (-1) 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
    hF.continuousOn (fun t ht => hD t ht) (hI₁.sub hI₂)
  rw [intervalIntegral.integral_sub hI₁ hI₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hz : (n:ℝ)/2 ≠ 0 := by positivity
  norm_num [F,Real.zero_rpow hz] at h
  simpa only [B, S, Nat.cast_add, Nat.cast_one] using sub_eq_zero.mp h

theorem sphere_height_monomial (hn : 2 ≤ n) (k : ℕ) :
    (∫ x : Space n, x.snd^k ∂sphereAmbientLaw (Space n)) =
      sphereHeightConstant n * ∫ t in (-1:ℝ)..1, sphereWeight n t*t^k := by
  rw [sphere_height_ball_moment k, vertical_integral_unitBallLaw (fun t => t^k) (by fun_prop)]
  unfold sphereHeightConstant
  have hI := height_moment_ibp hn k
  calc
    _ = heightConstant n / (n+1:ℕ) *
        (((k:ℝ)+(n+1:ℕ)) * ∫ t in (-1:ℝ)..1, (1-t^2)^((n:ℝ)/2)*t^k) := by ring
    _ = _ := by rw [hI]; ring

theorem sphere_continuous_integrable {f : Space n → ℝ} (hf : Continuous f) :
    Integrable f (sphereAmbientLaw (Space n)) := by
  let _ : IsProbabilityMeasure (sphereAmbientLaw (Space n)) := sphereAmbientLaw_probability (Space n)
  have hs : ∀ᵐ x ∂(sphereAmbientLaw (Space n)), x ∈ sphere (0:Space n) 1 :=
    (sphereAmbientLaw_ae_unit (Space n)).mono (fun _ h => mem_sphere_zero_iff_norm.mpr h)
  rw [← Measure.restrict_eq_self_of_ae_mem hs, ← IntegrableOn]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)

theorem sphere_height_polynomial (hn : 2 ≤ n) (p : Polynomial ℝ) :
    (∫ x : Space n, p.eval x.snd ∂(sphereAmbientLaw (Space n))) =
      sphereHeightConstant n * ∫ t in (-1:ℝ)..1, sphereWeight n t*p.eval t := by
  refine p.induction_on' ?_ ?_
  · intro p q hp hq
    have hiP := sphere_continuous_integrable (f:=fun x : Space n => p.eval x.snd)
      (p.continuous.comp (by fun_prop))
    have hiQ := sphere_continuous_integrable (f:=fun x : Space n => q.eval x.snd)
      (q.continuous.comp (by fun_prop))
    have hP : Continuous (fun t : ℝ => sphereWeight n t*p.eval t) :=
      (sphereWeight_continuous hn).mul p.continuous
    have hQ : Continuous (fun t : ℝ => sphereWeight n t*q.eval t) :=
      (sphereWeight_continuous hn).mul q.continuous
    simp_rw [Polynomial.eval_add,mul_add]
    rw [MeasureTheory.integral_add hiP hiQ,
      intervalIntegral.integral_add (hP.intervalIntegrable (-1) 1) (hQ.intervalIntegrable (-1) 1),
      hp,hq]
    ring
  · intro k a
    simp_rw [Polynomial.eval_monomial, show ∀ x : ℝ, sphereWeight n x*(a*x^k) = a*(sphereWeight n x*x^k) by intro; ring]
    rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul, sphere_height_monomial hn]
    ring

theorem sphere_height_integral (hn : 2 ≤ n) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : Space n, f x.snd ∂(sphereAmbientLaw (Space n))) =
      sphereHeightConstant n * ∫ t in (-1:ℝ)..1, sphereWeight n t*f t := by
  let σ := (sphereAmbientLaw (Space n))
  let _ : IsProbabilityMeasure σ := sphereAmbientLaw_probability (Space n)
  let lhs := ∫ x : Space n, f x.snd ∂σ
  let rhs := sphereHeightConstant n * ∫ t in (-1:ℝ)..1, sphereWeight n t*f t
  change lhs = rhs
  by_contra hne
  let ε := |lhs-rhs|/3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hε
  have hsp : ∀ᵐ x ∂σ, x.snd ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [sphereAmbientLaw_ae_unit (Space n)] with x hx
    apply abs_le.mp
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx,Real.norm_eq_abs] at h
    nlinarith [sq_nonneg ‖x.fst‖,abs_nonneg x.snd]
  have hiF := sphere_continuous_integrable (f:=fun x : Space n => f x.snd)
    (hf.comp (by fun_prop))
  have hiP := sphere_continuous_integrable (f:=fun x : Space n => p.eval x.snd)
    (p.continuous.comp (by fun_prop))
  have hleft : |(∫ x : Space n, p.eval x.snd ∂σ)-lhs| ≤ ε := by
    unfold lhs
    rw [← MeasureTheory.integral_sub hiP hiF, ← Real.norm_eq_abs]
    have hbnd : ∀ᵐ x ∂σ, ‖p.eval x.snd-f x.snd‖ ≤ ε :=
      hsp.mono (fun x hx => by rw [Real.norm_eq_abs]; exact (hp _ hx).le)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hbnd
  let g (t : ℝ) := sphereWeight n t*(p.eval t-f t)
  have hg : Continuous g := (sphereWeight_continuous hn).mul (p.continuous.sub hf)
  have hI := (intervalIntegral.norm_integral_le_integral_norm (f:=g) (μ:=volume) (by norm_num : (-1:ℝ) ≤ 1))

  have hc : 0 ≤ sphereHeightConstant n := by
    unfold sphereHeightConstant heightConstant
    positivity
  have hW : sphereHeightConstant n * (∫ t in (-1:ℝ)..1, sphereWeight n t) = 1 := by
    simpa only [pow_zero,mul_one,MeasureTheory.integral_const,smul_eq_mul,probReal_univ,one_mul]
      using (sphere_height_monomial hn 0).symm
  have hi := intervalIntegral.integral_mono_on (a:=(-1:ℝ)) (b:=1) (μ:=volume)
    (by norm_num) (hg.norm.intervalIntegrable (-1) 1)
    (((sphereWeight_continuous hn).const_mul ε).intervalIntegrable (-1) 1)
    (fun t ht => by
      have ht' : |t| ≤ 1 := abs_le.mpr ht
      have hw : 0 ≤ sphereWeight n t := by
        unfold sphereWeight
        apply Real.rpow_nonneg
        nlinarith [sq_abs t, abs_nonneg t]
      change ‖sphereWeight n t*(p.eval t-f t)‖ ≤ ε*sphereWeight n t
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hp _ ht).le hw)
  rw [intervalIntegral.integral_const_mul] at hi
  have hright : |sphereHeightConstant n*(∫ t in (-1:ℝ)..1, sphereWeight n t*p.eval t)-rhs| ≤ ε := by
    have hk : (∫ t in (-1:ℝ)..1, g t) =
        (∫ t in (-1:ℝ)..1, sphereWeight n t*p.eval t) - ∫ t in (-1:ℝ)..1, sphereWeight n t*f t := by
      unfold g
      simp_rw [mul_sub]
      apply intervalIntegral.integral_sub
      · exact ((sphereWeight_continuous hn).mul p.continuous).intervalIntegrable _ _
      · exact ((sphereWeight_continuous hn).mul hf).intervalIntegrable _ _
    unfold rhs
    rw [← mul_sub,← hk,abs_mul, abs_of_nonneg hc,← Real.norm_eq_abs]
    have hb := mul_le_mul_of_nonneg_left (hI.trans hi) hc
    rw [mul_left_comm, hW, mul_one] at hb
    exact hb
  have hpoly := sphere_height_polynomial hn p
  change (∫ x : Space n, p.eval x.snd ∂σ) = _ at hpoly
  rw [← hpoly] at hright
  have hb := abs_sub_le lhs (∫ x : Space n, p.eval x.snd ∂σ) rhs
  rw [abs_sub_comm lhs (∫ x : Space n, p.eval x.snd ∂σ)] at hb
  dsimp [ε] at hleft hright
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]


open scoped InnerProductSpace RealInnerProductSpace

def axis (n : ℕ) (r : ℝ) : Space n := toSpace n (0,r)

theorem norm_axis (r : ℝ) : ‖axis n r‖=|r| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:Transverse n)‖^2+‖r‖^2=|r|^2
  simp [Real.norm_eq_abs]

theorem axis_inner (r : ℝ) (y : Space n) : ⟪axis n r,y⟫_ℝ = r*y.snd := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:Transverse n),y.fst⟫_ℝ + ⟪r,y.snd⟫_ℝ = _
  simp [mul_comm]

def chordSq (r s z : ℝ) := r^2+s^2-2*r*s*z

theorem sphere_average_chord (hn : 2 ≤ n) (x : Space n) {s : ℝ} (hs : 0 ≤ s) :
    (∫ y : Space n, ‖x-s • y‖ ∂(sphereAmbientLaw (Space n))) =
      sphereHeightConstant n * ∫ z in (-1:ℝ)..1, sphereWeight n z * Real.sqrt (chordSq ‖x‖ s z) := by
  let r := ‖x‖
  let σ := (sphereAmbientLaw (Space n))
  let e := axis n r
  have he : ‖x‖ = ‖e‖ := by rw [show e=axis n r from rfl,norm_axis,abs_of_nonneg (norm_nonneg x)]
  let L : Space n ≃ₗᵢ[ℝ] Space n := (Submodule.span ℝ ({x-e} : Set (Space n))).orthogonal.reflection
  have hL : L x = e := Submodule.reflection_sub he
  have hEq : (∫ y : Space n, ‖x-s • y‖ ∂σ) = ∫ y : Space n, ‖e-s • y‖ ∂σ := by
    have h (y : Space n) : ‖x-s • y‖ = ‖e-s • L y‖ := by
      rw [← hL, ← L.map_smul, ← L.map_sub, L.norm_map]
    simp_rw [h]
    have hc : Continuous (fun y : Space n => ‖e-s • y‖) := by fun_prop
    rw [← integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable,
      show σ.map L = σ from sphereAmbientLaw_rotation (Space n) L]
  have hRep : (∫ y : Space n, ‖e-s • y‖ ∂σ) =
      ∫ y : Space n, Real.sqrt (chordSq r s y.snd) ∂σ := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [sphereAmbientLaw_ae_unit (Space n)] with y hy
    have hsQ : ‖e-s • y‖^2 = chordSq r s y.snd := by
      rw [norm_sub_sq_real, norm_smul, hy, Real.norm_eq_abs, abs_of_nonneg hs,
        real_inner_smul_right]
      change ‖axis n r‖^2 - 2*(s*⟪axis n r,y⟫_ℝ) + (s*1)^2 = _
      rw [norm_axis, abs_of_nonneg (norm_nonneg x),axis_inner]
      unfold chordSq
      ring
    rw [← hsQ,Real.sqrt_sq (norm_nonneg _)]
  rw [show (sphereAmbientLaw (Space n))=σ from rfl, hEq,hRep]
  exact sphere_height_integral hn (fun t => Real.sqrt (chordSq r s t)) (by unfold chordSq; fun_prop)


def heightDensityMeasure (n : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioc (-1:ℝ) 1)).withDensity
    (fun t => ENNReal.ofReal (sphereHeightConstant n * sphereWeight n t))

theorem sphere_height_map (hn : 2 ≤ n) :
    (sphereAmbientLaw (Space n)).map (fun x : Space n => x.snd) = heightDensityMeasure n := by
  let σ := sphereAmbientLaw (Space n)
  let ν := heightDensityMeasure n
  change σ.map (fun x : Space n => x.snd) = ν
  let _ : IsProbabilityMeasure σ := sphereAmbientLaw_probability (Space n)
  let _ : IsFiniteMeasure (σ.map (fun x : Space n => x.snd)) :=
    σ.isFiniteMeasure_map _
  have hc : 0 ≤ sphereHeightConstant n := by unfold sphereHeightConstant heightConstant; positivity
  have hw := sphereWeight_continuous hn
  have hd : Measurable (fun t => ENNReal.ofReal (sphereHeightConstant n * sphereWeight n t)) :=
    ((hw.const_mul _).measurable).ennreal_ofReal
  have hI (f : ℝ → ℝ) : (∫ t, f t ∂ν) =
      sphereHeightConstant n * ∫ t in (-1:ℝ)..1, sphereWeight n t*f t := by
    unfold ν heightDensityMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,
      intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (-1:ℝ) 1))] with t ht
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le,ht.2⟩
    have hW : 0 ≤ sphereWeight n t := by
      unfold sphereWeight
      apply Real.rpow_nonneg
      nlinarith [sq_abs t, abs_nonneg t]
    rw [ENNReal.toReal_ofReal (mul_nonneg hc hW), smul_eq_mul]
    ring
  have hμ : ν.real univ = 1 := by
    have h := (hI (fun _ => 1)).trans (sphere_height_integral hn (fun _ => 1) continuous_const).symm
    change (∫ _ : ℝ, (1:ℝ) ∂ν) = ∫ _ : Space n, (1:ℝ) ∂σ at h
    simpa only [MeasureTheory.integral_const, smul_eq_mul, mul_one, probReal_univ] using h
  let _ : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr (by
    intro h; rw [measureReal_def,h,ENNReal.toReal_top] at hμ; norm_num at hμ)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (by fun_prop : AEMeasurable (fun x : Space n => x.snd) σ)
    f.continuous.aestronglyMeasurable, hI f]
  exact sphere_height_integral hn f f.continuous


theorem sphere_average_chord_ratio (hn : 2 ≤ n) (x : Space n) (hx : 0 < ‖x‖)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ y : Space n, ‖x-s • y‖ ∂(sphereAmbientLaw (Space n))) =
      ‖x‖ * (sphereHeightConstant n * ∫ z in (-1:ℝ)..1, sphereWeight n z *
        Real.sqrt (1+(s/‖x‖)^2-2*(s/‖x‖)*z)) := by
  rw [sphere_average_chord hn x hs]
  let r := ‖x‖
  have hr : 0 < r := hx
  have h (z : ℝ) : Real.sqrt (chordSq r s z) =
      r*Real.sqrt (1+(s/r)^2-2*(s/r)*z) := by
    have hq : chordSq r s z = r^2*(1+(s/r)^2-2*(s/r)*z) := by
      unfold chordSq
      field_simp [hr.ne']
    rw [hq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  change (sphereHeightConstant n * ∫ z in (-1:ℝ)..1, sphereWeight n z * Real.sqrt (chordSq r s z)) =
      r * (sphereHeightConstant n * ∫ z in (-1:ℝ)..1, sphereWeight n z *
        Real.sqrt (1+(s/r)^2-2*(s/r)*z))
  simp_rw [h, mul_left_comm (sphereWeight n _) r]
  rw [intervalIntegral.integral_const_mul]
  ring


/-- Angular integration in radial-volume coordinates, valid in every concrete
Euclidean dimension at least three. -/
theorem angular_volume_kernel_eq (hn : 2 ≤ n) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    angularVolumeKernel (Space n) v w =
      sphereHeightConstant n * ∫ z in (-1:ℝ)..1, sphereWeight n z *
        Real.sqrt (chordSq (v^((((n+1:ℕ):ℝ))⁻¹)) (w^((((n+1:ℕ):ℝ))⁻¹)) z) := by
  let _ := sphereLaw_probability (Space n)
  let r := v^((((n+1:ℕ):ℝ))⁻¹)
  let s := w^((((n+1:ℕ):ℝ))⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg hv _
  have hs : 0 ≤ s := Real.rpow_nonneg hw _
  unfold angularVolumeKernel
  rw [finrank_space]
  let c := sphereHeightConstant n * ∫ z in (-1:ℝ)..1, sphereWeight n z *
    Real.sqrt (chordSq r s z)
  change (∫ ω : sphere (0:Space n) 1, ∫ η : sphere (0:Space n) 1, ‖r•ω.1-s•η.1‖
      ∂sphereLaw (Space n) ∂sphereLaw (Space n))=c
  have he (ω : sphere (0:Space n) 1) :
      (∫ η : sphere (0:Space n) 1, ‖r•ω.1-s•η.1‖ ∂sphereLaw (Space n))=c := by
    have hnorm : ‖r•ω.1‖=r := by
      rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,Real.norm_eq_abs,abs_of_nonneg hr]
    have h := sphere_average_chord hn (r•ω.1) hs
    rw [hnorm,sphereAmbientLaw,integral_map measurable_subtype_coe.aemeasurable
      ((by fun_prop : Continuous (fun y : Space n => ‖r•ω.1-s•y‖)).aestronglyMeasurable)] at h
    exact h
  simp only [he, MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

end VarianceSphereHeight
#print axioms VarianceSphereHeight.volume_integral_unit_ball_slices
#print axioms VarianceSphereHeight.vertical_integral_unitBallLaw
#print axioms VarianceSphereHeight.sphere_height_ball_moment
#print axioms VarianceSphereHeight.sphere_height_integral
#print axioms VarianceSphereHeight.sphere_average_chord
#print axioms VarianceSphereHeight.sphere_height_map
#print axioms VarianceSphereHeight.sphere_average_chord_ratio
#print axioms VarianceSphereHeight.angular_volume_kernel_eq

