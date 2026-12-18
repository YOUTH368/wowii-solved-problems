/- SPDX-License-Identifier: MIT
Polynomial approximation adapted from YOUTH368 Dim7SphereHeight.lean. -/
import Steinerberger28Dim4
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open MeasureTheory Set Metric Filter intervalIntegral VarianceCut VarianceDFour
open scoped ENNReal Interval
namespace PaperSphere

theorem sphere_height_monomial (k : ℕ) :
    (∫ x : Space, x.snd^k ∂normalizedSphereFour) =
      (2/Real.pi:ℝ) * ∫ t in (-1:ℝ)..1, Real.sqrt (1-t^2)*t^k := by
  have hm := sphere_moment_from_ball (fun x : Space => x.snd^k) (by fun_prop) k
    (by intro r _ x; change (r*x.snd)^k = _; exact mul_pow _ _ _)
  rw [hm,vertical_integral_normalized_ball_four (fun t => t^k) (by fun_prop)]
  let G (t : ℝ) := t^(k+1)*heightWeight t
  let g (t : ℝ) := ((k:ℝ)+4)*(heightWeight t*t^k)-3*(Real.sqrt (1-t^2)*t^k)
  have hd (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : HasDerivAt G (g t) t := by
    have hh := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)
    have he := (Real.hasDerivAt_rpow_const (x:=1-t^2) (p:=3/2) (Or.inr (by norm_num))).comp t hh
    have he' : HasDerivAt heightWeight
        ((3/2) * (1-t^2)^((3/2:ℝ)-1) * (0-(2:ℕ)*(id t)^(2-1)*1)) t := he
    have hw : heightWeight t = (1-t^2)*Real.sqrt (1-t^2) := by
      rw [heightWeight,Real.sqrt_eq_rpow,show (3/2:ℝ) = 1+1/2 by norm_num,
        Real.rpow_add_of_nonneg (by nlinarith [ht.1, ht.2] : 0 ≤ 1-t^2) (by norm_num) (by norm_num),Real.rpow_one]
    have hder := ((hasDerivAt_id' t).pow (k+1)).mul he'
    convert hder using 1 <;> try rfl
    unfold g
    rw [hw,show (3/2:ℝ)-1=1/2 by norm_num,← Real.sqrt_eq_rpow]
    simp only [id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    norm_num
    ring
  have hi : (∫ t in (-1:ℝ)..1, g t) = 0 := by
    have hc : Continuous g := by unfold g; have hw := heightWeight_continuous; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      hd t (by rwa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht)) (hc.intervalIntegrable _ _)]
    norm_num [G,heightWeight,Real.zero_rpow]
  unfold g at hi
  have h1 : Continuous (fun t : ℝ => heightWeight t*t^k) := heightWeight_continuous.mul (by fun_prop)
  have h2 : Continuous (fun t : ℝ => Real.sqrt (1-t^2)*t^k) := by fun_prop
  rw [intervalIntegral.integral_sub ((h1.const_mul _).intervalIntegrable _ _)
    ((h2.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  unfold heightWeight at hi
  field_simp
  linarith

theorem normalized_sphere_four_continuous_integrable {f : Space → ℝ} (hf : Continuous f) :
    Integrable f normalizedSphereFour := by
  let _ : IsProbabilityMeasure normalizedSphereFour := normalized_sphere_four_probability
  have hs : ∀ᵐ x ∂normalizedSphereFour, x ∈ sphere (0:Space) 1 :=
    (normalized_sphere_four_ae_unit).mono (fun _ h => mem_sphere_zero_iff_norm.mpr h)
  rw [← Measure.restrict_eq_self_of_ae_mem hs, ← IntegrableOn]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)

theorem sphere_height_polynomial (p : Polynomial ℝ) :
    (∫ x : Space, p.eval x.snd ∂normalizedSphereFour) =
      (2/Real.pi:ℝ) * ∫ t in (-1:ℝ)..1, (Real.sqrt (1-t^2))*p.eval t := by
  refine p.induction_on' ?_ ?_
  · intro p q hp hq
    have hiP := normalized_sphere_four_continuous_integrable (f:=fun x : Space => p.eval x.snd)
      (p.continuous.comp (by fun_prop))
    have hiQ := normalized_sphere_four_continuous_integrable (f:=fun x : Space => q.eval x.snd)
      (q.continuous.comp (by fun_prop))
    have hP : Continuous (fun t : ℝ => (Real.sqrt (1-t^2))*p.eval t) :=
      (by fun_prop : Continuous (fun t : ℝ => Real.sqrt (1-t^2))).mul p.continuous
    have hQ : Continuous (fun t : ℝ => (Real.sqrt (1-t^2))*q.eval t) :=
      (by fun_prop : Continuous (fun t : ℝ => Real.sqrt (1-t^2))).mul q.continuous
    simp_rw [Polynomial.eval_add,mul_add]
    rw [MeasureTheory.integral_add hiP hiQ,
      intervalIntegral.integral_add (hP.intervalIntegrable (-1) 1) (hQ.intervalIntegrable (-1) 1),
      hp,hq]
    ring
  · intro k a
    simp_rw [Polynomial.eval_monomial, show ∀ x : ℝ, (Real.sqrt (1-x^2))*(a*x^k) = a*((Real.sqrt (1-x^2))*x^k) by intro; ring]
    rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul, sphere_height_monomial]
    ring

theorem sphere_four_height_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : Space, f x.snd ∂normalizedSphereFour) =
      (2/Real.pi:ℝ) * ∫ t in (-1:ℝ)..1, (Real.sqrt (1-t^2))*f t := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  let lhs := ∫ x : Space, f x.snd ∂σ
  let rhs := (2/Real.pi:ℝ) * ∫ t in (-1:ℝ)..1, (Real.sqrt (1-t^2))*f t
  change lhs = rhs
  by_contra hne
  let ε := |lhs-rhs|/3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hε
  have hsp : ∀ᵐ x ∂σ, x.snd ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [normalized_sphere_four_ae_unit] with x hx
    apply abs_le.mp
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx,Real.norm_eq_abs] at h
    nlinarith [sq_nonneg ‖x.fst‖,abs_nonneg x.snd]
  have hiF := normalized_sphere_four_continuous_integrable (f:=fun x : Space => f x.snd)
    (hf.comp (by fun_prop))
  have hiP := normalized_sphere_four_continuous_integrable (f:=fun x : Space => p.eval x.snd)
    (p.continuous.comp (by fun_prop))
  have hleft : |(∫ x : Space, p.eval x.snd ∂σ)-lhs| ≤ ε := by
    unfold lhs
    rw [← MeasureTheory.integral_sub hiP hiF, ← Real.norm_eq_abs]
    have hbnd : ∀ᵐ x ∂σ, ‖p.eval x.snd-f x.snd‖ ≤ ε :=
      hsp.mono (fun x hx => by rw [Real.norm_eq_abs]; exact (hp _ hx).le)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hbnd
  let g (t : ℝ) := (Real.sqrt (1-t^2))*(p.eval t-f t)
  have hg : Continuous g := (by fun_prop : Continuous (fun t : ℝ => Real.sqrt (1-t^2))).mul (p.continuous.sub hf)
  have hI := (intervalIntegral.norm_integral_le_integral_norm (f:=g) (μ:=volume) (by norm_num : (-1:ℝ) ≤ 1))
  have hW : (2/Real.pi)*(∫ t in (-1:ℝ)..1, Real.sqrt (1-t^2)) = 1 := by
    simpa only [pow_zero,mul_one,MeasureTheory.integral_const,probReal_univ,one_smul] using (sphere_height_monomial 0).symm
  have hi := intervalIntegral.integral_mono_on (a:=(-1:ℝ)) (b:=1) (μ:=volume)
    (by norm_num) (hg.norm.intervalIntegrable (-1) 1)
    (((show Continuous (fun t : ℝ => Real.sqrt (1-t^2)) by fun_prop).const_mul ε).intervalIntegrable (-1) 1)
    (fun t ht => by
      have ht' : |t| ≤ 1 := abs_le.mpr ht
      have hw : 0 ≤ Real.sqrt (1-t^2) := Real.sqrt_nonneg _
      change ‖(Real.sqrt (1-t^2))*(p.eval t-f t)‖ ≤ ε*(Real.sqrt (1-t^2))
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hp _ ht).le hw)
  rw [intervalIntegral.integral_const_mul] at hi
  have hright : |(2/Real.pi:ℝ)*(∫ t in (-1:ℝ)..1, (Real.sqrt (1-t^2))*p.eval t)-rhs| ≤ ε := by
    have hk : (∫ t in (-1:ℝ)..1, g t) =
        (∫ t in (-1:ℝ)..1, (Real.sqrt (1-t^2))*p.eval t) - ∫ t in (-1:ℝ)..1, (Real.sqrt (1-t^2))*f t := by
      unfold g
      simp_rw [mul_sub]
      apply intervalIntegral.integral_sub
      · exact ((by fun_prop : Continuous (fun t : ℝ => Real.sqrt (1-t^2))).mul p.continuous).intervalIntegrable _ _
      · exact ((by fun_prop : Continuous (fun t : ℝ => Real.sqrt (1-t^2))).mul hf).intervalIntegrable _ _
    unfold rhs
    rw [← mul_sub,← hk,abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/Real.pi),← Real.norm_eq_abs]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hI.trans hi) (by positivity : (0:ℝ) ≤ 2/Real.pi)
      _ = ε := by rw [mul_left_comm,hW,mul_one]
  have hpoly := sphere_height_polynomial p
  change (∫ x : Space, p.eval x.snd ∂σ) = _ at hpoly
  rw [← hpoly] at hright
  have hb := abs_sub_le lhs (∫ x : Space, p.eval x.snd ∂σ) rhs
  rw [abs_sub_comm lhs (∫ x : Space, p.eval x.snd ∂σ)] at hb
  dsimp [ε] at hleft hright
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]



theorem exact_mean : innerSpaceMean normalizedSphereFour normalizedSphereFour = 64/(15*Real.pi) := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  let e := axis 1
  have he : ‖e‖ = 1 := by simpa [e] using norm_axis 1
  have hσ := normalized_sphere_four_ae_unit
  have hσ₁ : Integrable (fun x : Space => ‖x‖) σ :=
    (integrable_const (1:ℝ)).congr (hσ.mono fun _ hx => hx.symm)
  have hM : innerSpaceMean σ σ = distancePotential σ e := by
    rw [← potential_integral σ σ hσ₁ hσ₁]
    have hp : (fun x => distancePotential σ x) =ᵐ[σ] fun _ => distancePotential σ e := by
      filter_upwards [hσ] with x hx
      exact potential_eq_of_norm_eq σ normalized_sphere_four_invariant (hx.trans he.symm)
    rw [MeasureTheory.integral_congr_ae hp]
    simp

  rw [hM]
  change (∫ x : Space, ‖axis 1-x‖ ∂normalizedSphereFour) = _
  have hs : (fun x : Space => ‖axis 1-x‖) =ᵐ[normalizedSphereFour]
      (fun x : Space => Real.sqrt (2-2*x.snd)) := by
    filter_upwards [hσ] with x hx
    have hm : ‖axis 1-x‖^2 = 2-2*x.snd := by
      rw [norm_sub_sq_real, show ‖axis 1‖ = 1 from he, hx, axis_inner]
      ring
    rw [← hm,Real.sqrt_sq (norm_nonneg _)]
  rw [MeasureTheory.integral_congr_ae hs,
    sphere_four_height_integral (fun t => Real.sqrt (2-2*t)) (by fun_prop)]
  simp_rw [mul_comm (Real.sqrt (1-_^2))]
  rw [scalar_sphere_mean_integral]
  ring

#print axioms sphere_height_monomial
#print axioms sphere_four_height_integral
#print axioms exact_mean
end PaperSphere
