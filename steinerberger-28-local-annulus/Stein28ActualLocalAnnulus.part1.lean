/- SPDX-License-Identifier: MIT -/
import BandBase
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Topology
open scoped RealInnerProductSpace

namespace Stein28BallDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The length on a ray from a point of the unit sphere that remains in
the unit ball. The ray parameter is strictly positive. -/
theorem ray_mem_unit_ball {e θ : E} (he : ‖e‖ = 1) (hθ : ‖θ‖ = 1)
    {r : ℝ} (hr : 0 < r) : ‖e - r • θ‖ < 1 ↔ r < 2 * ⟪e, θ⟫ := by
  have H : ‖e - r • θ‖ ^ 2 = 1 - 2*r*⟪e, θ⟫ + r^2 := by
    rw [norm_sub_sq_real, norm_smul, he, hθ, real_inner_smul_right, Real.norm_eq_abs,
      abs_of_pos hr]
    ring
  constructor
  · intro h
    have H' : ‖e-r • θ‖^2 < 1 := by
      have := mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖e - r • θ‖ by positivity)
      nlinarith only [this]
    by_contra! hh
    nlinarith only [H, H', mul_nonneg hr.le (sub_nonneg.mpr hh)]
  · intro h
    by_contra! hh
    nlinarith only [H, mul_pos hr (sub_pos.mpr h),
      mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ ‖e - r • θ‖ + 1 by positivity)]

/-- The radial derivative of the pointwise distance at radius one. -/
theorem pointwise_distance_deriv {e y : E} (hne : y ≠ e) :
    HasDerivAt (fun r : ℝ => ‖r • e - y‖) (⟪e, e-y⟫ / ‖e-y‖) 1 := by
  let P : ℝ → ℝ := fun r => r^2 * ‖e‖^2 - (2 * ⟪e,y⟫)*r + ‖y‖^2
  have hP (r : ℝ) : P r = ‖r • e - y‖^2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold P
    ring
  have hn : ‖e-y‖ ≠ 0 := by simpa [sub_eq_zero] using hne.symm
  have hd : HasDerivAt P (2 * ‖e‖^2 - 2 * ⟪e, y⟫) 1 := by
    have base : HasDerivAt (fun r : ℝ => r^2) 2 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have hId : HasDerivAt (fun r : ℝ => r) 1 1 := hasDerivAt_id 1
    simpa [P] using ((base.mul_const (‖e‖^2)).sub
      (hId.const_mul (2 * ⟪e,y⟫))).add_const (‖y‖^2)
  have hP1 : P 1 = ‖e-y‖^2 := by simpa using hP 1
  have hs := hd.sqrt (by rw [hP1]; exact pow_ne_zero _ hn)
  have hfun : (fun r : ℝ => Real.sqrt (P r)) = fun r : ℝ => ‖r • e - y‖ := by
    funext r
    rw [hP, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun, hP1, Real.sqrt_sq (norm_nonneg _)] at hs
  convert hs using 1
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  field_simp

/-- Along a positive ray from the boundary point, the pointwise
derivative is simply the inward cosine. -/
theorem ray_derivative_cosine {e θ : E} (hθ : ‖θ‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ⟪e,e-(e-ρ • θ)⟫ / ‖e-(e-ρ • θ)‖ = ⟪e, θ⟫ := by
  rw [sub_sub_cancel, real_inner_smul_right, norm_smul, hθ,
    Real.norm_eq_abs, abs_of_pos hρ, mul_one]
  field_simp

/-- Differentiation of the averaged distance at radius one for any finite
measure with integrable boundary distances and no atom at the boundary
point itself. In particular no regularity of the density is needed. -/
theorem distance_potential_deriv
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {e : E} (he : ‖e‖ = 1) (h_atom : μ {e} = 0)
    (h_int : Integrable (fun y => ‖e-y‖) μ) :
    HasDerivAt (fun r : ℝ => ∫ y, ‖r • e - y‖ ∂μ)
      (∫ y, ⟪e,e-y⟫ / ‖e-y‖ ∂μ) 1 := by
  have hm : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), AEStronglyMeasurable (fun y => ‖r • e - y‖) μ :=
    Filter.Eventually.of_forall (fun r => (show Continuous (fun y => ‖r • e - y‖) by
      fun_prop).aestronglyMeasurable)
  have hmeas : AEStronglyMeasurable (fun y => ⟪e,e-y⟫ / ‖e-y‖) μ := by
    exact ((show Continuous (fun y => ⟪e,e-y⟫) by fun_prop).measurable.div
      (show Continuous (fun y => ‖e-y‖) by fun_prop).measurable).aestronglyMeasurable
  have hlip : ∀ y : E, LipschitzWith 1 (fun r : ℝ => ‖r • e - y‖) := by
    intro y
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    calc
      |‖a • e - y‖ - ‖b • e - y‖| ≤ ‖(a • e - y) - (b • e - y)‖ :=
        abs_norm_sub_norm_le _ _
      _ = |a-b| := by
        rw [sub_sub_sub_cancel_right, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hne : ∀ᵐ y ∂μ, y ≠ e := by
    rw [ae_iff]
    simpa using h_atom
  have hdiff := hne.mono (fun _ hh => pointwise_distance_deriv hh)
  have H := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (s := Set.univ) (bound := fun _ : E => (1 : ℝ))
    (Filter.univ_mem) hm (by simpa using h_int) hmeas
    (Filter.Eventually.of_forall (fun y => by simpa using hlip y))
    (integrable_const _) hdiff
  exact H.2

#print axioms ray_mem_unit_ball
#print axioms pointwise_distance_deriv
#print axioms ray_derivative_cosine
#print axioms distance_potential_deriv

end Stein28BallDerivative

open MeasureTheory Set

namespace Stein28RayIntegral

/-- The two radial integrals on an inward ray contribute the same angular
moment up to their dimensional factors. No assumption on the sign of
the angular coordinate is needed. -/
theorem ray_radial_moment_identity (n : ℕ) (a : ℝ) :
    (2 * ((n : ℝ)+1)) * (∫ r in Ioo (0 : ℝ) (2*a), a * r^n) =
      ((n : ℝ)+2) * (∫ r in Ioo (0 : ℝ) (2*a), r^(n+1)) := by
  by_cases ha : 0 ≤ a
  · have ha' : 0 ≤ 2*a := by positivity
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha',
      ← intervalIntegral.integral_of_le ha', integral_pow, integral_pow]
    simp only [zero_pow (show n + 1 ≠ 0 by omega), zero_pow (show n + 1 + 1 ≠ 0 by omega),
      sub_zero, Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    rw [pow_succ (2 * a) (n + 1)]
    ring
  · have hempty : Ioo (0 : ℝ) (2*a) = ∅ := Ioo_eq_empty (by linarith)
    simp [hempty]

#print axioms ray_radial_moment_identity

end Stein28RayIntegral

open MeasureTheory Set Metric

namespace Stein28HaarPolar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Polar change of variables for an arbitrary real integrand, without
requiring it to be radial. The integrals here are Bochner integrals. -/
theorem integral_haar_polar (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ) :
    (∫ x, f x ∂μ) =
      ∫ z : (sphere (0 : E) 1) × Ioi (0 : ℝ), f ((z.2 : ℝ) • (z.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  let H := homeomorphUnitSphereProd E
  have Hval (x : ({(0 : E)}ᶜ : Set E)) :
      ((H x).2 : ℝ) • ((H x).1 : E) = (x : E) := by
    have J := H.symm_apply_apply x
    change ((H x).2 : ℝ) • ((H x).1 : E) = (x : E)
    exact congrArg Subtype.val J
  calc
    (∫ x, f x ∂μ) = ∫ x : ({(0 : E)}ᶜ : Set E), f x.1 ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = _ := by
      have hp := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun z => f ((z.2 : ℝ) • (z.1 : E)))
      rw [← hp]
      apply integral_congr_ae
      filter_upwards with x
      exact congrArg f (Hval x).symm

/-- Express the weighted positive-radius measure as a one-dimensional
Lebesgue integral. -/
theorem integral_volumeIoiPow_real (n : ℕ) (f : ℝ → ℝ) :
    (∫ y : Ioi (0 : ℝ), f y ∂Measure.volumeIoiPow n) =
      ∫ y in Ioi (0 : ℝ), y^n * f y := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a^n) • f a]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change Real.toNNReal (x^n) • f x = x^n * f x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Integrability is also preserved by the same polar change of variables. -/
theorem integrable_haar_polar (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ)
    (hf : Integrable f μ) :
    Integrable (fun z : (sphere (0 : E) 1) × Ioi (0 : ℝ) => f ((z.2 : ℝ) • (z.1 : E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  let H := homeomorphUnitSphereProd E
  have Hval (x : ({(0 : E)}ᶜ : Set E)) :
      ((H x).2 : ℝ) • ((H x).1 : E) = (x : E) := congrArg Subtype.val (H.symm_apply_apply x)
  let F := fun z : (sphere (0 : E) 1) × Ioi (0 : ℝ) => f ((z.2 : ℝ) • (z.1 : E))
  apply (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _) (g := F)).mp
  have hh : Integrable (fun x : ({(0 : E)}ᶜ : Set E) => f x.1) (μ.comap (↑)) := by
    have Hf : IntegrableOn f ({(0 : E)}ᶜ) μ := by
      rwa [IntegrableOn, restrict_compl_singleton]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).1 Hf
  apply hh.congr
  filter_upwards with x
  exact congrArg f (Hval x).symm

#print axioms integrable_haar_polar
#print axioms integral_volumeIoiPow_real
#print axioms integral_haar_polar

end Stein28HaarPolar

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace Stein28BoundaryPolarRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The norm and normalized inward directional derivative, integrated on
the ball of radius one centered at the boundary vector, obey a simple
dimension-dependent identity. This formulation uses the reflected
coordinate `z = e - y`. -/
theorem boundary_ray_integral_ratio (μ : Measure E) [μ.IsAddHaarMeasure] {e : E}
    (he : ‖e‖ = 1)
    (hf : IntegrableOn (fun z : E => ‖z‖) (ball e 1) μ)
    (hg : IntegrableOn (fun z : E => ⟪e,z⟫ / ‖z‖) (ball e 1) μ) :
    (2 * (Module.finrank ℝ E : ℝ)) * (∫ z in ball e 1, ⟪e,z⟫ / ‖z‖ ∂μ) =
      ((Module.finrank ℝ E : ℝ) + 1) * (∫ z in ball e 1, ‖z‖ ∂μ) := by
  let n := Module.finrank ℝ E - 1
  have hn : n + 1 = Module.finrank ℝ E := Nat.sub_add_cancel (Nat.one_le_of_lt Module.finrank_pos)
  let F := (ball e 1).indicator (fun z : E => ‖z‖)
  let G := (ball e 1).indicator (fun z : E => ⟪e,z⟫ / ‖z‖)
  have hfI : Integrable F μ := hf.integrable_indicator measurableSet_ball
  have hgI : Integrable G μ := hg.integrable_indicator measurableSet_ball
  have eqF : (∫ z in ball e 1, ‖z‖ ∂μ) = ∫ z, F z ∂μ :=
    (integral_indicator measurableSet_ball).symm
  have eqG : (∫ z in ball e 1, ⟪e,z⟫ / ‖z‖ ∂μ) = ∫ z, G z ∂μ :=
    (integral_indicator measurableSet_ball).symm
  rw [eqF, eqG, Stein28HaarPolar.integral_haar_polar μ F, Stein28HaarPolar.integral_haar_polar μ G,
    integral_prod _ (Stein28HaarPolar.integrable_haar_polar μ F hfI),
    integral_prod _ (Stein28HaarPolar.integrable_haar_polar μ G hgI),
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  have hθ : ‖(θ : E)‖ = 1 := by have h := θ.2; rwa [mem_sphere, dist_zero_right] at h
  have rayMem {r : ℝ} (hr : 0 < r) : r • (θ : E) ∈ ball e 1 ↔ r < 2 * ⟪e, (θ : E)⟫ := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact Stein28BallDerivative.ray_mem_unit_ball he hθ hr
  have hF : (∫ r : Ioi (0 : ℝ), F ((r : ℝ) • (θ : E)) ∂Measure.volumeIoiPow n) =
      ∫ r in Ioo (0 : ℝ) (2 * ⟪e,(θ : E)⟫), r^(n+1) := by
    rw [Stein28HaarPolar.integral_volumeIoiPow_real n (fun r => F (r • (θ : E)))]
    have hf' : (∫ r in Ioi (0 : ℝ), r^n * F (r • (θ : E))) =
        ∫ r in Ioi (0 : ℝ), (Iio (2*⟪e,(θ : E)⟫)).indicator (fun t : ℝ => t^(n+1)) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hnrm : ‖r • (θ : E)‖ = r := by
        rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      by_cases hh : r < 2 * ⟪e, (θ : E)⟫
      · simp only [F, indicator_of_mem ((rayMem hr).2 hh), hnrm, mem_Iio.mpr hh, indicator_of_mem,
          pow_succ]
      · simp [F, hh, show r • (θ : E) ∉ ball e 1 from fun h => hh ((rayMem hr).1 h)]
    rw [hf', integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio]
  have hG : (∫ r : Ioi (0 : ℝ), G ((r : ℝ) • (θ : E)) ∂Measure.volumeIoiPow n) =
      ∫ r in Ioo (0 : ℝ) (2 * ⟪e,(θ : E)⟫), ⟪e,(θ : E)⟫ * r^n := by
    rw [Stein28HaarPolar.integral_volumeIoiPow_real n (fun r => G (r • (θ : E)))]
    have hg' : (∫ r in Ioi (0 : ℝ), r^n * G (r • (θ : E))) =
        ∫ r in Ioi (0 : ℝ), (Iio (2*⟪e,(θ : E)⟫)).indicator
          (fun t : ℝ => ⟪e,(θ : E)⟫ * t^n) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hnrm : ‖r • (θ : E)‖ = r := by
        rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      by_cases hh : r < 2 * ⟪e, (θ : E)⟫
      · simp only [G, indicator_of_mem ((rayMem hr).2 hh), hnrm, real_inner_smul_right,
          mem_Iio.mpr hh, indicator_of_mem]
        rw [mul_comm r, mul_div_cancel_right₀ _ (ne_of_gt hr), mul_comm]
      · simp [G, hh, show r • (θ : E) ∉ ball e 1 from fun h => hh ((rayMem hr).1 h)]
    rw [hg', integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio]
  change 2 * (Module.finrank ℝ E : ℝ) * (∫ r : Ioi (0 : ℝ), G ((r : ℝ) • (θ : E))
    ∂Measure.volumeIoiPow n) = (↑(Module.finrank ℝ E) + 1) *
      (∫ r : Ioi (0 : ℝ), F ((r : ℝ) • (θ : E)) ∂Measure.volumeIoiPow n)
  rw [hG, hF, ← hn]
  convert Stein28RayIntegral.ray_radial_moment_identity n ⟪e,(θ : E)⟫ using 2 <;> push_cast <;> ring

#print axioms boundary_ray_integral_ratio

end Stein28BoundaryPolarRatio

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace Stein28BoundaryOfBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
/-- Reflecting about the displacement from a boundary point transports the
unit ball to the ball centered at the boundary point. -/
theorem translated_ball_integral (μ : Measure E) [μ.IsAddHaarMeasure] (e : E)
    (f : E → ℝ) :
    (∫ y in ball (0 : E) 1, f (e-y) ∂μ) = ∫ z in ball e 1, f z ∂μ := by
  let F := (ball e (1 : ℝ)).indicator f
  let _ : μ.IsNegInvariant := ⟨by
    rw [Measure.neg]
    simp⟩
  have hpres := (μ.measurePreserving_sub_left e).integral_comp
    (measurableEmbedding_subLeft e) F
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, ← hpres]
  apply integral_congr_ae
  filter_upwards with y
  have hmem : e-y ∈ ball e (1 : ℝ) ↔ y ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_eq_norm, show e-y-e = -y by abel, norm_neg, mem_ball, dist_zero_right]
  by_cases hy : y ∈ ball (0 : E) 1 <;> simp [F, hy, hmem]

/-- The actual Haar unit-ball potential is differentiable at a unit
boundary vector and its derivative (u) satisfies (2du=(d+1)U(1)).
No moment or integrability hypothesis is imposed beyond finiteness of
dimension and Haar volume. This lemma uses unnormalized Haar volume;
the same identity follows after dividing by the volume of the ball. -/
theorem unit_ball_boundary_derivative (μ : Measure E) [μ.IsAddHaarMeasure] {e : E}
    (he : ‖e‖ = 1) :
    let U : ℝ → ℝ := fun r => ∫ y in ball (0 : E) 1, ‖r • e-y‖ ∂μ
    ∃ u : ℝ, HasDerivAt U u 1 ∧
      (2 * (Module.finrank ℝ E : ℝ)) * u = ((Module.finrank ℝ E : ℝ) + 1) * U 1 := by
  let ν := μ.restrict (ball (0 : E) 1)
  let _ : IsFiniteMeasure ν := ⟨by simp [ν, measure_ball_lt_top]⟩
  let F : E → ℝ := fun z => ‖z‖
  let G : E → ℝ := fun z => ⟪e,z⟫ / ‖z‖
  have hf : IntegrableOn F (ball e 1) μ := by
    apply μ.integrableOn_of_bounded measure_ball_lt_top.ne continuous_norm.aestronglyMeasurable
    refine (ae_restrict_mem measurableSet_ball).mono ?_
    intro z hz
    have hz' : ‖z-e‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
    have hnorm := norm_add_le (z-e) e
    rw [sub_add_cancel, he] at hnorm
    change ‖‖z‖‖ ≤ 2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    linarith
  have hg : IntegrableOn G (ball e 1) μ := by
    have hgM : AEStronglyMeasurable G μ := by
      exact ((show Continuous (fun z : E => ⟪e,z⟫) by fun_prop).measurable.div
        continuous_norm.measurable).aestronglyMeasurable
    apply μ.integrableOn_of_bounded measure_ball_lt_top.ne hgM
    filter_upwards with z
    change ‖⟪e,z⟫ / ‖z‖‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _)]
    by_cases hzero : ‖z‖ = 0
    · simp [hzero]
    · have hh := abs_real_inner_le_norm e z
      rw [he, one_mul] at hh
      exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))).2 (by simpa using hh)
  have hAtom : ν {e} = 0 := measure_singleton e
  have hb :
      Integrable (fun y : E => ‖e-y‖) ν := by
    have hb1 : AEStronglyMeasurable (fun y : E => ‖e-y‖) μ :=
      (show Continuous (fun y : E => ‖e-y‖) by fun_prop).aestronglyMeasurable
    apply μ.integrableOn_of_bounded measure_ball_lt_top.ne hb1
    refine (ae_restrict_mem measurableSet_ball).mono ?_
    intro y hy
    have hy' : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
    change ‖‖e-y‖‖ ≤ 2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hnorm := norm_sub_le e y
    linarith
  refine ⟨∫ y, ⟪e,e-y⟫ / ‖e-y‖ ∂ν, Stein28BallDerivative.distance_potential_deriv ν he hAtom hb, ?_⟩
  change 2 * (Module.finrank ℝ E : ℝ) * (∫ y in ball (0 : E) 1, G (e-y) ∂μ) =
    ((Module.finrank ℝ E : ℝ) + 1) * (∫ y in ball (0 : E) 1, ‖(1 : ℝ) • e-y‖ ∂μ)
  simp only [one_smul]
  rw [translated_ball_integral μ e G, show (fun y : E => ‖e-y‖) = fun y => F (e-y) from rfl,
    translated_ball_integral μ e F]
  exact Stein28BoundaryPolarRatio.boundary_ray_integral_ratio μ he hf hg

#print axioms unit_ball_boundary_derivative

end Stein28BoundaryOfBall

open MeasureTheory Set

namespace Stein28BulkRayPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescale the smaller radius when integrating the distance on a pair of
rays. This is the inner part of the bulk-to-boundary mean identity. -/
theorem smaller_radius_scale (θ φ : E) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, s^n * ‖s • θ - t • φ‖) =
      t^(n+2) * ∫ v in (0 : ℝ)..1, v^n * ‖v • θ - φ‖ := by
  have he := intervalIntegral.smul_integral_comp_mul_left
    (fun s : ℝ => s^n * ‖s • θ - t • φ‖) (a := 0) (b := 1) t
  simp only [mul_zero, mul_one, smul_eq_mul] at he
  rw [← he]
  have H : (fun x : ℝ => (t*x)^n * ‖(t*x) • θ - t • φ‖) =
      fun x => (t^n*t) * (x^n * ‖x • θ - φ‖) := by
    funext x
    rw [mul_pow, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    ring
  rw [H, intervalIntegral.integral_const_mul]
  rw [pow_add, pow_two]
  ring

/-- The radial triangular integral for a fixed pair of directions. -/
theorem triangle_bulk_boundary_ratio (θ φ : E) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, t^n * ∫ s in (0 : ℝ)..t, s^n * ‖s • θ - t • φ‖) =
      (∫ v in (0 : ℝ)..1, v^n * ‖v • θ - φ‖) / (2*(n : ℝ)+3) := by
  let h : ℝ := ∫ v in (0 : ℝ)..1, v^n * ‖v • θ - φ‖
  have H :
      (∫ t in (0 : ℝ)..1, t^n * ∫ s in (0 : ℝ)..t, s^n * ‖s • θ - t • φ‖) =
        ∫ t in (0 : ℝ)..1, t^(n+n+2) * h := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : 0 ≤ t := by
      rw [uIcc_of_le zero_le_one] at ht
      exact ht.1
    change t^n * (∫ s in (0 : ℝ)..t, s^n * ‖s • θ - t • φ‖) = t^(n+n+2) * h
    rw [smaller_radius_scale θ φ n ht', ← mul_assoc, ← pow_add,
      show n + (n+2) = n+n+2 by omega]
  rw [H, intervalIntegral.integral_mul_const, integral_pow]
  simp only [one_pow, zero_pow (show n+n+2+1 ≠ 0 by omega), sub_zero, Nat.cast_add, Nat.cast_ofNat]
  have hd : (n : ℝ) + n + 2 + 1 = 2*(n : ℝ)+3 := by ring
  rw [hd]
  unfold h
  ring

/-- Decompose the square into two ordered radial triangles. This concrete
identity eliminates both radius variables in the bulk integral for a
fixed pair of directions. -/
theorem square_bulk_boundary_ratio (θ φ : E) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, t^n * ∫ s in (0 : ℝ)..1, s^n * ‖s • θ - t • φ‖) =
      ((∫ v in (0 : ℝ)..1, v^n * ‖v • θ - φ‖) +
        (∫ v in (0 : ℝ)..1, v^n * ‖v • φ - θ‖)) / (2*(n : ℝ)+3) := by
  let f : ℝ → ℝ → ℝ := fun t s => t^n * (s^n * ‖s • θ - t • φ‖)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let L : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let F := Function.uncurry f
  have hL : MeasurableSet L := measurableSet_le measurable_snd measurable_fst
  have hF : Continuous F := by unfold F f Function.uncurry; fun_prop
  have hf : Integrable F (ν.prod ν) := by
    have hfc := hF.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    have hfsub := hfc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    change Integrable F (((volume : Measure ℝ).restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))
    rwa [Measure.prod_restrict]
  have hfL := hf.indicator hL
  have hfR := hf.indicator hL.compl
  have hsplit : F = L.indicator F + Lᶜ.indicator F := by
    funext p
    by_cases hp : p ∈ L <;> simp [hp]
  have hclearL (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫ s, L.indicator F (t,s) ∂ν) = t^n * ∫ s in (0 : ℝ)..t, s^n * ‖s • θ - t • φ‖ := by
    have hFun : (fun s => L.indicator F (t,s)) = (Iic t).indicator (f t) := by
      funext s
      rfl
    have hInter : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 t := by
      ext s
      constructor
      · exact fun hs => ⟨hs.2.1, hs.1⟩
      · exact fun hs => ⟨hs.2, hs.1, hs.2.trans ht.2⟩
    rw [hFun, integral_indicator measurableSet_Iic, show ν = volume.restrict (Ioc 0 1) from rfl, Measure.restrict_restrict measurableSet_Iic,
      hInter, ← intervalIntegral.integral_of_le ht.1.le]
    rw [← intervalIntegral.integral_const_mul]
  have hclearR (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      (∫ t, Lᶜ.indicator F (t,s) ∂ν) = s^n * ∫ t in (0 : ℝ)..s, t^n * ‖t • φ - s • θ‖ := by
    have hFun : (fun t => Lᶜ.indicator F (t,s)) = (Iio s).indicator
        (fun t => s^n * (t^n * ‖t • φ - s • θ‖)) := by
      funext t
      by_cases hh : t < s
      · have hLmem : (t,s) ∈ Lᶜ := fun h => not_le_of_gt hh h
        simp only [indicator_of_mem hLmem, mem_Iio.mpr hh, indicator_of_mem]
        dsimp [F, f]
        rw [norm_sub_rev]
        ring
      · have hLmem : (t,s) ∈ L := le_of_not_gt hh
        simp [hLmem, hh]
    have hInter : Iio s ∩ Ioc (0 : ℝ) 1 = Ioo 0 s := by
      ext t
      constructor
      · exact fun ht => ⟨ht.2.1, ht.1⟩
      · exact fun ht => ⟨ht.2, ht.1, ht.2.le.trans hs.2⟩
    rw [hFun, integral_indicator measurableSet_Iio, show ν = volume.restrict (Ioc 0 1) from rfl, Measure.restrict_restrict measurableSet_Iio,
      hInter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
    rw [← intervalIntegral.integral_const_mul]
  have hfirst : (∫ t, ∫ s, L.indicator F (t,s) ∂ν ∂ν) =
      ∫ t in (0 : ℝ)..1, t^n * ∫ s in (0 : ℝ)..t, s^n * ‖s • θ - t • φ‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hclearL
  have hsecond : (∫ t, ∫ s, Lᶜ.indicator F (t,s) ∂ν ∂ν) =
      ∫ s in (0 : ℝ)..1, s^n * ∫ t in (0 : ℝ)..s, t^n * ‖t • φ - s • θ‖ := by
    rw [integral_integral_swap (f := fun t s => Lᶜ.indicator F (t,s)) hfR, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hclearR
  have hmain : (∫ t in (0 : ℝ)..1, t^n * ∫ s in (0 : ℝ)..1, s^n * ‖s • θ - t • φ‖) =
      ∫ p, F p ∂ν.prod ν := by
    rw [integral_prod _ hf, intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards with t
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [hmain, hsplit]
  change (∫ p, L.indicator F p + Lᶜ.indicator F p ∂ν.prod ν) = _
  rw [integral_add hfL hfR, integral_prod _ hfL, integral_prod _ hfR,
    hfirst, hsecond, triangle_bulk_boundary_ratio θ φ n, triangle_bulk_boundary_ratio φ θ n,
    add_div]

#print axioms square_bulk_boundary_ratio

#print axioms smaller_radius_scale
#print axioms triangle_bulk_boundary_ratio

end Stein28BulkRayPair

open MeasureTheory Set Metric Submodule
open scoped RealInnerProductSpace

namespace Stein28BallRotations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A linear isometry sending one unit boundary vector to another. -/
theorem exists_isometry_sends_unit {e φ : E} (he : ‖e‖ = 1) (hφ : ‖φ‖ = 1) :
    ∃ A : E ≃ₗᵢ[ℝ] E, A e = φ := by
  by_cases H : e + φ = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -e = φ
    exact neg_eq_of_add_eq_zero_right H
  · let A := Submodule.reflection (ℝ ∙ (e+φ))
    refine ⟨A, ?_⟩
    have Hden : ‖e+φ‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr H)
    have hnorm : ‖e+φ‖^2 = 2 * ⟪e+φ,e⟫ := by
      rw [norm_add_sq_real, inner_add_left, real_inner_comm φ e, real_inner_self_eq_norm_sq, he, hφ]
      ring
    have hcoeff : (2 : ℝ) * (⟪e+φ,e⟫ / ‖e+φ‖^2) = 1 := by
      field_simp
      exact hnorm.symm
    change (Submodule.reflection (ℝ ∙ (e+φ))) e = φ
    rw [Submodule.reflection_singleton_apply, two_nsmul, ← two_smul ℝ, smul_smul]
    change (2 * (⟪e+φ,e⟫ / ‖e+φ‖^2)) • (e+φ) - e = φ
    rw [hcoeff, one_smul]
    abel

variable [MeasurableSpace E] [BorelSpace E]

/-- The averaged distance to the unit ball is independent of the direction
of its radial source. This uses actual Euclidean Haar measure. -/
theorem unit_ball_potential_direction_independent {e φ : E} (he : ‖e‖ = 1) (hφ : ‖φ‖ = 1)
    (r : ℝ) :
    (∫ y in ball (0 : E) 1, ‖r • e-y‖) = ∫ y in ball (0 : E) 1, ‖r • φ-y‖ := by
  obtain ⟨A, hA⟩ := exists_isometry_sends_unit he hφ
  let F := (ball (0 : E) (1 : ℝ)).indicator (fun y : E => ‖r • φ-y‖)
  have hmap := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding F
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, ← hmap]
  apply integral_congr_ae
  filter_upwards with y
  have hnorm : ‖r • φ-A y‖ = ‖r • e-y‖ := by
    rw [← hA, ← A.map_smul, ← A.map_sub, A.norm_map]
  have hm : A y ∈ ball (0 : E) (1 : ℝ) ↔ y ∈ ball (0 : E) 1 := by
    simp [mem_ball, dist_zero_right]
  by_cases hy : y ∈ ball (0 : E) (1 : ℝ) <;> simp [F, hy, hm, hnorm]

#print axioms exists_isometry_sends_unit
#print axioms unit_ball_potential_direction_independent

end Stein28BallRotations

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace Stein28BallBulkBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Disintegrate the integral over the unit ball into sphere and radius. -/
theorem unit_ball_integral_polar (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ)
    (hf : IntegrableOn f (ball (0 : E) 1) μ) :
    (∫ y in ball (0 : E) 1, f y ∂μ) =
      ∫ θ : sphere (0 : E) 1,
        (∫ r in (0 : ℝ)..1, r^(Module.finrank ℝ E - 1) * f (r • (θ : E))) ∂μ.toSphere := by
  let F := (ball (0 : E) 1).indicator f
  have hfI : Integrable F μ := hf.integrable_indicator measurableSet_ball
  have hEq : (∫ y in ball (0 : E) 1, f y ∂μ) = ∫ y, F y ∂μ :=
    (integral_indicator measurableSet_ball).symm
  rw [hEq, Stein28HaarPolar.integral_haar_polar,
    integral_prod _ (Stein28HaarPolar.integrable_haar_polar μ F hfI)]
  apply integral_congr_ae
  filter_upwards with θ
  rw [Stein28HaarPolar.integral_volumeIoiPow_real _ (fun r => F (r • (θ : E))),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hθ : ‖(θ : E)‖ = 1 := by have h := θ.2; rwa [mem_sphere, dist_zero_right] at h
  have he : (∫ r in Ioi (0 : ℝ), r^(Module.finrank ℝ E-1) * F (r • (θ : E))) =
      ∫ r in Ioi (0 : ℝ), (Iio 1).indicator
        (fun t : ℝ => t^(Module.finrank ℝ E-1) * f (t • (θ : E))) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hnr : ‖r • (θ : E)‖ = r := by
      rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    by_cases hr' : r < 1 <;> simp [F, mem_ball, dist_zero_right, hnr, hr']
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio]

/-- The actual unit-ball bulk distance integral is determined by the
potential at any unit boundary point. Both balls use unnormalized Haar
volume; normalization gives the factor 2d/(2d+1). -/
theorem unit_ball_bulk_boundary_identity {e : E} (he : ‖e‖ = 1) :
    let d := Module.finrank ℝ E
    let m := ∫ x in ball (0 : E) 1, ∫ y in ball (0 : E) 1, ‖x-y‖
    let U := ∫ y in ball (0 : E) 1, ‖e-y‖
    (2 * (d : ℝ) + 1) * m = 2 * (d : ℝ) * volume.real (ball (0 : E) 1) * U := by
  let σ := (volume : Measure E).toSphere
  let d := Module.finrank ℝ E
  let n := d - 1
  let S := sphere (0 : E) 1
  let B := ball (0 : E) 1
  let U := ∫ y in B, ‖e-y‖
  let J : S → S → ℝ := fun θ φ => ∫ r in (0 : ℝ)..1, r^n * ‖r • (θ : E) - (φ : E)‖
  have hn : n + 1 = d := Nat.sub_add_cancel (Nat.one_le_of_lt Module.finrank_pos)
  have hK (x : E) : IntegrableOn (fun y : E => ‖x-y‖) B := by
    exact ((show Continuous (fun y : E => ‖x-y‖) by fun_prop).continuousOn.integrableOn_compact
      (K := closedBall (0 : E) 1) (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall
  have hC : Continuous (fun x : E => ∫ y in B, ‖x-y‖) := by
    have hcc : Continuous (fun x : E => ∫ y in closedBall (0 : E) 1, ‖x-y‖) :=
      continuous_parametric_integral_of_continuous
        (f := fun x y : E => ‖x-y‖) (by unfold Function.uncurry; fun_prop) (isCompact_closedBall (0 : E) 1)
    have heq : B =ᵐ[(volume : Measure E)] closedBall (0 : E) 1 :=
      ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        ((volume : Measure E).addHaar_closedBall_eq_addHaar_ball 0 1).le
        measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
    have hrestr := Measure.restrict_congr_set heq
    change Continuous (fun x : E => ∫ y, ‖x-y‖ ∂volume.restrict B)
    rw [hrestr]
    exact hcc
  have hmI : IntegrableOn (fun x : E => ∫ y in B, ‖x-y‖) B :=
    (hC.continuousOn.integrableOn_compact (K := closedBall (0 : E) 1) (isCompact_closedBall (0 : E) 1)).mono_set
      ball_subset_closedBall
  have hung (φ : S) : (∫ θ : S, J θ φ ∂σ) = U := by
    have hφ : ‖(φ : E)‖ = 1 := by have h := φ.2; rwa [mem_sphere, dist_zero_right] at h
    have hd := Stein28BallRotations.unit_ball_potential_direction_independent hφ he (1 : ℝ)
    simp only [one_smul] at hd
    calc
      (∫ θ : S, J θ φ ∂σ) = ∫ y in B, ‖(φ : E)-y‖ := by
        rw [unit_ball_integral_polar volume _ (hK φ)]
        apply integral_congr_ae
        filter_upwards with θ
        change (∫ r in (0 : ℝ)..1, r^n * ‖r • (θ : E) - (φ : E)‖) = _
        apply intervalIntegral.integral_congr
        intro r hr
        change r^n * ‖r • (θ : E)-(φ : E)‖ = r^n * ‖(φ : E)-r • (θ : E)‖
        rw [norm_sub_rev]
      _ = U := hd
  have hJ : Continuous (Function.uncurry J) := by
    let j : S × S → ℝ → ℝ := fun p r => r^n * ‖r • (p.1 : E) - (p.2 : E)‖
    have hj : Continuous (Function.uncurry j) := by unfold j Function.uncurry; fun_prop
    have hjI := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) hj
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
    convert hjI using 1
    funext p
    change (∫ r in (0 : ℝ)..1, j p r) = _
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have hJi : Integrable (Function.uncurry J) (σ.prod σ) := by
    apply (integrableOn_univ).1
    exact hJ.continuousOn.integrableOn_compact isCompact_univ
  have hJi' : Integrable (fun θ : S => ∫ φ : S, J θ φ ∂σ) σ := hJi.integral_prod_left
  have hJis : Integrable (Function.uncurry (fun θ φ : S => J φ θ)) (σ.prod σ) := hJi.swap
  have hJis' : Integrable (fun θ : S => ∫ φ : S, J φ θ ∂σ) σ := hJis.integral_prod_left
  have hJinner (θ : S) : Integrable (J θ) σ := by
    apply integrableOn_univ.1
    exact (hJ.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_univ
  have hJinner' (θ : S) : Integrable (fun φ : S => J φ θ) σ := by
    apply integrableOn_univ.1
    exact (hJ.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_univ
  have hswap (θ : S) :
      (∫ t in (0 : ℝ)..1, ∫ φ : S, t^n * (∫ s in (0 : ℝ)..1,
        s^n * ‖s • (φ : E) - t • (θ : E)‖) ∂σ) =
      ∫ φ : S, (∫ t in (0 : ℝ)..1, t^n * ∫ s in (0 : ℝ)..1,
        s^n * ‖s • (φ : E) - t • (θ : E)‖) ∂σ := by
    let g : ℝ → S → ℝ := fun t φ => t^n * (∫ s in (0 : ℝ)..1, s^n * ‖s • (φ : E) - t • (θ : E)‖)
    apply intervalIntegral_integral_swap (f := g)
    have hg : Continuous (Function.uncurry g) := by
      let j : ℝ × S → ℝ → ℝ := fun p s => s^n * ‖s • (p.2 : E) - p.1 • (θ : E)‖
      have hj : Continuous (Function.uncurry j) := by unfold j Function.uncurry; fun_prop
      have hjI := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) hj
        (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
      have H : Continuous (fun p : ℝ × S => ∫ s in (0 : ℝ)..1, j p s) := by
        convert hjI using 1
        funext p
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
      exact (continuous_fst.pow n).mul H
    have h0 := hg.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod σ)
      (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set S)))
    have h1 := h0.mono_set (prod_mono Ioc_subset_Icc_self (Subset.rfl))
    rwa [Set.uIoc_of_le zero_le_one, Measure.restrict_prod_eq_prod_univ]
  have Hbulk :
      (∫ x in B, ∫ y in B, ‖x-y‖) =
      ∫ θ : S, ∫ φ : S, (J φ θ + J θ φ) / (2*(n : ℝ)+3) ∂σ ∂σ := by
    rw [unit_ball_integral_polar volume _ hmI]
    apply integral_congr_ae
    filter_upwards with θ
    have H1 : (∫ r in (0 : ℝ)..1, r^n * ∫ y in B, ‖r • (θ : E)-y‖) =
        ∫ t in (0 : ℝ)..1, ∫ φ : S, t^n * (∫ s in (0 : ℝ)..1,
          s^n * ‖s • (φ : E) - t • (θ : E)‖) ∂σ := by
      apply intervalIntegral.integral_congr
      intro r hr
      change r^n * (∫ y in B, ‖r • (θ : E)-y‖) = _
      rw [unit_ball_integral_polar volume _ (hK _)]
      change _ = ∫ φ : S, r^n * (∫ s in (0 : ℝ)..1, s^n * ‖s • (φ : E)-r • (θ : E)‖) ∂σ
      rw [integral_const_mul]
      apply congrArg (fun z : ℝ => r^n * z)
      apply integral_congr_ae
      filter_upwards with φ
      congr 1
      funext s
      change s^n * ‖r • (θ : E)-s • (φ : E)‖ = s^n * ‖s • (φ : E)-r • (θ : E)‖
      rw [norm_sub_rev]
    rw [H1, hswap]
    apply integral_congr_ae
    filter_upwards with φ
    exact Stein28BulkRayPair.square_bulk_boundary_ratio (φ : E) (θ : E) n
  have HS : σ.real univ = (d : ℝ) * volume.real B := by
    rw [Measure.toSphere_real_apply_univ]
  have hJs₁ : (∫ θ : S, ∫ φ : S, J φ θ ∂σ ∂σ) = U * σ.real univ := by
    simp_rw [hung]
    rw [integral_const, smul_eq_mul, mul_comm]
  have hJs₂ : (∫ θ : S, ∫ φ : S, J θ φ ∂σ ∂σ) = U * σ.real univ := by
    rw [integral_integral_swap hJi]
    exact hJs₁
  have HM :
      (∫ x in B, ∫ y in B, ‖x-y‖) = (U * σ.real univ + U * σ.real univ) / (2*(n : ℝ)+3) := by
    rw [Hbulk]
    have hjInt : (∫ θ : S, ∫ φ : S, (J φ θ + J θ φ) / (2*(n : ℝ)+3) ∂σ ∂σ) =
        ((∫ θ : S, ∫ φ : S, J φ θ ∂σ ∂σ) + ∫ θ : S, ∫ φ : S, J θ φ ∂σ ∂σ) /
          (2*(n : ℝ)+3) := by
      have heq (θ : S) : (∫ φ : S, (J φ θ + J θ φ) / (2*(n : ℝ)+3) ∂σ) =
          ((∫ φ : S, J φ θ ∂σ) + ∫ φ : S, J θ φ ∂σ) / (2*(n : ℝ)+3) := by
        rw [integral_div, integral_add (hJinner' θ) (hJinner θ)]
      simp_rw [heq]
      rw [integral_div, integral_add hJis' hJi']
    rw [hjInt, hJs₁, hJs₂]
  change (2 * (d : ℝ) + 1) * (∫ x in B, ∫ y in B, ‖x-y‖) = 2 * (d : ℝ) * volume.real B * U
  rw [HM, HS, ← hn]
  push_cast
  field_simp
  ring

#print axioms unit_ball_integral_polar
#print axioms unit_ball_bulk_boundary_identity

end Stein28BallBulkBoundary

open MeasureTheory Set Metric

namespace Stein28BallMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Unnormalized exact second moment of the Haar unit ball. -/
theorem unit_ball_norm_sq_integral (μ : Measure E) [μ.IsAddHaarMeasure] :
    (∫ x in ball (0 : E) 1, ‖x‖^2 ∂μ) =
      (Module.finrank ℝ E : ℝ) * μ.real (ball 0 1) / ((Module.finrank ℝ E : ℝ) + 2) := by
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have h1 : (∫ x in ball (0 : E) 1, ‖x‖^2 ∂μ) =
      ∫ x, (Iio (1 : ℝ)).indicator (fun y : ℝ => y^2) ‖x‖ ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext x
    by_cases hx : ‖x‖ < 1 <;> simp [hx, mem_ball, dist_zero_right]
  rw [h1, integral_fun_norm_addHaar]
  change d • μ.real (ball 0 1) •
      (∫ y in Ioi (0 : ℝ), y^(d-1) • (Iio (1 : ℝ)).indicator (fun y : ℝ => y^2) y) = _
  have he : (∫ y in Ioi (0 : ℝ),
      y^(d-1) • (Iio (1 : ℝ)).indicator (fun y : ℝ => y^2) y) =
      ∫ y in Ioo (0 : ℝ) 1, y^(d+1) := by
    simp only [smul_eq_mul]
    have hf : (fun y : ℝ => y^(d-1) * (Iio (1 : ℝ)).indicator (fun y : ℝ => y^2) y) =
        (Iio (1 : ℝ)).indicator (fun y : ℝ => y^(d-1) * y^2) := by
      funext y
      exact (indicator_mul_right (Iio (1 : ℝ)) (fun t : ℝ => t^(d-1)) (fun t : ℝ => t^2)).symm
    rw [hf]
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    rw [inter_comm, Ioi_inter_Iio]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change x^(d-1) * x^2 = x^(d+1)
    rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow]
  have hd' : (d : ℝ) + 2 ≠ 0 := by positivity
