/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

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
    simpa [abs_pow, abs_inv] using μ.map_addHaar_smul (r := -1) (by norm_num)⟩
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
