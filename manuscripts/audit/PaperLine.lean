import Steinerberger28LineExtended
import Mathlib.Tactic
open MeasureTheory Set DistanceVarianceGini
noncomputable section
namespace PaperLine

theorem quantile_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : MemLp (id : ℝ → ℝ) 2 μ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂μ ∂μ) =
      2 * ∫ u, (2*u-1)*rankQuantile μ u ∂ranks := by
  let q := rankQuantile μ
  have hq : Measurable q := rankQuantile_measurable μ
  have hm : Measure.map q ranks = μ := rankQuantile_pushforward μ
  have hi : Integrable q ranks := by
    have hv : Integrable (id : ℝ → ℝ) (Measure.map q ranks) := by
      rw [hm]; exact h.integrable (by norm_num)
    exact hv.comp_measurable hq
  rw [← gini_rank_identity hi (rankQuantile_mono μ)]
  conv_lhs => rw [← hm]
  have ho : StronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ, |x-y| ∂Measure.map q ranks) :=
    StronglyMeasurable.integral_prod_right (f := fun x y : ℝ ↦ |x-y|)
      ((show Continuous (Function.uncurry (fun x y : ℝ ↦ |x-y|)) by fun_prop).stronglyMeasurable)
  rw [integral_map hq.aemeasurable ho.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with u
  exact integral_map hq.aemeasurable
    ((show Continuous (fun y : ℝ ↦ |q u-y|) by fun_prop).aestronglyMeasurable)

def flat (M R : ℝ) := (Ioc (-R) R).indicator (fun _ : ℝ => M)

theorem moment_bound {M R : ℝ} (hM : 0 < M) (hr : 2*M*R = 1)
    (f : ℝ → ℝ) (hf : Integrable f) (hs : Integrable (fun x => x^2*f x))
    (hm : ∫ x, f x = 1) (hc : ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ M) :
    1/(12*M^2) ≤ ∫ x, x^2*f x ∧
    ((∫ x, x^2*f x) = 1/(12*M^2) ↔ f =ᵐ[volume] flat M R) := by
  have hR : 0 < R := by nlinarith
  have hle : -R ≤ R := by linarith
  have h0 : Integrable (flat M R) :=
    (integrableOn_const (measure_Ioc_lt_top (a := -R) (b := R)).ne).integrable_indicator measurableSet_Ioc
  have he : (fun x => x^2*flat M R x) = (Ioc (-R) R).indicator (fun x => x^2*M) := by
    funext x
    by_cases hx : x ∈ Ioc (-R) R <;> simp [flat,hx]
  have h2 : Integrable (fun x => x^2*flat M R x) := by
    rw [he]
    exact ((show Continuous (fun x : ℝ => x^2*M) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hmass : ∫ x, flat M R x = 1 := by
    rw [flat,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const,smul_eq_mul]
    linarith
  have hv : (∫ x, x^2*flat M R x) = 1/(12*M^2) := by
    rw [he,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_mul_const,integral_pow]
    have hr' : R = 1/(2*M) := by rw [eq_div_iff (by positivity)]; linarith
    rw [hr']
    norm_num
    field_simp
    ring
  let g := fun x => (x^2*f x-x^2*flat M R x)-R^2*(f x-flat M R x)
  have hi : Integrable g := (hs.sub h2).sub ((hf.sub h0).const_mul _)
  have ha : ∀ᵐ x ∂volume, 0 ≤ g x ∧ (g x = 0 → f x = flat M R x) := by
    filter_upwards [hc,show ∀ᵐ x : ℝ ∂volume, x ≠ R from by simp [ae_iff],
      show ∀ᵐ x : ℝ ∂volume, x ≠ -R from by simp [ae_iff]] with x hx h1 h2'
    rw [show g x = (x^2-R^2)*(f x-flat M R x) by unfold g; ring]
    by_cases hx' : x ∈ Ioc (-R) R
    · rw [flat,indicator_of_mem hx']
      have ht : x^2-R^2 < 0 := by
        nlinarith [mul_pos (sub_pos.mpr hx'.1) (sub_pos.mpr (lt_of_le_of_ne hx'.2 h1))]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos ht.le (sub_nonpos.mpr hx.2),
        fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht.ne)⟩
    · rw [flat,indicator_of_notMem hx']
      have ht : 0 < x^2-R^2 := by
        simp only [mem_Ioc,not_and_or,not_lt,not_le] at hx'
        rcases hx' with h | h
        · nlinarith [lt_of_le_of_ne h h2']
        · nlinarith
      exact ⟨mul_nonneg ht.le (sub_nonneg.mpr hx.1),
        fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht.ne')⟩
  have hg : (∫ x, g x) = (∫ x, x^2*f x) - 1/(12*M^2) := by
    unfold g
    rw [integral_sub (f := fun x => x^2*f x-x^2*flat M R x) (g := fun x => R^2*(f x-flat M R x)) (hs.sub h2) ((hf.sub h0).const_mul (R^2)),integral_sub hs h2,
      integral_const_mul,integral_sub hf h0,hm,hmass,hv]
    ring
  have hn : 0 ≤ᵐ[volume] g := ha.mono fun _ hx => hx.1
  refine ⟨sub_nonneg.mp (hg ▸ integral_nonneg_of_ae hn),?_,?_⟩
  · intro h
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (by rw [hg,h,sub_self])
    filter_upwards [hz,ha] with x hx h'
    exact h'.2 hx
  · intro h
    rw [← hv]
    exact integral_congr_ae (h.mono fun x hx => by dsimp; rw [hx])

theorem variance_controls_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : MemLp (id : ℝ → ℝ) 2 μ) (h0 : ∫ x : ℝ, x ∂μ = 0) :
    (2/3)*(∫ x : ℝ, x^2 ∂μ) ≤ lineDistanceVariance μ := by
  let q := rankQuantile μ
  have hq : Measurable q := rankQuantile_measurable μ
  have hm : Measure.map q ranks = μ := rankQuantile_pushforward μ
  have hl : MemLp q 2 ranks := by
    have hv : MemLp (id : ℝ → ℝ) 2 (Measure.map q ranks) := by rw [hm]; exact h
    exact hv.comp_of_map hq.aemeasurable
  have he : (∫ u, q u ∂ranks) = 0 := by
    rw [← hm,integral_map hq.aemeasurable (by fun_prop)] at h0
    exact h0
  have hg := gini_rank q 0 (rankQuantile_mono μ) (by simpa using hl)
  simp only [sub_zero] at hg
  have hp : 0 ≤ (∫ u, (q u)^2 ∂ranks)/3 := div_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have hk := pow_le_pow_left₀ (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _) hg 2
  rw [mul_pow,Real.sq_sqrt hp] at hk
  rw [← hm,rankVariance_map _ hq,integral_map hq.aemeasurable (by fun_prop),
    rankDistanceVariance,integral_pair_sq hl,he]
  linarith

#print axioms variance_controls_moment
#print axioms quantile_identity
#print axioms moment_bound
#print axioms DistanceVarianceGini.gini_real
#print axioms DistanceVarianceGini.lineVariance_cap_interval_rigid
#print axioms DistanceVarianceGini.line_uniform_extendedVariance_sharp_iff
end PaperLine


