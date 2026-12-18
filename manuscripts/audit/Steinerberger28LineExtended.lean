/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

open MeasureTheory Set

namespace DistanceVarianceGini

noncomputable def ranks : Measure ℝ := volume.restrict (Ioc 0 1)

theorem kernel_sq :
    (∫ u : ℝ, (2*u-1)^2 ∂ranks) = 1/3 := by
  change (∫ u : ℝ in Ioc 0 1, (2*u-1)^2) = 1/3
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  calc
    _ = ∫ u : ℝ in 0..1, 4 * u^2 - 4*u + 1 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((show Continuous _ by fun_prop).intervalIntegrable _ _) ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_sub ((show Continuous _ by fun_prop).intervalIntegrable _ _) ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
      norm_num

theorem gini_rank_kernel (q : ℝ → ℝ) (m : ℝ)
    (hq : MemLp (fun u ↦ q u - m) 2 ranks) :
    2 * (∫ u : ℝ, (2*u-1) * (q u-m) ∂ranks) ≤
      2 * Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
  have hk : MemLp (fun u : ℝ ↦ 2*u-1) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have H := integral_mul_norm_le_Lp_mul_Lq
    (show Real.HolderConjugate (2:ℝ) 2 by exact Real.HolderConjugate.two_two)
    (by simpa using hk) (by simpa using hq)
  have H' : (∫ u : ℝ, ‖2*u-1‖ * ‖q u-m‖ ∂ranks) ≤
      Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
    calc
      _ ≤ _ := H
      _ = _ := by
        simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [kernel_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3)]
        congr 1
        ring
  have hI : Integrable (fun u : ℝ ↦ ‖2*u-1‖ * ‖q u-m‖) ranks := by
    exact hk.norm.integrable_mul hq.norm
  apply mul_le_mul_of_nonneg_left (_ : _ ≤ _) (by norm_num)
  exact (integral_mono_ae (hk.integrable_mul hq) hI (by
      filter_upwards [] with u
      change (2*u-1) * (q u-m) ≤ _
      exact le_trans (le_abs_self _) (by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))).trans H'

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank_kernel
open MeasureTheory Set
namespace DistanceVarianceGini

noncomputable def rankPart (q : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (Iic x).indicator (fun _ ↦ q x) y - (Ici x).indicator (fun _ ↦ q x) y

instance : IsFiniteMeasure ranks := by
  constructor
  simp [ranks, Real.volume_Ioc]

theorem rankPart_inner (q : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ v, rankPart q u v ∂ranks) = (2*u-1) * q u := by
  unfold rankPart
  have Hlo : Iic u ∩ Ioc (0:ℝ) 1 = Ioc 0 u := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor <;> intro h
    · exact ⟨h.2.1,h.1⟩
    · exact ⟨h.2,h.1,h.2.trans hu.2⟩
  have Hhi : Ici u ∩ Ioc (0:ℝ) 1 = Icc u 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor <;> intro h
    · exact ⟨h.1,h.2.2⟩
    · exact ⟨h.1,hu.1.trans_le h.1,h.2⟩
  rw [integral_sub ((integrable_const _).indicator measurableSet_Iic)
     ((integrable_const _).indicator measurableSet_Ici),
     integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ici,
     integral_const, integral_const]
  simp only [ranks, Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Ici, Hlo, Hhi, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Icc,
    ENNReal.toReal_ofReal (le_of_lt hu.1), ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2),
    sub_zero, smul_eq_mul]
  ring

theorem rankPart_integrable {q : ℝ → ℝ} (hq : Integrable q ranks) :
    Integrable (fun xy : ℝ × ℝ ↦ rankPart q xy.1 xy.2) (ranks.prod ranks) := by
  have h₁ : MeasurableSet {xy : ℝ × ℝ | xy.2 ≤ xy.1} :=
    measurableSet_le measurable_snd measurable_fst
  have h₂ : MeasurableSet {xy : ℝ × ℝ | xy.1 ≤ xy.2} :=
    measurableSet_le measurable_fst measurable_snd
  exact (((hq.comp_fst ranks).indicator h₁).sub ((hq.comp_fst ranks).indicator h₂))

theorem gini_rank_identity {q : ℝ → ℝ} (hq : Integrable q ranks)
    (hm : MonotoneOn q (Ioo (0:ℝ) 1)) :
    (∫ u, ∫ v, |q u-q v| ∂ranks ∂ranks) =
        2 * (∫ u, (2*u-1)*q u ∂ranks) := by
  have hp := rankPart_integrable hq
  have hp₂ : Integrable (fun xy : ℝ × ℝ ↦ rankPart q xy.2 xy.1) (ranks.prod ranks) :=
    hp.swap
  have ha : ∀ᵐ x ∂ranks, x ∈ Ioo (0:ℝ) 1 := by
    rw [ranks, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hh : (∫ u, ∫ v, |q u-q v| ∂ranks ∂ranks) =
      ∫ u, ∫ v, (rankPart q u v + rankPart q v u) ∂ranks ∂ranks := by
    apply integral_congr_ae
    filter_upwards [ha] with u hu
    apply integral_congr_ae
    filter_upwards [ha] with v hv
    rcases lt_trichotomy u v with huv | rfl | huv
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm hu hv huv.le))]
      simp [rankPart, Set.indicator, huv.le, not_le.mpr huv]
      ring
    · simp [rankPart]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm hv hu huv.le))]
      simp [rankPart, Set.indicator, huv.le, not_le.mpr huv, sub_eq_add_neg]
  rw [hh]
  have hF := integral_prod _ (hp.add hp₂)
  simp only [Pi.add_apply] at hF
  rw [← hF, integral_add hp hp₂, integral_prod _ hp, integral_prod_symm _ hp₂]
  have he : (∫ u, ∫ v, rankPart q u v ∂ranks ∂ranks) = ∫ u, (2*u-1)*q u ∂ranks := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact rankPart_inner q hu
  rw [he]
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank_identity
namespace DistanceVarianceGini

/-- Sharp one-dimensional Gini bound for an increasing rank representation. -/
theorem gini_rank (q : ℝ → ℝ) (m : ℝ) (hm : MonotoneOn q (Ioo (0:ℝ) 1))
    (hq : MemLp (fun u ↦ q u - m) 2 ranks) :
    (∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks) ≤
      2 * Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
  have hi : Integrable (fun u ↦ q u - m) ranks := hq.integrable (by norm_num)
  have hmono : MonotoneOn (fun u ↦ q u - m) (Ioo (0:ℝ) 1) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hm hx hy hxy) m
  have H := gini_rank_identity hi hmono
  have E : (∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks) =
      ∫ u : ℝ, ∫ v : ℝ, |(q u-m)-(q v-m)| ∂ranks ∂ranks := by
    congr with u
    congr with v
    congr 1
    ring
  exact E.le.trans (H.le.trans (gini_rank_kernel q m hq))

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank
namespace DistanceVarianceGini

/-- The Gini bound for the pushforward of uniform ranks by a monotone quantile. -/
theorem gini_of_rank_pushforward (q : ℝ → ℝ) (μ : Measure ℝ) (m : ℝ)
    (hq : Measurable q) (hm : MonotoneOn q (Ioo (0:ℝ) 1))
    (hmap : Measure.map q ranks = μ)
    (hL : MemLp (fun x : ℝ ↦ x-m) 2 μ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ x : ℝ, (x-m)^2 ∂μ) / 3) := by
  subst μ
  have : IsFiniteMeasure (Measure.map q ranks) := Measure.isFiniteMeasure_map ranks q
  have hL' : MemLp (fun u ↦ q u - m) 2 ranks := hL.comp_of_map hq.aemeasurable
  have Houter : StronglyMeasurable (fun x : ℝ ↦
      ∫ y : ℝ, |x-y| ∂Measure.map q ranks) :=
    StronglyMeasurable.integral_prod_right (f := fun x y : ℝ ↦ |x-y|) ((show Continuous (Function.uncurry (fun x y : ℝ ↦ |x-y|)) by fun_prop).stronglyMeasurable)
  rw [integral_map hq.aemeasurable Houter.aestronglyMeasurable,
      integral_map hq.aemeasurable (show AEStronglyMeasurable (fun x : ℝ ↦ (x-m)^2)
        (Measure.map q ranks) by fun_prop)]
  have E : (∫ u : ℝ, ∫ y : ℝ, |q u-y| ∂Measure.map q ranks ∂ranks) =
      ∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks := by
    apply integral_congr_ae
    filter_upwards [] with u
    exact integral_map hq.aemeasurable
      ((show Continuous (fun y : ℝ ↦ |q u-y|) by fun_prop).aestronglyMeasurable)
  exact E.le.trans (gini_rank q m hm hL')

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_of_rank_pushforward
open Filter ProbabilityTheory
open scoped Topology
namespace DistanceVarianceGini

noncomputable def rankQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

private theorem rank_tail_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ({x : ℝ | u ≤ cdf μ x} : Set ℝ).Nonempty := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)).exists
  exact ⟨x,(show u < cdf μ x from hx).le⟩

private theorem rank_tail_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    BddBelow {x : ℝ | u ≤ cdf μ x} := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)).exists
  refine ⟨x, fun y hy ↦ ?_⟩
  by_contra! h
  exact ((show cdf μ x < u from hx).not_ge (hy.trans ((monotone_cdf μ) h.le)))

theorem rankQuantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    rankQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [rankQuantile, if_pos hu]
  constructor
  · intro h
    have hh : ∀ y ∈ Ioi x, u ≤ cdf μ y := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt (rank_tail_nonempty μ hu) (h.trans_lt hy)
      exact hz.trans ((monotone_cdf μ) hzy.le)
    have hc : ContinuousWithinAt (cdf μ) (Ioi x) x :=
      (cdf μ).right_continuous x |>.mono Ioi_subset_Ici_self
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall hh)
  · intro h
    exact csInf_le (rank_tail_bddBelow μ hu) h

theorem rankQuantile_mono (μ : Measure ℝ) :
    MonotoneOn (rankQuantile μ) (Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  apply (rankQuantile_le_iff μ hu _).2
  exact huv.trans ((rankQuantile_le_iff μ hv _).1 le_rfl)

private theorem rankQuantile_preimage (μ : Measure ℝ) (x : ℝ) :
    rankQuantile μ ⁻¹' Iic x =
      (Ioo 0 1 ∩ Iic (cdf μ x)) ∪ (if 0 ≤ x then (Ioo 0 1)ᶜ else ∅) := by
  ext u
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · simp [hu, rankQuantile_le_iff μ hu x]
  · by_cases hx : 0 ≤ x <;> simp [rankQuantile, hu, hx]

theorem rankQuantile_measurable (μ : Measure ℝ) : Measurable (rankQuantile μ) := by
  refine measurable_of_Iic (fun x ↦ ?_)
  rw [rankQuantile_preimage μ x]
  apply MeasurableSet.union (measurableSet_Ioo.inter measurableSet_Iic)
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

theorem rankQuantile_pushforward (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (rankQuantile μ) ranks = μ := by
  rw [ranks, ← restrict_Ioo_eq_restrict_Ioc]
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by
    simp [Real.volume_Ioo]⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (rankQuantile_measurable μ) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (rankQuantile_measurable μ)),
    ← ofReal_cdf μ x]
  have hs : (rankQuantile μ ⁻¹' Iic x) ∩ Ioo 0 1 =
      Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    constructor
    · intro h
      exact ⟨⟨h.2.1,(rankQuantile_le_iff μ h.2 x).1 h.1⟩,h.2⟩
    · intro h
      exact ⟨(rankQuantile_le_iff μ h.2 x).2 h.1.2,h.2⟩
  rw [hs]
  have he : Ioc 0 (cdf μ x) ∩ Ioo 0 1 = Ioo 0 (cdf μ x) ∪
      (if cdf μ x < 1 ∧ 0 < cdf μ x then {cdf μ x} else ∅) := by
    ext u
    by_cases h : cdf μ x < 1 ∧ 0 < cdf μ x
    · simp only [h, mem_inter_iff, mem_union, mem_Ioo, mem_Ioc]
      constructor
      · intro H
        rcases H.1.2.lt_or_eq with hlt | heq
        · exact Or.inl ⟨H.1.1,hlt⟩
        · exact Or.inr heq
      · rintro (⟨H0,H1⟩ | rfl)
        · exact ⟨⟨H0,H1.le⟩,H0,H1.trans h.1⟩
        · exact ⟨⟨h.2,le_rfl⟩,h.2,h.1⟩
    · simp only [h, if_false, union_empty, mem_inter_iff, mem_Ioo, mem_Ioc]
      constructor
      · intro H
        refine ⟨H.1.1, lt_of_le_of_ne H.1.2 ?_⟩
        rintro rfl
        exact h ⟨H.2.2,H.2.1⟩
      · intro H
        exact ⟨⟨H.1,H.2.le⟩,H.1,H.2.trans_le (cdf_le_one μ x)⟩
  rw [he]
  split_ifs
  · have hd : Disjoint (Ioo (0:ℝ) (cdf μ x)) {cdf μ x} := by
      rw [disjoint_singleton_right]
      simp
    rw [measure_union hd (measurableSet_singleton _), measure_singleton,
      add_zero, Real.volume_Ioo, sub_zero]
  · rw [union_empty, Real.volume_Ioo, sub_zero]

/-- The sharp Gini bound for every real probability measure with finite second moment. -/
theorem gini_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (hL : MemLp (fun x : ℝ ↦ x-m) 2 μ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ x : ℝ, (x-m)^2 ∂μ) / 3) :=
  gini_of_rank_pushforward (rankQuantile μ) μ m (rankQuantile_measurable μ)
    (rankQuantile_mono μ) (rankQuantile_pushforward μ) hL

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_real
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace DistanceVarianceGini

theorem rankQuantile_level_of_continuous (μ : Measure ℝ) (hc : Continuous (cdf μ))
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    cdf μ (rankQuantile μ u) = u := by
  apply le_antisymm _ ((rankQuantile_le_iff μ hu _).1 le_rfl)
  have hlt : ∀ x ∈ Iio (rankQuantile μ u), cdf μ x ≤ u := by
    intro x hx
    exact le_of_lt (lt_of_not_ge (fun h ↦ (not_le_of_gt hx) ((rankQuantile_le_iff μ hu x).2 h)))
  have H : ContinuousWithinAt (cdf μ) (Iio (rankQuantile μ u)) (rankQuantile μ u) :=
    hc.continuousAt.continuousWithinAt
  exact le_of_tendsto H (eventually_nhdsWithin_of_forall hlt)

theorem rankQuantile_gap_of_cdf_lipschitz (μ : Measure ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L (cdf μ)) :
    MonotoneOn (fun u ↦ (L:ℝ) * rankQuantile μ u - u) (Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  have H := hL.dist_le_mul (rankQuantile μ v) (rankQuantile μ u)
  rw [rankQuantile_level_of_continuous μ hL.continuous hv,
      rankQuantile_level_of_continuous μ hL.continuous hu,
      Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv),
      abs_of_nonneg (sub_nonneg.mpr (rankQuantile_mono μ hu hv huv))] at H
  linarith


theorem lipschitz_cdf_of_cap (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℝ≥0)
    (hcap : μ ≤ (L : ℝ≥0∞) • volume) : LipschitzWith L (cdf μ) := by
  have main : ∀ x y : ℝ, x ≤ y →
      cdf μ y - cdf μ x ≤ (L:ℝ) * (y-x) := by
    intro x y hxy
    have h := hcap (Ioc x y)
    rw [← measure_cdf μ, StieltjesFunction.measure_Ioc] at h
    rw [Measure.smul_apply, Real.volume_Ioc, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hxy))).1 h
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (monotone_cdf μ h)), abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using main x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact main y x h

end DistanceVarianceGini
#print axioms DistanceVarianceGini.rankQuantile_gap_of_cdf_lipschitz
#print axioms DistanceVarianceGini.lipschitz_cdf_of_cap
namespace DistanceVarianceGini

instance : IsProbabilityMeasure ranks := by
  constructor
  simp [ranks,Real.volume_Ioc]

theorem rank_integral_center : (∫ u : ℝ, u-1/2 ∂ranks)=0 := by
  change (∫ u : ℝ in Ioc 0 1, u-1/2)=0
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ ↦ x) from continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
  norm_num

theorem rank_integral_center_sq : (∫ u : ℝ, (u-1/2)^2 ∂ranks)=1/12 := by
  have e : (fun u : ℝ ↦ (u-1/2)^2) = fun u ↦ (1/4) * (2*u-1)^2 := by
    funext u
    ring
  rw [e,integral_const_mul,kernel_sq]
  norm_num

theorem integral_pair_sq {q : ℝ → ℝ} (h : MemLp q 2 ranks) :
    (∫ u, ∫ v, (q u-q v)^2 ∂ranks ∂ranks) =
      2*(∫ u, (q u)^2 ∂ranks)-2*(∫ u, q u ∂ranks)^2 := by
  have hq : Integrable q ranks := h.integrable (by norm_num)
  have hsq : Integrable (fun u ↦ (q u)^2) ranks :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  have hinner (u : ℝ) :
      (∫ v, (q u-q v)^2 ∂ranks) =
      (q u)^2 + (∫ v, (q v)^2 ∂ranks) - (2*q u)*(∫ v, q v ∂ranks) := by
    have he : (fun v ↦ (q u-q v)^2) = fun v ↦ (q u)^2+(q v)^2-(2*q u)*q v := by
      funext v
      ring
    have hplus : Integrable (fun v ↦ (q u)^2 + (q v)^2) ranks := by
      change Integrable ((fun _ : ℝ ↦ (q u)^2) + fun v ↦ (q v)^2) ranks
      exact (integrable_const ((q u)^2)).add hsq
    rw [he, integral_sub hplus (hq.const_mul (2*q u)),
      integral_add (integrable_const ((q u)^2)) hsq,integral_const_mul]
    simp
  simp_rw [hinner]
  have he : (fun v ↦ (q v)^2 + (∫ u, (q u)^2 ∂ranks) - 2*q v*(∫ u, q u ∂ranks)) =
      fun v ↦ (q v)^2 + (∫ u, (q u)^2 ∂ranks) - (2*(∫ u, q u ∂ranks))*q v := by
    funext v
    ring
  have hplus : Integrable (fun v ↦ (q v)^2 + (∫ u, (q u)^2 ∂ranks)) ranks := by
    change Integrable ((fun v ↦ (q v)^2) + fun _ : ℝ ↦ (∫ u, (q u)^2 ∂ranks)) ranks
    exact hsq.add (integrable_const (∫ u, (q u)^2 ∂ranks))
  rw [he, integral_sub hplus (hq.const_mul _),
    integral_add hsq (integrable_const _),integral_const_mul]
  simp
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.integral_pair_sq
namespace DistanceVarianceGini

noncomputable def rankDistanceVariance (q : ℝ → ℝ) : ℝ :=
  (∫ u, ∫ v, (q u-q v)^2 ∂ranks ∂ranks) -
    (∫ u, ∫ v, |q u-q v| ∂ranks ∂ranks)^2

theorem rankVariance_quantitative {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg : MemLp g 2 ranks) (hgm : ∫ u, g u ∂ranks = 0)
    (hmono : MonotoneOn g (Ioo (0:ℝ) 1)) :
    a^2/18 + (2*a/3)*(∫ u, (2*u-1)*g u ∂ranks) + (2/3)*(∫ u, (g u)^2 ∂ranks) ≤
      rankDistanceVariance (fun u ↦ a*(u-1/2)+g u) := by
  let q : ℝ → ℝ := fun u ↦ a*(u-1/2)+g u
  let W := ∫ u, (2*u-1)*g u ∂ranks
  let V := ∫ u, (g u)^2 ∂ranks
  have hp : MemLp (fun u : ℝ ↦ u-1/2) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hpa : MemLp (fun u : ℝ ↦ a*(u-1/2)) 2 ranks := hp.const_mul a
  have hq : MemLp q 2 ranks := hpa.add hg
  have hgi : Integrable g ranks := hg.integrable (by norm_num)
  have hqi : Integrable q ranks := hq.integrable (by norm_num)
  have hqm : ∫ u, q u ∂ranks = 0 := by
    change (∫ u, (fun x : ℝ ↦ a*(x-1/2)) u + g u ∂ranks) = _
    rw [integral_add (hpa.integrable (by norm_num)) hgi,integral_const_mul,rank_integral_center,hgm]
    ring
  have hqmono : MonotoneOn q (Ioo (0:ℝ) 1) := by
    intro x hx y hy hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) ha)
      (hmono hx hy hxy)
  have hk : MemLp (fun u : ℝ ↦ 2*u-1) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hW : 0 ≤ W := by
    have hn : 0 ≤ ∫ u, ∫ v, |g u-g v| ∂ranks ∂ranks :=
      integral_nonneg (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    rw [gini_rank_identity hgi hmono] at hn
    dsimp [W]
    linarith
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hWV : W^2 ≤ V/3 := by
    have H := gini_rank_kernel g 0 (by simpa using hg)
    simp only [sub_zero] at H
    have ht : W ≤ Real.sqrt (V/3) := by dsimp [W,V]; linarith
    nlinarith [sq_le_sq₀ hW (Real.sqrt_nonneg _)|>.2 ht,
      Real.sq_sqrt (show 0 ≤ V/3 by positivity)]
  have hgs : Integrable (fun u ↦ (g u)^2) ranks :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hps : Integrable (fun u : ℝ ↦ (u-1/2)^2) ranks :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).1 hp
  have hki : Integrable (fun u ↦ (2*u-1)*g u) ranks := by
    exact hk.integrable_mul hg
  have hqs : (∫ u,(q u)^2 ∂ranks) = a^2/12 + a*W+V := by
    have he : (fun u ↦ (q u)^2) =
        fun u ↦ a^2 * (u-1/2)^2 + a*((2*u-1)*g u) + (g u)^2 := by
      funext u
      dsimp [q]
      ring
    have hplus : Integrable (fun u ↦ a^2*(u-1/2)^2 + a*((2*u-1)*g u)) ranks := by
      change Integrable ((fun u : ℝ ↦ a^2*(u-1/2)^2) + fun u ↦ a*((2*u-1)*g u)) ranks
      exact (hps.const_mul (a^2)).add (hki.const_mul a)
    rw [he,integral_add hplus hgs,
      integral_add (hps.const_mul _) (hki.const_mul _),
      integral_const_mul,integral_const_mul,rank_integral_center_sq]
    dsimp [W,V]
    ring
  have hqW : (∫ u,(2*u-1)*q u ∂ranks) = a/6 + W := by
    have he : (fun u ↦ (2*u-1)*q u) = fun u ↦ (2*a)*(u-1/2)^2 + (2*u-1)*g u := by
      funext u
      dsimp [q]
      ring
    rw [he,integral_add (hps.const_mul _) hki,
      integral_const_mul,rank_integral_center_sq]
    dsimp [W]
    ring
  change a^2/18 + (2*a/3)*W + (2/3)*V ≤ rankDistanceVariance q
  unfold rankDistanceVariance
  rw [integral_pair_sq hq, hqm, hqs, gini_rank_identity hqi hqmono, hqW]
  nlinarith

end DistanceVarianceGini
#print axioms DistanceVarianceGini.rankVariance_quantitative
namespace DistanceVarianceGini

noncomputable def lineDistanceVariance (μ : Measure ℝ) : ℝ :=
  (∫ x, ∫ y, (x-y)^2 ∂μ ∂μ) - (∫ x, ∫ y, |x-y| ∂μ ∂μ)^2

theorem rankVariance_map (q : ℝ → ℝ) (hm : Measurable q) :
    lineDistanceVariance (Measure.map q ranks) = rankDistanceVariance q := by
  have hmap (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
      (∫ x, ∫ y, f x y ∂Measure.map q ranks ∂Measure.map q ranks) =
        ∫ u, ∫ v, f (q u) (q v) ∂ranks ∂ranks := by
    have h : StronglyMeasurable (fun x ↦ ∫ y, f x y ∂Measure.map q ranks) :=
      StronglyMeasurable.integral_prod_right (f := f) hf.stronglyMeasurable
    rw [integral_map hm.aemeasurable h.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with u
    exact integral_map hm.aemeasurable
      ((hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  unfold lineDistanceVariance rankDistanceVariance
  rw [hmap (fun x y ↦ (x-y)^2) (by fun_prop), hmap (fun x y ↦ |x-y|) (by fun_prop)]

theorem rankVariance_sub_const (q : ℝ → ℝ) (m : ℝ) :
    rankDistanceVariance (fun x ↦ q x-m) = rankDistanceVariance q := by
  have h (x y : ℝ) : q x-m-(q y-m) = q x-q y := by ring
  simp only [rankDistanceVariance,h]

theorem lineVariance_cap_lower_and_rigid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ≥0) (hL : 0 < L) (hcap : μ ≤ (L:ℝ≥0∞) • volume)
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    let a := (L:ℝ)⁻¹
    a^2/18 ≤ lineDistanceVariance μ ∧
    (lineDistanceVariance μ = a^2/18 → ∃ m : ℝ,
      μ = Measure.map (fun u ↦ a*(u-1/2)+m) ranks) := by
  let a : ℝ := (L:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (show 0 < (L:ℝ) from hL)
  let q := rankQuantile μ
  have hm : Measurable q := rankQuantile_measurable μ
  have hmu : Measure.map q ranks = μ := rankQuantile_pushforward μ
  have hq : MemLp q 2 ranks := by
    have h := h2
    rw [← hmu] at h
    exact h.comp_of_map hm.aemeasurable
  let m := ∫ u, q u ∂ranks
  let g : ℝ → ℝ := fun u ↦ q u-m-a*(u-1/2)
  have hp : MemLp (fun u : ℝ ↦ u-1/2) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hpa : MemLp (fun u : ℝ ↦ a*(u-1/2)) 2 ranks := hp.const_mul a
  have hcenter : MemLp (fun u ↦ q u - m) 2 ranks := hq.sub (memLp_const m)
  have hg : MemLp g 2 ranks := hcenter.sub hpa
  have hgm : ∫ u, g u ∂ranks = 0 := by
    change (∫ u, (fun x ↦ q x-m) u-(fun x : ℝ ↦ a*(x-1/2)) u ∂ranks) = _
    rw [integral_sub (hcenter.integrable (by norm_num)) (hpa.integrable (by norm_num)),
      integral_const_mul,rank_integral_center,
      integral_sub (hq.integrable (by norm_num)) (integrable_const m)]
    simp [m]
  have hgm' : MonotoneOn g (Ioo (0:ℝ) 1) := by
    intro u hu v hv huv
    have h := rankQuantile_gap_of_cdf_lipschitz μ (lipschitz_cdf_of_cap μ L hcap) hu hv huv
    change (L:ℝ)*q u-u ≤ (L:ℝ)*q v-v at h
    have hae : a*(L:ℝ)=1 := inv_mul_cancel₀ (by positivity)
    have H := mul_le_mul_of_nonneg_left h ha.le
    dsimp [g]
    nlinarith [show a*((L:ℝ)*q u) = q u by rw [← mul_assoc,hae,one_mul],
      show a*((L:ℝ)*q v) = q v by rw [← mul_assoc,hae,one_mul]]
  have hv := rankVariance_quantitative ha.le hg hgm hgm'
  have he : (fun u : ℝ ↦ a*(u-1/2)+g u) = fun u ↦ q u-m := by
    funext u
    dsimp [g]
    ring
  rw [he,rankVariance_sub_const,← rankVariance_map q hm,hmu] at hv
  have hW : 0 ≤ ∫ u, (2*u-1)*g u ∂ranks := by
    have hn : 0 ≤ ∫ u, ∫ v, |g u-g v| ∂ranks ∂ranks :=
      integral_nonneg (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    rw [gini_rank_identity (hg.integrable (by norm_num)) hgm'] at hn
    linarith
  have hV : 0 ≤ ∫ u, (g u)^2 ∂ranks := integral_nonneg fun _ ↦ sq_nonneg _
  have hW' := mul_nonneg (show 0 ≤ 2*a/3 by positivity) hW
  refine ⟨by linarith, fun h => ⟨m, ?_⟩⟩
  have h0 : ∫ u, (g u)^2 ∂ranks = 0 := by linarith
  have hg2 : Integrable (fun u ↦ (g u)^2) ranks :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have heq := (integral_eq_zero_iff_of_nonneg (fun u ↦ sq_nonneg (g u)) hg2).1 h0
  rw [← hmu]
  apply Measure.map_congr
  filter_upwards [heq] with u hu
  change (g u)^2=0 at hu
  dsimp [g] at hu
  nlinarith

end DistanceVarianceGini
#print axioms DistanceVarianceGini.lineVariance_cap_lower_and_rigid
namespace DistanceVarianceGini

theorem map_rankAffine {a b : ℝ} (ha : 0 < a) :
    Measure.map (fun u ↦ a*u+b) ranks = ENNReal.ofReal a⁻¹ • volume.restrict (Ioc b (b+a)) := by
  let f : ℝ → ℝ := fun u ↦ a*u+b
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hvol : Measure.map f volume = ENNReal.ofReal a⁻¹ • volume := by
    change Measure.map ((fun x : ℝ ↦ x+b) ∘ (fun x : ℝ ↦ a*x)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left ha.ne',
      abs_of_pos (inv_pos.mpr ha),Measure.map_smul,map_add_right_eq_self]
  have hpre : f ⁻¹' Ioc b (b+a) = Ioc 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioc,f]
    constructor
    · intro h
      refine ⟨pos_of_mul_pos_left (by linarith [h.1]) ha.le,le_of_not_gt ?_⟩
      intro hx
      nlinarith [mul_pos ha (sub_pos.mpr hx),h.2]
    · intro h
      have H := mul_le_mul_of_nonneg_left h.2 ha.le
      exact ⟨by nlinarith [mul_pos ha h.1], by simpa [add_comm, add_left_comm,add_assoc] using add_le_add_right H b⟩
  ext T hT
  rw [Measure.map_apply hf hT, ranks, Measure.restrict_apply (hf hT),
    Measure.smul_apply, Measure.restrict_apply hT, ← Measure.smul_apply,
    ← hvol, Measure.map_apply hf (hT.inter measurableSet_Ioc),
    preimage_inter,hpre]

theorem lineVariance_cap_interval_rigid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ≥0) (hL : 0 < L) (hcap : μ ≤ (L:ℝ≥0∞) • volume)
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    let a := (L:ℝ)⁻¹
    a^2/18 ≤ lineDistanceVariance μ ∧
    (lineDistanceVariance μ = a^2/18 → ∃ b : ℝ,
      μ = (L:ℝ≥0∞) • volume.restrict (Ioc b (b+a))) := by
  let a : ℝ := (L:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (show 0 < (L:ℝ) from hL)
  obtain ⟨h,hr⟩ := lineVariance_cap_lower_and_rigid μ L hL hcap h2
  refine ⟨h,fun he ↦ ?_⟩
  obtain ⟨m, hm⟩ := hr he
  use m-a/2
  have hf : (fun u : ℝ ↦ a*(u-1/2)+m) = fun u ↦ a*u+(m-a/2) := by
    funext u
    ring
  rw [hm, hf, map_rankAffine ha]
  simp [a]

theorem lineVariance_rankInterval (a b : ℝ) (ha : 0 < a) :
    lineDistanceVariance (Measure.map (fun u ↦ a*u+b) ranks) = a^2/18 := by
  have hm : Measurable (fun u ↦ a*u+b) := by fun_prop
  rw [rankVariance_map _ hm]
  have hf : (fun u : ℝ ↦ a*u+b) =
      fun u ↦ a*(u-1/2)-(-b-a/2) := by
    funext u
    ring
  rw [hf,rankVariance_sub_const]
  have hp : MemLp (fun u : ℝ ↦ u-1/2) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hpa : MemLp (fun u : ℝ ↦ a*(u-1/2)) 2 ranks := hp.const_mul a
  have hqm : (∫ u : ℝ, a*(u-1/2) ∂ranks)=0 := by
    rw [integral_const_mul,rank_integral_center]
    ring
  have hsq : (∫ u : ℝ, (a*(u-1/2))^2 ∂ranks)=a^2/12 := by
    simp_rw [mul_pow]
    rw [integral_const_mul,rank_integral_center_sq]
    ring
  have hW : (∫ u : ℝ, (2*u-1)*(a*(u-1/2)) ∂ranks)=a/6 := by
    have h : (fun u : ℝ ↦ (2*u-1)*(a*(u-1/2))) = fun u ↦ (2*a)*(u-1/2)^2 := by
      funext u
      ring
    rw [h,integral_const_mul,rank_integral_center_sq]
    ring
  have hmo : MonotoneOn (fun u : ℝ ↦ a*(u-1/2)) (Ioo (0:ℝ) 1) := by
    intro x _ y _ h
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) ha.le
  unfold rankDistanceVariance
  rw [integral_pair_sq hpa,hqm,hsq,gini_rank_identity (hpa.integrable (by norm_num)) hmo,hW]
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.lineVariance_cap_interval_rigid
#print axioms DistanceVarianceGini.lineVariance_rankInterval
namespace DistanceVarianceGini

noncomputable def uniformLine (v : ℝ) (S : Set ℝ) : Measure ℝ :=
  ENNReal.ofReal v⁻¹ • volume.restrict S

theorem line_uniform_interval {v : ℝ} (hv : 0 < v) (b : ℝ) :
    lineDistanceVariance (uniformLine v (Ioc b (b+v))) = v^2/18 := by
  unfold uniformLine
  rw [← map_rankAffine hv]
  exact lineVariance_rankInterval v b hv

theorem line_uniform_sharp {v : ℝ} (hv : 0 < v) {S : Set ℝ}
    (hS : MeasurableSet S) (hvol : volume S = ENNReal.ofReal v)
    (h2 : MemLp (id : ℝ → ℝ) 2 (uniformLine v S)) :
    v^2/18 ≤ lineDistanceVariance (uniformLine v S) ∧
    (lineDistanceVariance (uniformLine v S)=v^2/18 →
      ∃ b : ℝ, S =ᵐ[(volume : Measure ℝ)] Ioc b (b+v)) := by
  let L : ℝ≥0 := ⟨v⁻¹, (inv_pos.mpr hv).le⟩
  have hL : 0 < L := inv_pos.mpr hv
  have hcoe : (L:ℝ≥0∞) = ENNReal.ofReal v⁻¹ :=
    (ENNReal.ofReal_coe_nnreal (p := L)).symm
  have ha : ((L:ℝ)⁻¹)=v := inv_inv v
  let μ := uniformLine v S
  let : IsProbabilityMeasure μ := ⟨by
    change ((ENNReal.ofReal v⁻¹) • volume.restrict S) univ = 1
    rw [Measure.smul_apply,Measure.restrict_apply_univ,hvol,smul_eq_mul, ← ENNReal.ofReal_mul (inv_pos.mpr hv).le,
      inv_mul_cancel₀ hv.ne', ENNReal.ofReal_one]⟩
  have hcap : μ ≤ (L:ℝ≥0∞) • volume := by
    rw [hcoe]
    apply Measure.le_iff'.2
    intro T
    change (ENNReal.ofReal v⁻¹ • volume.restrict S) T ≤ (ENNReal.ofReal v⁻¹ • volume) T
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.mul_le_mul_iff_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hv))) ENNReal.ofReal_ne_top).2
      ((Measure.restrict_le_self : (volume : Measure ℝ).restrict S ≤ volume) T)
  have h := lineVariance_cap_interval_rigid μ L hL hcap h2
  dsimp only at h
  rw [ha,hcoe] at h
  refine ⟨h.1,fun he ↦ ?_⟩
  obtain ⟨b,hb⟩ := h.2 he
  let I : Set ℝ := Ioc b (b+v)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hc₀ : ENNReal.ofReal v⁻¹ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hv))
  have hn₁ : volume (S \ I) = 0 := by
    have H := congrArg (fun ν : Measure ℝ ↦ ν (S \ I)) hb
    change (ENNReal.ofReal v⁻¹ • volume.restrict S) (S \ I) =
      (ENNReal.ofReal v⁻¹ • volume.restrict I) (S \ I) at H
    rw [Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply (hS.diff hI),
      Measure.restrict_apply (hS.diff hI),inter_eq_left.mpr sdiff_subset,
      show (S \ I) ∩ I = ∅ by ext x; simp,
      measure_empty] at H
    simp only [smul_eq_mul,mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left hc₀
  have hn₂ : volume (I \ S) = 0 := by
    have H := congrArg (fun ν : Measure ℝ ↦ ν (I \ S)) hb.symm
    change (ENNReal.ofReal v⁻¹ • volume.restrict I) (I \ S) =
      (ENNReal.ofReal v⁻¹ • volume.restrict S) (I \ S) at H
    rw [Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply (hI.diff hS),
      Measure.restrict_apply (hI.diff hS),inter_eq_left.mpr sdiff_subset,
      show (I \ S) ∩ S = ∅ by ext x; simp,
      measure_empty] at H
    simp only [smul_eq_mul,mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left hc₀
  refine ⟨b, ?_⟩
  have ha₁ : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S \ I := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hn₁
  have ha₂ : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ I \ S := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hn₂
  filter_upwards [ha₁,ha₂] with x hx₁ hx₂
  change (x ∈ S) = (x ∈ I)
  simp only [Set.mem_sdiff,not_and,not_not] at hx₁ hx₂
  exact propext ⟨hx₁,hx₂⟩

end DistanceVarianceGini
#print axioms DistanceVarianceGini.line_uniform_interval
#print axioms DistanceVarianceGini.line_uniform_sharp
namespace DistanceVarianceGini

theorem line_pair_second_imp_memLp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Integrable (fun z : ℝ × ℝ ↦ (z.1-z.2)^2) (μ.prod μ)) :
    MemLp (id : ℝ → ℝ) 2 μ := by
  obtain ⟨y,hy⟩ := h.prod_left_ae.exists
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  refine ((hy.const_mul 2).add (integrable_const (2*y^2))).mono'
    (by fun_prop) ?_
  filter_upwards with x
  change ‖(x^2 : ℝ)‖ ≤ 2*(x-y)^2+2*y^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (x-2*y)]

theorem line_uniform_sharp_of_pair_second {v : ℝ} (hv : 0 < v) {S : Set ℝ}
    (hS : MeasurableSet S) (hvol : volume S = ENNReal.ofReal v)
    (h2 : Integrable (fun z : ℝ × ℝ ↦ (z.1-z.2)^2)
      ((uniformLine v S).prod (uniformLine v S))) :
    v^2/18 ≤ lineDistanceVariance (uniformLine v S) ∧
    (lineDistanceVariance (uniformLine v S)=v^2/18 →
      ∃ b : ℝ, S =ᵐ[(volume : Measure ℝ)] Ioc b (b+v)) := by
  let : IsProbabilityMeasure (uniformLine v S) := ⟨by
    unfold uniformLine
    rw [Measure.smul_apply,Measure.restrict_apply_univ,hvol,smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_pos.mpr hv).le, inv_mul_cancel₀ hv.ne',ENNReal.ofReal_one]⟩
  exact line_uniform_sharp hv hS hvol (line_pair_second_imp_memLp _ h2)

end DistanceVarianceGini
#print axioms DistanceVarianceGini.line_uniform_sharp_of_pair_second

namespace DistanceVarianceGini

theorem line_uniform_interval_memLp (v b : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (uniformLine v (Ioc b (b+v))) := by
  unfold uniformLine
  apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  exact Continuous.integrableOn_Ioc (by fun_prop)

theorem line_fixedVolume_minimum_and_all_optima {v : ℝ} (hv : 0 < v) :
    (∀ b : ℝ,
      volume (Ioc b (b+v)) = ENNReal.ofReal v ∧
      MemLp (id : ℝ → ℝ) 2 (uniformLine v (Ioc b (b+v))) ∧
      lineDistanceVariance (uniformLine v (Ioc b (b+v))) = v^2/18) ∧
    (∀ S : Set ℝ, MeasurableSet S → volume S = ENNReal.ofReal v →
      MemLp (id : ℝ → ℝ) 2 (uniformLine v S) →
      v^2/18 ≤ lineDistanceVariance (uniformLine v S) ∧
      (lineDistanceVariance (uniformLine v S)=v^2/18 →
        ∃ b : ℝ, S =ᵐ[(volume : Measure ℝ)] Ioc b (b+v))) := by
  refine ⟨fun b ↦ ⟨?_, line_uniform_interval_memLp v b, line_uniform_interval hv b⟩,
    fun S hS hvol h2 ↦ line_uniform_sharp hv hS hvol h2⟩
  rw [Real.volume_Ioc]
  congr 1
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.line_fixedVolume_minimum_and_all_optima


namespace DistanceVarianceGini

noncomputable def lineDistance (z : ℝ × ℝ) : ℝ := |z.1-z.2|

theorem lineDistance_memLp_of_coordinate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : MemLp (id : ℝ → ℝ) 2 μ) : MemLp lineDistance 2 (μ.prod μ) :=
  ((h.comp_fst μ).sub (h.comp_snd μ)).abs

theorem mathlib_variance_eq_lineDistanceVariance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : MemLp lineDistance 2 (μ.prod μ)) :
    ProbabilityTheory.variance lineDistance (μ.prod μ) = lineDistanceVariance μ := by
  rw [ProbabilityTheory.variance_eq_sub h]
  change (∫ z, (lineDistance z)^2 ∂μ.prod μ) -
    (∫ z, lineDistance z ∂μ.prod μ)^2 = _
  have hsq := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  rw [integral_prod _ hsq,integral_prod _ (h.integrable (by norm_num))]
  simp [lineDistanceVariance,lineDistance,sq_abs]

theorem uniformLine_isProbabilityMeasure {v : ℝ} (hv : 0 < v) {S : Set ℝ}
    (hvol : volume S = ENNReal.ofReal v) : IsProbabilityMeasure (uniformLine v S) := by
  constructor
  unfold uniformLine
  rw [Measure.smul_apply,Measure.restrict_apply_univ,hvol,smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_pos.mpr hv).le, inv_mul_cancel₀ hv.ne',ENNReal.ofReal_one]

theorem line_uniform_extendedVariance_sharp_iff {v : ℝ} (hv : 0 < v) {S : Set ℝ}
    (hS : MeasurableSet S) (hvol : volume S = ENNReal.ofReal v) :
    let e := ProbabilityTheory.evariance lineDistance ((uniformLine v S).prod (uniformLine v S))
    ENNReal.ofReal (v^2/18) ≤ e ∧
    (e = ENNReal.ofReal (v^2/18) ↔ ∃ b : ℝ, S =ᵐ[(volume : Measure ℝ)] Ioc b (b+v)) := by
  let μ := uniformLine v S
  let : IsProbabilityMeasure μ := uniformLine_isProbabilityMeasure hv hvol
  have hm : AEStronglyMeasurable lineDistance (μ.prod μ) := by unfold lineDistance; fun_prop
  have ha : 0 ≤ v^2/18 := by positivity
  have heq (b : ℝ) (hb : S =ᵐ[(volume : Measure ℝ)] Ioc b (b+v)) :
      ProbabilityTheory.evariance lineDistance (μ.prod μ) = ENNReal.ofReal (v^2/18) := by
    have hμ : μ = uniformLine v (Ioc b (b+v)) := by
      unfold μ uniformLine
      rw [Measure.restrict_congr_set hb]
    have hi : MemLp lineDistance 2 (μ.prod μ) := by
      apply lineDistance_memLp_of_coordinate
      rw [hμ]
      exact line_uniform_interval_memLp v b
    rw [← hi.ofReal_variance_eq,mathlib_variance_eq_lineDistanceVariance hi,hμ,line_uniform_interval hv b]
  change ENNReal.ofReal (v^2/18) ≤ ProbabilityTheory.evariance lineDistance (μ.prod μ) ∧
    (ProbabilityTheory.evariance lineDistance (μ.prod μ) = ENNReal.ofReal (v^2/18) ↔ _)
  refine ⟨?_,⟨?_,fun ⟨b,hb⟩ ↦ heq b hb⟩⟩
  · by_cases h : MemLp lineDistance 2 (μ.prod μ)
    · have h2 : Integrable (fun z : ℝ × ℝ ↦ (z.1-z.2)^2) (μ.prod μ) := by
        simpa only [lineDistance,sq_abs] using (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
      have H := line_uniform_sharp_of_pair_second hv hS hvol h2
      rw [← h.ofReal_variance_eq,mathlib_variance_eq_lineDistanceVariance h]
      exact ENNReal.ofReal_le_ofReal H.1
    · rw [ProbabilityTheory.evariance_eq_top hm h]
      exact le_top
  · intro he
    have h : MemLp lineDistance 2 (μ.prod μ) :=
      (ProbabilityTheory.evariance_lt_top_iff_memLp hm).1 (he ▸ ENNReal.ofReal_lt_top)
    have h2 : Integrable (fun z : ℝ × ℝ ↦ (z.1-z.2)^2) (μ.prod μ) := by
      simpa only [lineDistance,sq_abs] using (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
    have H := line_uniform_sharp_of_pair_second hv hS hvol h2
    rw [← h.ofReal_variance_eq,mathlib_variance_eq_lineDistanceVariance h] at he
    exact H.2 ((ENNReal.ofReal_eq_ofReal_iff (ha.trans H.1) ha).1 he)

end DistanceVarianceGini
#print axioms DistanceVarianceGini.line_uniform_extendedVariance_sharp_iff
