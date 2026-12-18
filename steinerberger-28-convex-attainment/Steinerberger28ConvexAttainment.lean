import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Convex.Body
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Module
import Mathlib.Probability.Moments.Variance
/- SPDX-License-Identifier: MIT -/

open scoped Pointwise
open Set Filter MeasureTheory MeasureTheory.Measure

namespace Stein28ConvexRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

noncomputable def secondIntegral (K : Set E) : ℝ := ∫ y in K, ‖y‖ ^ 2 ∂μ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem int_translate {s : Set E} (f : E → ℝ) (z : E) :
    (∫ y in s, f (y+z) ∂μ) = ∫ y in (fun y => y+z) '' s, f y ∂μ := by
  let e := (Homeomorph.addRight z : E ≃ₜ E).toMeasurableEquiv
  have hp : MeasurePreserving e μ μ := ⟨e.measurable,map_add_right_eq_self μ z⟩
  exact (hp.setIntegral_image_emb e.measurableEmbedding f s).symm

theorem contraction_second_moment {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hc : (∫ y in K, y ∂μ)=0) {x : E} (hx : x ∈ K)
    {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    r ^ (Module.finrank ℝ E) *
      (r^2 * secondIntegral μ K + (1-r)^2 * ‖x‖^2 * μ.real K) ≤
      secondIntegral μ K := by
  let z := (1-r) • x
  let S := (fun y : E => y+z) '' (r • K)
  have hS : S ⊆ K := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hw
    exact hconv hy hx hr.le (sub_nonneg.mpr hr1) (by ring)
  have hid : IntegrableOn (fun y : E => y) K μ :=
    (continuous_id.continuousOn).integrableOn_compact hK
  have hsq : IntegrableOn (fun y : E => ‖y‖^2) K μ :=
    ((continuous_norm.pow 2).continuousOn).integrableOn_compact hK
  have hi : (∫ y in K, inner ℝ x y ∂μ) = 0 := by
    rw [integral_inner hid x,hc,inner_zero_right]
  have hv : (∫ y in K, ‖r • y+z‖^2 ∂μ) =
      r^2 * secondIntegral μ K + (1-r)^2*‖x‖^2*μ.real K := by
    have hfun (y : E) : ‖r • y + z‖^2 =
        r^2*‖y‖^2 + (2*r*(1-r))*inner ℝ x y + ((1-r)^2*‖x‖^2) := by
      rw [norm_add_sq_real]
      simp only [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le,
        abs_of_nonneg (sub_nonneg.mpr hr1), inner_smul_left, inner_smul_right,
        conj_trivial, mul_pow]
      rw [real_inner_comm y x]
      ring
    have hin : IntegrableOn (fun y => inner ℝ x y) K μ := hid.const_inner x
    have hconst : IntegrableOn (fun _ : E => (1-r)^2*‖x‖^2) K μ :=
      integrableOn_const (hK.measure_lt_top.ne)
    simp_rw [hfun]
    have hsum1 := integral_add ((hsq.const_mul (r^2)).add
      (hin.const_mul (2*r*(1-r)))) hconst
    have hsum2 := integral_add (hsq.const_mul (r^2)) (hin.const_mul (2*r*(1-r)))
    simp only [Pi.add_apply] at hsum1 hsum2
    rw [hsum1,hsum2,integral_const_mul,integral_const_mul,hi,mul_zero,add_zero,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    unfold secondIntegral
    ring
  have hAffine : (∫ y in K, ‖r • y+z‖^2 ∂μ) =
      (r ^ Module.finrank ℝ E)⁻¹ * secondIntegral μ S := by
    have h := Measure.setIntegral_comp_smul_of_pos μ (fun y : E => ‖y+z‖^2) K hr
    rw [int_translate μ (fun y : E => ‖y‖^2) z] at h
    exact h
  have hm : secondIntegral μ S ≤ secondIntegral μ K :=
    setIntegral_mono_set hsq (Eventually.of_forall fun _ => sq_nonneg _) hS.eventuallyLE
  have hpos : 0 < r^Module.finrank ℝ E := pow_pos hr _
  rw [hv] at hAffine
  rw [hAffine, mul_inv_cancel_left₀ hpos.ne']
  exact hm

theorem convex_radius_bound_parameter {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hc : (∫ y in K, y ∂μ)=0) (hvol : 0 < μ.real K) {x : E} (hx : x ∈ K)
    {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ‖x‖^2 ≤ ((r ^ Module.finrank ℝ E)⁻¹-r^2)/(1-r)^2 *
      (secondIntegral μ K/μ.real K) := by
  have h := contraction_second_moment μ hK hconv hc hx hr hr1.le
  have hpos : 0 < r^Module.finrank ℝ E := pow_pos hr _
  have hs : 0 < (1-r)^2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have h' : r^2 * secondIntegral μ K + (1-r)^2*‖x‖^2*μ.real K ≤
      secondIntegral μ K/(r^Module.finrank ℝ E) :=
    (le_div_iff₀ hpos).mpr (by rwa [mul_comm])
  have h'' : (1-r)^2*‖x‖^2*μ.real K ≤
      ((r^Module.finrank ℝ E)⁻¹-r^2)*secondIntegral μ K := by
    rw [sub_mul]
    rw [div_eq_mul_inv] at h'
    linarith
  calc
    ‖x‖^2 ≤ (((r ^ Module.finrank ℝ E)⁻¹-r^2)*secondIntegral μ K) /
        ((1-r)^2*μ.real K) := by
      apply (le_div_iff₀ (mul_pos hs hvol)).mpr
      calc
        _ = (1-r)^2*‖x‖^2*μ.real K := by ring
        _ ≤ _ := h''
    _ = _ := by rw [div_mul_div_comm]

theorem convex_radius_bound_quadratic {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hc : (∫ y in K, y ∂μ)=0) (hvol : 0 < μ.real K)
    (hd : 0 < Module.finrank ℝ E) {x : E} (hx : x ∈ K) :
    ‖x‖^2 ≤ 3*((Module.finrank ℝ E:ℝ)+1)^2*(secondIntegral μ K/μ.real K) := by
  let d := Module.finrank ℝ E
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  let r : ℝ := (d:ℝ)/((d:ℝ)+1)
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hI : r⁻¹ = 1+1/(d:ℝ) := by
    dsimp [r]
    field_simp
  have hδ : 1-r=1/((d:ℝ)+1) := by
    dsimp [r]
    field_simp
    ring
  have hpow : (r^d)⁻¹ ≤ 3 := by
    rw [← inv_pow,hI]
    calc
      _ ≤ (Real.exp (1/(d:ℝ)))^d :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (1/(d:ℝ))) _
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := Real.exp_one_lt_three.le
  have hpar := convex_radius_bound_parameter μ hK hconv hc hvol hx hr hr1
  change ‖x‖^2 ≤ ((r^d)⁻¹-r^2)/(1-r)^2 * (secondIntegral μ K/μ.real K) at hpar
  have hCoe : ((r^d)⁻¹-r^2)/(1-r)^2 ≤ 3*((d:ℝ)+1)^2 := by
    have hδ2 : (1-r)^2 = (((d:ℝ)+1)^2)⁻¹ := by rw [hδ,one_div,inv_pow]
    rw [hδ2,div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg r]) (sq_nonneg _)
  apply hpar.trans
  exact mul_le_mul_of_nonneg_right hCoe (div_nonneg
    (integral_nonneg fun _ => sq_nonneg _) hvol.le)

#print axioms convex_radius_bound_quadratic

#print axioms contraction_second_moment
#print axioms convex_radius_bound_parameter
end Stein28ConvexRadius
/- SPDX-License-Identifier: MIT -/

open Set Filter MeasureTheory
open scoped Topology

namespace Stein28StableMoments

theorem setIntegral_tendsto_of_eventual_mem
    {X F : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {B K : Set X} (hB : IsCompact B)
    (Kseq : ℕ → Set X) (hKm : MeasurableSet K) (hKmseq : ∀ n, MeasurableSet (Kseq n))
    (hKB : K ⊆ B) (hKBseq : ∀ n, Kseq n ⊆ B)
    (hMem : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ Kseq n ↔ x ∈ K)
    (f : X → F) (hf : Continuous f) :
    Tendsto (fun n => ∫ x in Kseq n, f x ∂μ) atTop (𝓝 (∫ x in K, f x ∂μ)) := by
  classical
  have hD : Integrable (fun x => ‖f x‖) (μ.restrict B) :=
    hf.norm.continuousOn.integrableOn_compact hB
  have hAE : ∀ᵐ x ∂μ.restrict B, ∀ᶠ n in atTop, x ∈ Kseq n ↔ x ∈ K :=
    ae_restrict_of_ae hMem
  have hConv : ∀ᵐ x ∂μ.restrict B, Tendsto (fun n => (Kseq n).indicator f x) atTop
      (𝓝 (K.indicator f x)) := by
    filter_upwards [hAE] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    by_cases h : x∈K
    · simp [h,hn.mpr h]
    · have hno : x ∉ Kseq n := fun hn' => h (hn.mp hn')
      simp [h,hno]
  have hT := tendsto_integral_of_dominated_convergence (μ := μ.restrict B) (fun x => ‖f x‖)
    (fun n => (hf.stronglyMeasurable.indicator (hKmseq n)).aestronglyMeasurable)
    hD (fun n => Eventually.of_forall (fun x => by
      by_cases hx : x∈Kseq n <;> simp [hx])) hConv
  have hInt {s : Set X} (hs : MeasurableSet s) (hsub : s⊆B) :
      (∫ x, s.indicator f x ∂(μ.restrict B)) = ∫ x in s, f x ∂μ := by
    rw [integral_indicator hs,Measure.restrict_restrict hs,inter_eq_left.mpr hsub]
  simp_rw [hInt (hKmseq _) (hKBseq _),hInt hKm hKB] at hT
  exact hT

theorem pairIntegral_tendsto_of_eventual_mem
    {X F : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) [SFinite μ] [IsLocallyFiniteMeasure (μ.prod μ)]
    {B K : Set X} (hB : IsCompact B)
    (Kseq : ℕ → Set X) (hKm : MeasurableSet K) (hKmseq : ∀ n, MeasurableSet (Kseq n))
    (hKB : K ⊆ B) (hKBseq : ∀ n, Kseq n ⊆ B)
    (hMem : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ Kseq n ↔ x ∈ K)
    (f : X×X → F) (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂((μ.restrict (Kseq n)).prod (μ.restrict (Kseq n))))
      atTop (𝓝 (∫ x, f x ∂((μ.restrict K).prod (μ.restrict K)))) := by
  simp_rw [Measure.prod_restrict]
  apply setIntegral_tendsto_of_eventual_mem (μ.prod μ) (hB.prod hB)
    (fun n => Kseq n ×ˢ Kseq n) (hKm.prod hKm) (fun n => (hKmseq n).prod (hKmseq n))
    (Set.prod_mono hKB hKB) (fun n => Set.prod_mono (hKBseq n) (hKBseq n)) _ f hf
  have ha := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hMem
  have hb := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hMem
  filter_upwards [ha,hb] with z hz hw
  filter_upwards [hz,hw] with n hzn hwn
  exact and_congr hzn hwn

noncomputable def pairVariance {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : Set X) : ℝ :=
  let ν := (μ.restrict s).prod (μ.restrict s)
  let m := μ.real s
  (∫ z : X×X, dist z.1 z.2 ^ 2 ∂ν)/m^2 -
    ((∫ z : X×X, dist z.1 z.2 ∂ν)/m^2)^2

theorem pairVariance_tendsto_of_eventual_mem
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (μ : Measure X) [SFinite μ] [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure (μ.prod μ)]
    {B K : Set X} (hB : IsCompact B)
    (Kseq : ℕ → Set X) (hKm : MeasurableSet K) (hKmseq : ∀ n, MeasurableSet (Kseq n))
    (hKB : K ⊆ B) (hKBseq : ∀ n, Kseq n ⊆ B)
    (hMem : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ Kseq n ↔ x ∈ K)
    (hvol : μ.real K ≠ 0) :
    Tendsto (fun n => pairVariance μ (Kseq n)) atTop (𝓝 (pairVariance μ K)) := by
  have hm := setIntegral_tendsto_of_eventual_mem μ hB Kseq hKm hKmseq hKB hKBseq
    hMem (fun _ => (1:ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hm
  have hm' := hm.pow 2
  have hh : μ.real K^2 ≠ 0 := pow_ne_zero _ hvol
  have hs := pairIntegral_tendsto_of_eventual_mem μ hB Kseq hKm hKmseq hKB hKBseq hMem
    (fun z : X×X => dist z.1 z.2 ^ 2) ((continuous_fst.dist continuous_snd).pow 2)
  have hf := pairIntegral_tendsto_of_eventual_mem μ hB Kseq hKm hKmseq hKB hKBseq hMem
    (fun z : X×X => dist z.1 z.2) (continuous_fst.dist continuous_snd)
  exact (hs.div hm' hh).sub ((hf.div hm' hh).pow 2)

#print axioms setIntegral_tendsto_of_eventual_mem
#print axioms pairVariance_tendsto_of_eventual_mem
end Stein28StableMoments
/- SPDX-License-Identifier: MIT -/

open Set Filter TopologicalSpace Metric
open scoped Topology

namespace Stein28ConvexSelection

theorem tendsto_choice_of_mem_limit {X : Type*} [MetricSpace X]
    {S : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hSL : Tendsto S atTop (𝓝 L)) {x : X} (hx : x ∈ (L : Set X)) :
    ∃ y : ℕ → X, (∀ n, y n ∈ (S n : Set X)) ∧ Tendsto y atTop (𝓝 x) := by
  classical
  choose y hym hyd using fun n => (S n).isCompact.exists_infDist_eq_dist (S n).nonempty x
  refine ⟨y, hym, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hSL ε hε] with n hn
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty (S n).nonempty
    L.isCompact.isBounded (S n).isCompact.isBounded
  have hb := infDist_le_hausdorffDist_of_mem hx hf
  rw [hyd n, ← Metric.NonemptyCompacts.dist_eq, dist_comm L] at hb
  exact (show dist (y n) x ≤ dist (S n) L by simpa [dist_comm x (y n)] using hb).trans_lt hn

theorem convex_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
    (hSL : Tendsto S atTop (𝓝 L)) (hcv : ∀ n, Convex ℝ (S n : Set E)) :
    Convex ℝ (L : Set E) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, hut⟩ := tendsto_choice_of_mem_limit hSL hx
  obtain ⟨v, hv, hvt⟩ := tendsto_choice_of_mem_limit hSL hy
  let z := fun n => a • u n + b • v n
  have hz : Tendsto z atTop (𝓝 (a • x + b • y)) :=
    (hut.const_smul a).add (hvt.const_smul b)
  have hzm : ∀ n, z n ∈ (S n : Set E) :=
    fun n => hcv n (hu n) (hv n) ha hb hab
  have hd (n : ℕ) : infDist (z n) (L : Set E) ≤ dist (S n) L := by
    rw [Metric.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem (hzm n)
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (S n).nonempty L.nonempty
        (S n).isCompact.isBounded L.isCompact.isBounded)
  have hdi := ((lipschitz_infDist_pt (L : Set E)).continuous.continuousAt.tendsto.comp hz)
  have hdlim : infDist (a • x + b • y) (L : Set E) ≤ 0 :=
    le_of_tendsto_of_tendsto' hdi (tendsto_iff_dist_tendsto_zero.mp hSL) hd
  exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr
    (le_antisymm hdlim infDist_nonneg)

theorem exists_convex_subseq_of_uniform_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (S : ℕ → NonemptyCompacts E)
    (hS : ∀ n, (S n : Set E) ⊆ K) (hcv : ∀ n, Convex ℝ (S n : Set E)) :
    ∃ L : NonemptyCompacts E, (L : Set E) ⊆ K ∧ Convex ℝ (L : Set E) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (S ∘ φ) atTop (𝓝 L) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : ℕ → NonemptyCompacts K := fun n =>
    ⟨⟨Subtype.val ⁻¹' ↑(S n), ((S n).isCompact.isClosed.preimage continuous_subtype_val).isCompact⟩,
      by obtain ⟨x, hx⟩ := (S n).nonempty; exact ⟨⟨x, hS n hx⟩, hx⟩⟩
  obtain ⟨L₀, φ, hφ, hLim⟩ := CompactSpace.tendsto_subseq T
  let F := NonemptyCompacts.map (Subtype.val : K → E) continuous_subtype_val
  let L := F L₀
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro a b
    simp only [F, Metric.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_map]
    exact hausdorffDist_image isometry_subtype_coe
  have hFS (n : ℕ) : F (T n) = S n := by
    apply SetLike.coe_injective
    rw [NonemptyCompacts.coe_map]
    exact image_preimage_eq_of_subset <| by simpa [Subtype.range_val] using hS n
  have hCon : Tendsto (S ∘ φ) atTop (𝓝 L) := by
    have h := hF.continuous.continuousAt.tendsto.comp hLim
    simpa only [Function.comp_def, hFS, L] using h
  refine ⟨L, ?_, convex_of_tendsto hCon (fun n => hcv (φ n)), φ, hφ, hCon⟩
  rw [show (L : Set E) = Subtype.val '' (L₀ : Set K) from NonemptyCompacts.coe_map _ _]
  rintro _ ⟨x, _, rfl⟩
  exact x.property

#print axioms exists_convex_subseq_of_uniform_compact

end Stein28ConvexSelection

namespace Stein28ConvexSelection

open scoped RealInnerProductSpace

theorem mem_of_ball_subset_of_hausdorffDist_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S L : NonemptyCompacts E} (hcv : Convex ℝ (S : Set E)) {x : E} {r : ℝ}
    (hr : 0 < r) (hBall : ball x r ⊆ (L : Set E)) (hD : dist S L < r / 2) :
    x ∈ (S : Set E) := by
  by_contra hxs
  obtain ⟨v, hv, hd⟩ := S.isCompact.exists_infDist_eq_dist S.nonempty x
  have he : ‖x - v‖ = ⨅ z : (S : Set E), ‖x - z‖ := by
    simpa only [infDist_eq_iInf, dist_eq_norm] using hd.symm
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hcv hv).mp he
  let u := x - v
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq => hxs (heq ▸ hv)))
  let b := r / (2 * ‖u‖)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbn : b * ‖u‖ = r / 2 := by dsimp [b]; field_simp
  let w := x + b • u
  have hw : w ∈ (L : Set E) := hBall (by
    rw [mem_ball, dist_eq_norm]
    change ‖x + b • u - x‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hb, hbn]
    linarith)
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty S.nonempty
    L.isCompact.isBounded S.isCompact.isBounded
  have hDist : hausdorffDist (L : Set E) S < r / 2 := by
    rw [← Metric.NonemptyCompacts.dist_eq, dist_comm]
    exact hD
  obtain ⟨y, hy, hyw⟩ := exists_dist_lt_of_hausdorffDist_lt hw hDist hf
  have hp := hproj y hy
  have hi : ⟪u, w - y⟫ ≤ ‖u‖ * ‖w - y‖ := real_inner_le_norm _ _
  have hin : ‖w - y‖ < r / 2 := by simpa only [dist_eq_norm] using hyw
  have hsum : ⟪u, w - v⟫ = ⟪u, w - y⟫ + ⟪u, y - v⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have hrewrite : w - v = u + b • u := by dsimp [w, u]; abel
  have hval : ⟪u, w - v⟫ = ‖u‖ ^ 2 + (r/2) * ‖u‖ := by
    rw [hrewrite, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [pow_two, ← mul_assoc, hbn, ← pow_two]
  change ⟪u, y-v⟫ ≤ 0 at hp
  have hs := mul_lt_mul_of_pos_left hin hu
  rw [hval] at hsum
  have hn : 0 ≤ ‖u‖^2 := sq_nonneg _
  nlinarith

theorem eventually_mem_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
    (hSL : Tendsto S atTop (𝓝 L)) (hcv : ∀ n, Convex ℝ (S n : Set E))
    {x : E} (hx : x ∈ interior (L : Set E)) :
    ∀ᶠ n in atTop, x ∈ (S n : Set E) := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  filter_upwards [Metric.tendsto_nhds.mp hSL (r/2) (by positivity)] with n hn
  exact mem_of_ball_subset_of_hausdorffDist_lt (hcv n) hr (hBall.trans interior_subset) hn

#print axioms eventually_mem_of_mem_interior

end Stein28ConvexSelection

open MeasureTheory

namespace Stein28ConvexSelection

theorem eventually_notMem_of_notMem {X : Type*} [MetricSpace X]
    {S : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hSL : Tendsto S atTop (𝓝 L)) {x : X} (hx : x ∉ (L : Set X)) :
    ∀ᶠ n in atTop, x ∉ (S n : Set X) := by
  have hpos : 0 < infDist x (L : Set X) := by
    by_contra! h
    exact hx ((L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr
      (le_antisymm h infDist_nonneg))
  filter_upwards [Metric.tendsto_nhds.mp hSL _ hpos] with n hn hxS
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (S n).nonempty L.nonempty
    (S n).isCompact.isBounded L.isCompact.isBounded
  exact (not_le_of_gt hn) (infDist_le_hausdorffDist_of_mem hxS hf)

theorem ae_eventually_mem_iff_of_convex_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {S : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
    (hSL : Tendsto S atTop (𝓝 L)) (hcv : ∀ n, Convex ℝ (S n : Set E)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ (S n : Set E) ↔ x ∈ (L : Set E) := by
  have hNull := (convex_of_tendsto hSL hcv).addHaar_frontier μ
  have ha : ∀ᵐ x ∂μ, x ∉ frontier (L : Set E) := by
    rw [ae_iff]; simpa using hNull
  filter_upwards [ha] with x hx
  by_cases hm : x ∈ (L : Set E)
  · have hi : x ∈ interior (L : Set E) := by
      rw [frontier, L.isCompact.isClosed.closure_eq] at hx
      by_contra he; exact hx ⟨hm, he⟩
    exact (eventually_mem_of_mem_interior hSL hcv hi).mono fun n hn => iff_of_true hn hm
  · exact (eventually_notMem_of_notMem hSL hm).mono fun n hn => iff_of_false hn hm

#print axioms ae_eventually_mem_iff_of_convex_tendsto

end Stein28ConvexSelection

namespace Stein28ConvexSelection

theorem tendsto_setIntegral_of_convex_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {S : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
    (hSL : Tendsto S atTop (𝓝 L)) (hcv : ∀ n, Convex ℝ (S n : Set E))
    {K : Set E} (hK : IsCompact K) (hS : ∀ n, (S n : Set E) ⊆ K)
    (hL : (L : Set E) ⊆ K) (f : E → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ x in (S n : Set E), f x ∂μ) atTop
      (𝓝 (∫ x in (L : Set E), f x ∂μ)) := by
  let : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hAe := ae_eventually_mem_iff_of_convex_tendsto μ hSL hcv
  obtain ⟨C, hC⟩ := (hK.image hf.norm).bddAbove
  have hCB : ∀ x ∈ K, ‖f x‖ ≤ max C 0 := fun x hx =>
    (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  have hD : Tendsto (fun n => ∫ x, (S n : Set E).indicator f x ∂μ.restrict K) atTop
      (𝓝 (∫ x, (L : Set E).indicator f x ∂μ.restrict K)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => max C 0)
    · exact fun n => (hf.measurable.indicator (S n).isCompact.isClosed.measurableSet).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
      by_cases h : x ∈ (S n : Set E)
      · simpa only [indicator_of_mem h] using hCB x hx
      · simp [indicator_of_notMem h, le_max_right C 0]
    · filter_upwards [ae_mono (Measure.restrict_le_self (s := K)) hAe] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      by_cases h : x ∈ (L : Set E)
      · simp [indicator_of_mem (hn.mpr h), indicator_of_mem h]
      · simp [indicator_of_notMem (fun hh => h (hn.mp hh)), indicator_of_notMem h]
  simp only [integral_indicator (S _).isCompact.isClosed.measurableSet,
    integral_indicator L.isCompact.isClosed.measurableSet] at hD
  simpa only [Measure.restrict_restrict (S _).isCompact.isClosed.measurableSet,
    Measure.restrict_restrict L.isCompact.isClosed.measurableSet, inter_eq_left.mpr (hS _),
    inter_eq_left.mpr hL] using hD

#print axioms tendsto_setIntegral_of_convex_tendsto

end Stein28ConvexSelection

namespace Stein28ConvexSelection

theorem tendsto_pair_setIntegral_of_convex_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {S : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
    (hSL : Tendsto S atTop (𝓝 L)) (hcv : ∀ n, Convex ℝ (S n : Set E))
    {K : Set E} (hK : IsCompact K) (hS : ∀ n, (S n : Set E) ⊆ K)
    (hL : (L : Set E) ⊆ K) (f : E × E → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ x in (S n : Set E) ×ˢ (S n : Set E), f x ∂μ.prod μ) atTop
      (𝓝 (∫ x in (L : Set E) ×ˢ (L : Set E), f x ∂μ.prod μ)) := by
  let P := μ.prod μ
  let T : ℕ → Set (E × E) := fun n => (S n : Set E) ×ˢ (S n : Set E)
  let U := (L : Set E) ×ˢ (L : Set E)
  let B := K ×ˢ K
  have hBc : IsCompact B := hK.prod hK
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have hTm (n : ℕ) : MeasurableSet (T n) :=
    (S n).isCompact.isClosed.measurableSet.prod (S n).isCompact.isClosed.measurableSet
  have hUm : MeasurableSet U :=
    L.isCompact.isClosed.measurableSet.prod L.isCompact.isClosed.measurableSet
  have hTB (n : ℕ) : T n ⊆ B := prod_mono (hS n) (hS n)
  have hUB : U ⊆ B := prod_mono hL hL
  let : IsFiniteMeasure (P.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ, show P B = μ K * μ K from Measure.prod_prod K K]
    exact ENNReal.mul_lt_top hK.measure_lt_top hK.measure_lt_top⟩
  have hAe := ae_eventually_mem_iff_of_convex_tendsto μ hSL hcv
  have hF := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ).ae hAe
  have hG := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ).ae hAe
  have hPair : ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∈ T n ↔ x ∈ U := by
    filter_upwards [hF, hG] with x hx hy
    filter_upwards [hx, hy] with n hn hm
    simp only [T,U,mem_prod,hn,hm]
  obtain ⟨C, hC⟩ := (hBc.image hf.norm).bddAbove
  have hCB : ∀ x ∈ B, ‖f x‖ ≤ max C 0 := fun x hx =>
    (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  have hD : Tendsto (fun n => ∫ x, (T n).indicator f x ∂P.restrict B) atTop
      (𝓝 (∫ x, U.indicator f x ∂P.restrict B)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => max C 0)
    · exact fun n => (hf.measurable.indicator (hTm n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem hBm] with x hx
      by_cases h : x ∈ T n
      · simpa only [indicator_of_mem h] using hCB x hx
      · simp [indicator_of_notMem h, le_max_right C 0]
    · filter_upwards [ae_mono (Measure.restrict_le_self (s := B)) hPair] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      by_cases h : x ∈ U
      · simp [indicator_of_mem (hn.mpr h), indicator_of_mem h]
      · simp [indicator_of_notMem (fun hh => h (hn.mp hh)), indicator_of_notMem h]
  simp only [integral_indicator (hTm _), integral_indicator hUm] at hD
  simpa only [Measure.restrict_restrict (hTm _), Measure.restrict_restrict hUm,
    inter_eq_left.mpr (hTB _), inter_eq_left.mpr hUB, T, U, P] using hD

#print axioms tendsto_pair_setIntegral_of_convex_tendsto

end Stein28ConvexSelection
/- SPDX-License-Identifier: MIT -/

open Set Metric MeasureTheory TopologicalSpace
open scoped Topology Pointwise

namespace Stein28ConvexSelection

theorem bounded_of_convex_pos_finite_measure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {S : Set E} (hc : Convex ℝ S)
    (hm : MeasurableSet S) (hp : 0 < μ S) (hf : μ S < ⊤) :
    Bornology.IsBounded S := by
  have hne : (interior S).Nonempty := by
    by_contra! h
    have he := measure_interior_of_null_frontier (hc.addHaar_frontier μ)
    rw [h, measure_empty] at he
    exact hp.ne' he.symm
  obtain ⟨c,hcI⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hcI
  have hballS := hball.trans interior_subset
  let : IsFiniteMeasure (μ.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨A,hA,hAl⟩ := exists_isCompact_closure_measure_compl_lt (μ.restrict S)
    (μ (ball 0 (r/2))) (measure_ball_pos μ 0 (by positivity))
  obtain ⟨R,_,hR⟩ := hA.isBounded.exists_pos_norm_le
  rw [isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨2*(R+r/2)+‖c‖, fun x hx => ?_⟩
  let w : E := (1/2:ℝ) • (x+c)
  have hWS : ball w (r/2) ⊆ S := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    let y := (2:ℝ) • z-x
    have he : y-c = (2:ℝ) • (z-w) := by dsimp [y,w]; module
    have hy : y ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hzc : (1/2:ℝ) • x + (1/2:ℝ) • y = z := by dsimp [y]; module
    rw [← hzc]
    exact hc hx (hballS hy) (by norm_num) (by norm_num) (by norm_num)
  have hwb : ‖w‖ ≤ R+r/2 := by
    by_contra! hn
    have hsub : ball w (r/2) ⊆ Aᶜ ∩ S := by
      intro z hz
      refine ⟨fun hza => ?_, hWS hz⟩
      have hzr := hR _ (subset_closure hza)
      have hzd : ‖w-z‖ < r/2 := by simpa only [mem_ball, dist_comm z w, dist_eq_norm] using hz
      have hzT := norm_add_le (w-z) z
      rw [sub_add_cancel] at hzT
      linarith
    have hle := measure_mono (μ := μ) hsub
    have hwt : μ (ball w (r/2)) = μ (ball 0 (r/2)) := by
      simpa only [vadd_ball, vadd_eq_add, add_zero] using measure_vadd μ w (ball (0:E) (r/2))
    rw [hwt, ← Measure.restrict_apply' hm] at hle
    exact (not_le_of_gt hAl) hle
  have he : x = (2:ℝ) • w - c := by dsimp [w]; module
  rw [mem_closedBall, dist_zero_right, he]
  exact (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    gcongr)

theorem compact_convex_closure_of_pos_finite_measure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {S : Set E} (hc : Convex ℝ S)
    (hm : MeasurableSet S) (hp : 0 < μ S) (hf : μ S < ⊤) :
    IsCompact (closure S) ∧ Convex ℝ (closure S) ∧
      μ (closure S) = μ S ∧ μ.restrict (closure S) = μ.restrict S := by
  have he := closure_ae_eq_of_null_frontier (hc.addHaar_frontier μ)
  exact ⟨(bounded_of_convex_pos_finite_measure μ hc hm hp hf).isCompact_closure,
    hc.closure, measure_congr he, Measure.restrict_congr_set he⟩

#print axioms compact_convex_closure_of_pos_finite_measure

end Stein28ConvexSelection
/- SPDX-License-Identifier: MIT -/
namespace Stein28ConvexAttains
open MeasureTheory Set Filter TopologicalSpace Stein28ConvexRadius Stein28StableMoments Stein28ConvexSelection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- A centered convex minimizing sequence with bounded normalized second moments
has a centered, volume-preserving, variance-preserving Hausdorff subsequence limit. -/
theorem centered_convex_subseq_preserves_variance
    (S : ℕ → NonemptyCompacts E) (hconv : ∀ n, Convex ℝ (S n : Set E))
    (hcent : ∀ n, (∫ x in (S n : Set E), x ∂μ)=0)
    (v : ℝ) (hv : 0<v) (hvol : ∀ n, μ.real (S n : Set E)=v)
    (hd : 0 < Module.finrank ℝ E) (C : ℝ) 
    (hMom : ∀ n, secondIntegral μ (S n : Set E)/v≤C)
    (m : ℝ) (hLim : Tendsto (fun n => pairVariance μ (S n : Set E)) atTop (𝓝 m)) :
    ∃ L : NonemptyCompacts E, Convex ℝ (L : Set E) ∧ μ.real (L : Set E)=v ∧
      (∫ x in (L : Set E), x ∂μ)=0 ∧ pairVariance μ (L : Set E)=m ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (S ∘ φ) atTop (𝓝 L) := by
  let D : ℝ := 3*((Module.finrank ℝ E:ℝ)+1)^2
  let B : Set E := Metric.closedBall (0:E) (Real.sqrt (D*C))
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hSB (n : ℕ) : (S n : Set E) ⊆ B := by
    intro x hx
    have R := convex_radius_bound_quadratic μ (S n).isCompact (hconv n) (hcent n)
      (by simpa only [hvol n] using hv) hd hx
    rw [hvol n] at R
    have R' : ‖x‖^2≤D*C := R.trans (mul_le_mul_of_nonneg_left (hMom n) (by positivity))
    change dist x 0 ≤ Real.sqrt (D*C)
    rw [dist_zero_right]
    exact Real.le_sqrt_of_sq_le R'
  obtain ⟨L,hLB,hLconv,φ,hφ,hH⟩ := exists_convex_subseq_of_uniform_compact B hBc S hSB hconv
  let K : ℕ → Set E := fun n => (S (φ n) : Set E)
  have hKm (n : ℕ) : MeasurableSet (K n) := (S (φ n)).isCompact.measurableSet
  have hLm : MeasurableSet (L : Set E) := L.isCompact.measurableSet
  have hMem : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ K n ↔ x ∈ (L : Set E) :=
    ae_eventually_mem_iff_of_convex_tendsto μ hH (fun n => hconv (φ n))
  have hvL : μ.real (L : Set E)=v := by
    have h := setIntegral_tendsto_of_eventual_mem μ hBc K hLm hKm hLB
      (fun n => hSB (φ n)) hMem (fun _ => (1:ℝ)) continuous_const
    simp only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at h
    have hh : Tendsto (fun n => μ.real (K n)) atTop (𝓝 v) := by
      simpa only [K,hvol] using (tendsto_const_nhds (x := v))
    exact (tendsto_nhds_unique hh h).symm
  have hcL : (∫ x in (L : Set E), x ∂μ)=0 := by
    have h := setIntegral_tendsto_of_eventual_mem μ hBc K hLm hKm hLB
      (fun n => hSB (φ n)) hMem (fun x => x) continuous_id
    have hh : Tendsto (fun n => ∫ x in K n, x ∂μ) atTop (𝓝 (0:E)) := by
      simpa only [K,hcent] using (tendsto_const_nhds (x := (0:E)))
    exact (tendsto_nhds_unique hh h).symm
  have hV := pairVariance_tendsto_of_eventual_mem μ hBc K hLm hKm hLB
    (fun n => hSB (φ n)) hMem (hvL ▸ hv.ne')
  exact ⟨L,hLconv,hvL,hcL,(tendsto_nhds_unique (hLim.comp hφ.tendsto_atTop) hV).symm,φ,hφ,hH⟩

#print axioms centered_convex_subseq_preserves_variance
end Stein28ConvexAttains
/- SPDX-License-Identifier: MIT -/
namespace Stein28ConvexAttains
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

noncomputable def pairFirst (K : Set E) : ℝ :=
  ∫ p : E×E in K ×ˢ K, dist p.1 p.2 ∂(μ.prod μ)

noncomputable def pairSecond (K : Set E) : ℝ :=
  ∫ p : E×E in K ×ˢ K, dist p.1 p.2 ^ 2 ∂(μ.prod μ)

noncomputable def pairVarCap (K : Set E) : ℝ := pairSecond μ K - (pairFirst μ K)^2

omit [BorelSpace E] in
lemma pairVariance_eq_pairVarCap {K : Set E} (hV : μ.real K=1) :
    Stein28StableMoments.pairVariance μ K = pairVarCap μ K := by
  simp only [Stein28StableMoments.pairVariance, pairVarCap,pairFirst,pairSecond, hV,
    one_pow,div_one,Measure.prod_restrict]

private theorem pair_centered_square_integral {K : Set E} (hK : IsCompact K)
    (hvol : μ K=1) (a b : ℝ) :
    (∫ p : E×E in K×ˢ K, (a*dist p.1 p.2-b)^2 ∂(μ.prod μ)) =
     a^2*pairSecond μ K - 2*a*b*pairFirst μ K + b^2 := by
  let ν := (μ.prod μ).restrict (K×ˢ K)
  have h1 : IsProbabilityMeasure ν := ⟨by simp [ν,Measure.prod_prod,hvol]⟩
  have hi : Integrable (fun p : E×E => dist p.1 p.2) ν :=
    (continuous_fst.dist continuous_snd).continuousOn.integrableOn_compact (hK.prod hK)
  have h2 : Integrable (fun p : E×E => dist p.1 p.2 ^ 2) ν :=
    ((continuous_fst.dist continuous_snd).pow 2).continuousOn.integrableOn_compact (hK.prod hK)
  have hex (p : E×E) : (a*dist p.1 p.2-b)^2 =
      a^2*(dist p.1 p.2)^2 - (2*a*b)*dist p.1 p.2 + b^2 := by ring
  change (∫ p : E×E, (a*dist p.1 p.2-b)^2 ∂ν) = _
  simp_rw [hex]
  have hsub := integral_sub (h2.const_mul (a^2)) (hi.const_mul (2*a*b))
  have hadd := integral_add ((h2.const_mul (a^2)).sub (hi.const_mul (2*a*b)))
    (integrable_const (b^2))
  simp only [Pi.sub_apply] at hsub hadd
  rw [hadd,hsub,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  rfl

theorem pairVarCap_nonneg {K : Set E} (hK : IsCompact K) (hvol : μ K=1) :
    0 ≤ pairVarCap μ K := by
  have h := pair_centered_square_integral μ hK hvol 1 (pairFirst μ K)
  have he : (∫ p : E×E in K×ˢ K, (1*dist p.1 p.2-pairFirst μ K)^2 ∂(μ.prod μ)) =
      pairVarCap μ K := h.trans (by unfold pairVarCap; ring)
  rw [← he]
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem translate_setIntegral {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsAddLeftInvariant ν] [IsAddRightInvariant ν]
    {s : Set X} (f : X → ℝ) (z : X) :
    (∫ y in s, f (y+z) ∂ν) = ∫ y in (fun y => y+z) '' s, f y ∂ν := by
  let e := (Homeomorph.addRight z : X ≃ₜ X).toMeasurableEquiv
  have hp : MeasurePreserving e ν ν := ⟨e.measurable,map_add_right_eq_self ν z⟩
  exact (hp.setIntegral_image_emb e.measurableEmbedding f s).symm

theorem convex_variance_controls_mean {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hvol : μ K=1) {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    r^(2*Module.finrank ℝ E)*(1-r)^2*(pairFirst μ K)^2 ≤ pairVarCap μ K := by
  have hKn : K.Nonempty := by
    by_contra hn
    have hE := Set.not_nonempty_iff_eq_empty.mp hn
    simp [hE] at hvol
  obtain ⟨x,hx⟩ := hKn
  let z : E×E := ((1-r) • x,(1-r) • x)
  let S := (fun p : E×E => p+z) '' (r • (K×ˢ K))
  have hS : S ⊆ K×ˢ K := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨p,hp,rfl⟩ := hw
    exact ⟨hconv hp.1 hx hr.le (sub_nonneg.mpr hr1) (by ring),
      hconv hp.2 hx hr.le (sub_nonneg.mpr hr1) (by ring)⟩
  let m := pairFirst μ K
  let f : E×E → ℝ := fun p => (dist p.1 p.2-m)^2
  have hF : Continuous f := ((continuous_fst.dist continuous_snd).sub continuous_const).pow 2
  have hfQ : IntegrableOn f (K×ˢ K) (μ.prod μ) :=
    hF.continuousOn.integrableOn_compact (hK.prod hK)
  have hm : (∫ p in S, f p ∂(μ.prod μ)) ≤ ∫ p in K×ˢ K, f p ∂(μ.prod μ) :=
    setIntegral_mono_set hfQ (Eventually.of_forall fun _ => sq_nonneg _) hS.eventuallyLE
  have hAffine : (∫ p in K×ˢ K, f (r • p+z) ∂(μ.prod μ)) =
      (r^(2*Module.finrank ℝ E))⁻¹ * (∫ p in S, f p ∂(μ.prod μ)) := by
    have h := setIntegral_comp_smul_of_pos (μ.prod μ) (fun p => f (p+z)) (K×ˢ K) hr
    rw [translate_setIntegral (μ.prod μ) f z,Module.finrank_prod,← two_mul] at h
    exact h
  have he (p : E×E) : f (r • p+z) = (r*dist p.1 p.2-m)^2 := by
    change (dist (r • p.1 + (1-r) • x) (r • p.2 + (1-r) • x)-m)^2 = _
    rw [dist_add_right,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.le]
  have hVar : (∫ p in K×ˢ K, f p ∂(μ.prod μ)) = pairVarCap μ K := by
    have h := pair_centered_square_integral μ hK hvol 1 m
    simpa [f,m,pairVarCap] using (h.trans (by dsimp [m,pairVarCap]; ring))
  have hbound : r^(2*Module.finrank ℝ E) *
      (r^2*pairVarCap μ K +(1-r)^2*m^2) ≤ pairVarCap μ K := by
    have hpos : 0 < r^(2*Module.finrank ℝ E) := pow_pos hr _
    calc
      _ = r^(2*Module.finrank ℝ E)*(∫ p in K×ˢ K, f (r • p+z) ∂(μ.prod μ)) := by
        simp_rw [he]
        rw [pair_centered_square_integral μ hK hvol r m]
        dsimp [m,pairVarCap]
        ring
      _ = ∫ p in S, f p ∂(μ.prod μ) := by rw [hAffine,mul_inv_cancel_left₀ hpos.ne']
      _ ≤ _ := hVar ▸ hm
  have hv := pairVarCap_nonneg μ hK hvol
  calc
    _ ≤ r^(2*Module.finrank ℝ E) * (r^2*pairVarCap μ K +(1-r)^2*m^2) := by
      have hrp : 0 ≤ r^(2*Module.finrank ℝ E) := pow_nonneg hr.le _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hv)) hrp
    _ ≤ _ := hbound

#print axioms convex_variance_controls_mean
end Stein28ConvexAttains
/- SPDX-License-Identifier: MIT -/
namespace Stein28ConvexAttains
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

lemma centered_pairSecond_eq {K : Set E} (hK : IsCompact K) (hvol : μ K=1)
    (hc : (∫ x in K, x ∂μ)=0) :
    pairSecond μ K = 2 * Stein28ConvexRadius.secondIntegral μ K := by
  let ν := μ.restrict K
  let hν : IsProbabilityMeasure ν := ⟨by
    change (μ.restrict K) univ=1
    rw [Measure.restrict_apply_univ,hvol]⟩
  have hi : Integrable (fun p : E×E => dist p.1 p.2 ^ 2) (ν.prod ν) := by
    change Integrable _ ((μ.restrict K).prod (μ.restrict K))
    rw [Measure.prod_restrict]
    exact ((continuous_fst.dist continuous_snd).pow 2).continuousOn.integrableOn_compact (hK.prod hK)
  have hid : Integrable (fun x : E => x) ν :=
    continuous_id.continuousOn.integrableOn_compact hK
  have hsq : Integrable (fun x : E => ‖x‖^2) ν :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK
  have hInner (x : E) : (∫ y, inner ℝ x y ∂ν)=0 := by
    rw [integral_inner hid x]
    change inner ℝ x (∫ y in K, y ∂μ)=0
    rw [hc,inner_zero_right]
  have hOne (x : E) : (∫ y, dist x y ^ 2 ∂ν)=
      ‖x‖^2 + Stein28ConvexRadius.secondIntegral μ K := by
    simp_rw [dist_eq_norm,norm_sub_sq_real]
    have hIn : Integrable (fun y => inner ℝ x y) ν := hid.const_inner _
    have h1 := integral_sub (integrable_const (‖x‖^2)) (hIn.const_mul 2)
    have h2 := integral_add ((integrable_const (‖x‖^2)).sub (hIn.const_mul 2)) hsq
    simp only [Pi.sub_apply] at h1 h2
    rw [h2,h1,integral_const_mul,hInner,mul_zero,sub_zero,
      integral_const,probReal_univ,one_smul]
    rfl
  unfold pairSecond
  rw [← Measure.prod_restrict, integral_prod _ hi]
  change (∫ x, (∫ y, dist x y ^ 2 ∂ν) ∂ν)=_
  simp_rw [hOne]
  rw [integral_add hsq (integrable_const _),integral_const,probReal_univ,one_smul]
  change Stein28ConvexRadius.secondIntegral μ K + _ = _
  ring

theorem centered_second_le_variance {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hvol : μ K=1) (hc : (∫ x in K, x ∂μ)=0) :
    Stein28ConvexRadius.secondIntegral μ K ≤
      (1+2^(2*Module.finrank ℝ E+2))*pairVarCap μ K := by
  let d := Module.finrank ℝ E
  have hv := pairVarCap_nonneg μ hK hvol
  have h := convex_variance_controls_mean μ hK hconv hvol
    (r:=1/2) (by norm_num) (by norm_num)
  have hp : (0:ℝ)<2^(2*d+2) := by positivity
  have hfac : (1/2:ℝ)^(2*d)*(1-1/2)^2=(2^(2*d+2))⁻¹ := by
    norm_num [pow_add,one_div,inv_pow]
    rw [one_div,inv_pow,mul_comm]
  change (1/2:ℝ)^(2*d)*(1-1/2)^2*(pairFirst μ K)^2≤pairVarCap μ K at h
  rw [hfac,mul_comm,← div_eq_mul_inv,div_le_iff₀ hp] at h
  have he := centered_pairSecond_eq μ hK hvol hc
  have hs : 2 * Stein28ConvexRadius.secondIntegral μ K ≤
      (1+2^(2*d+2))*pairVarCap μ K := by
    unfold pairVarCap at h ⊢
    rw [add_mul,one_mul]
    linarith [h,he]
  have hM : 0≤Stein28ConvexRadius.secondIntegral μ K := by
    unfold Stein28ConvexRadius.secondIntegral
    exact integral_nonneg (fun x : E => sq_nonneg ‖x‖)
  exact (by linarith : Stein28ConvexRadius.secondIntegral μ K ≤
    2 * Stein28ConvexRadius.secondIntegral μ K).trans hs

theorem exists_centered_compact_same_variance {K : Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hvol : μ K=1) :
    ∃ L : Set E, IsCompact L ∧ Convex ℝ L ∧ μ L=1 ∧
      (∫ x in L, x ∂μ)=0 ∧ pairVarCap μ L=pairVarCap μ K := by
  let m : E := ∫ x in K, x ∂μ
  let e : E ≃ᵐ E := (Homeomorph.addRight (-m) : E ≃ₜ E).toMeasurableEquiv
  let L := e '' K
  let P := μ.restrict K
  have hP : IsProbabilityMeasure P := ⟨by
    change (μ.restrict K) univ=1
    rw [Measure.restrict_apply_univ,hvol]⟩
  have hp : MeasurePreserving e μ μ := ⟨e.measurable,map_add_right_eq_self μ (-m)⟩
  have hmap : P.map e=μ.restrict L := (hp.restrict_image_emb e.measurableEmbedding K).map_eq
  have hLm : IsCompact L := hK.image (continuous_id.add continuous_const)
  have hLc : Convex ℝ L := by
    change Convex ℝ ((fun x : E => x + -m) '' K)
    simpa only [add_comm] using hconv.translate (-m)
  have hLv : μ L=1 := by
    rw [← Measure.restrict_apply_univ,← hmap,Measure.map_apply e.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]
  have hL0 : (∫ x in L, x ∂μ)=0 := by
    rw [← hmap,e.measurableEmbedding.integral_map]
    change (∫ x, x + -m ∂P)=0
    have hInt : Integrable (fun x : E => x) P :=
      continuous_id.continuousOn.integrableOn_compact hK
    rw [integral_add hInt (integrable_const _),integral_const,probReal_univ,one_smul]
    exact add_neg_cancel m
  have hEq {k : ℕ} : (∫ p : E×E in L×ˢ L, dist p.1 p.2 ^ k ∂(μ.prod μ)) =
      ∫ p : E×E in K×ˢ K, dist p.1 p.2 ^ k ∂(μ.prod μ) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict,← hmap,
      Measure.map_prod_map _ _ e.measurable e.measurable,
      (e.measurableEmbedding.prodMap e.measurableEmbedding).integral_map]
    change (∫ p : E×E, dist (p.1 + -m) (p.2 + -m) ^ k ∂(P.prod P)) = _
    simp only [dist_add_right]
    rfl
  have h1 : (∫ p : E×E in L×ˢ L, dist p.1 p.2 ∂(μ.prod μ)) =
      ∫ p : E×E in K×ˢ K, dist p.1 p.2 ∂(μ.prod μ) := by
    simpa only [pow_one] using (hEq (k:=1))
  exact ⟨L,hLm,hLc,hLv,hL0,by unfold pairVarCap pairFirst pairSecond; rw [hEq,h1]⟩

#print axioms centered_pairSecond_eq
#print axioms centered_second_le_variance
#print axioms exists_centered_compact_same_variance
end Stein28ConvexAttains
/- SPDX-License-Identifier: MIT -/
namespace Stein28ConvexAttains
open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem convex_compact_attains_pairVarCap
    (hd : 0<Module.finrank ℝ E)
    (hExists : ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ μ K=1) :
    ∃ L : Set E, IsCompact L ∧ Convex ℝ L ∧ μ L=1 ∧ (∫ x in L, x ∂μ)=0 ∧
      ∀ K : Set E, IsCompact K → Convex ℝ K → μ K=1 → pairVarCap μ L≤pairVarCap μ K := by
  let family : Set (Set E) := {K | IsCompact K ∧ Convex ℝ K ∧ μ K=1 ∧ (∫ x in K, x ∂μ)=0}
  let vals := pairVarCap μ '' family
  let M := sInf vals
  obtain ⟨K₀,hK₀,hc₀,hv₀⟩ := hExists
  obtain ⟨K₁,hK₁,hc₁,hv₁,hz₁,_⟩ := exists_centered_compact_same_variance μ hK₀ hc₀ hv₀
  have hne : vals.Nonempty := ⟨pairVarCap μ K₁,K₁,⟨hK₁,hc₁,hv₁,hz₁⟩,rfl⟩
  have hb : BddBelow vals := ⟨0,by rintro _ ⟨K,⟨hK,_,hV,_⟩,rfl⟩; exact pairVarCap_nonneg μ hK hV⟩
  let a : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have ha (n : ℕ) : 0<a n := by dsimp [a]; positivity
  have hM (n : ℕ) : ∃ K : Set E, K∈family ∧ pairVarCap μ K < M+a n := by
    have ht : sInf vals < M+a n := lt_add_of_pos_right _ (ha n)
    obtain ⟨_,⟨K,hm,rfl⟩,h⟩ := exists_lt_of_csInf_lt hne ht
    exact ⟨K,hm,h⟩
  choose K hK hUpper using hM
  have hLower (n : ℕ) : M≤pairVarCap μ (K n) := csInf_le hb ⟨K n,hK n,rfl⟩
  have hat : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hMt : Tendsto (fun n=> M+a n) atTop (𝓝 M) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=M)).add hat
  have hLim : Tendsto (fun n => pairVarCap μ (K n)) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMt hLower
      (fun n => (hUpper n).le)
  obtain ⟨C,hC⟩ := hLim.bddAbove_range
  let S : ℕ → TopologicalSpace.NonemptyCompacts E := fun n =>
    ⟨⟨K n,(hK n).1⟩,by
      by_contra hh
      change ¬(K n).Nonempty at hh
      have he := Set.not_nonempty_iff_eq_empty.mp hh
      have hv := (hK n).2.2.1
      change μ (K n)=1 at hv
      rw [he,measure_empty] at hv
      exact zero_ne_one hv⟩
  have hvReal (n : ℕ) : μ.real (S n : Set E)=1 := by
    change μ.real (K n)=1
    simp [measureReal_def,(hK n).2.2.1]
  have hObj (n : ℕ) : Stein28StableMoments.pairVariance μ (S n : Set E) =
      pairVarCap μ (K n) := pairVariance_eq_pairVarCap μ (hvReal n)
  have hLimV : Tendsto (fun n => Stein28StableMoments.pairVariance μ (S n : Set E)) atTop (𝓝 M) := by
    simpa only [hObj] using hLim
  let D := (1+(2:ℝ)^(2*Module.finrank ℝ E+2))*C
  have hMoment (n : ℕ) : Stein28ConvexRadius.secondIntegral μ (S n : Set E)/1≤D := by
    rw [div_one]
    exact (centered_second_le_variance μ (hK n).1 (hK n).2.1 (hK n).2.2.1 (hK n).2.2.2).trans
      (mul_le_mul_of_nonneg_left (hC (mem_range_self n)) (by positivity))
  obtain ⟨L,hLc,hLv,hL0,hLV,_,_,_⟩ := centered_convex_subseq_preserves_variance μ S
    (fun n => (hK n).2.1) (fun n => (hK n).2.2.2) 1 (by norm_num) hvReal hd D hMoment M hLimV
  have hvL : μ (L : Set E)=1 := by
    have h := congrArg ENNReal.ofReal hLv
    simpa only [measureReal_def,ENNReal.ofReal_toReal
      (L.isCompact.measure_lt_top (μ:=μ)).ne,ENNReal.ofReal_one] using h
  rw [pairVariance_eq_pairVarCap μ hLv] at hLV
  refine ⟨L,L.isCompact,hLc,hvL,hL0,?_⟩
  intro A hA hcA hvA
  obtain ⟨A',hA',hcA',hvA',hzA',he⟩ := exists_centered_compact_same_variance μ hA hcA hvA
  rw [hLV,← he]
  exact csInf_le hb ⟨A',⟨hA',hcA',hvA',hzA'⟩,rfl⟩

theorem evariance_eq_ofReal_pairVarCap {K : Set E} (hK : IsCompact K) (hvol : μ K=1) :
    evariance (fun p : E×E => dist p.1 p.2) ((μ.restrict K).prod (μ.restrict K)) =
      ENNReal.ofReal (pairVarCap μ K) := by
  rw [Measure.prod_restrict,evariance_eq_lintegral_ofReal]
  have hcont : Continuous (fun z : E×E => (dist z.1 z.2-pairFirst μ K)^2) :=
    ((continuous_fst.dist continuous_snd).sub continuous_const).pow 2
  have hI := hcont.continuousOn.integrableOn_compact (hK.prod hK : IsCompact (K×ˢ K))
    (μ:=(μ.prod μ))
  change (∫⁻ p, ENNReal.ofReal ((dist p.1 p.2-pairFirst μ K)^2)
      ∂((μ.prod μ).restrict (K×ˢ K))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]
  have h := pair_centered_square_integral μ hK hvol 1 (pairFirst μ K)
  simp only [one_mul,one_pow] at h
  rw [h]
  congr 1
  unfold pairVarCap
  ring

/-- The true extended distance variance attains its minimum over all
measurable convex sets of Haar mass one, at a compact centered convex set. -/
theorem convex_attains_extended_distance_variance
    (hd : 0<Module.finrank ℝ E)
    (hExists : ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ μ K=1) :
    ∃ L : Set E, IsCompact L ∧ Convex ℝ L ∧ μ L=1 ∧ (∫ x in L, x ∂μ)=0 ∧
      ∀ K : Set E, MeasurableSet K → Convex ℝ K → μ K=1 →
      evariance (fun p : E×E => dist p.1 p.2) ((μ.restrict L).prod (μ.restrict L)) ≤
      evariance (fun p : E×E => dist p.1 p.2) ((μ.restrict K).prod (μ.restrict K)) := by
  obtain ⟨L,hL,hcL,hvL,hzL,hmin⟩ := convex_compact_attains_pairVarCap μ hd hExists
  refine ⟨L,hL,hcL,hvL,hzL,?_⟩
  intro K hmK hcK hvK
  obtain ⟨hK,hc,hvol,hrs⟩ := Stein28ConvexSelection.compact_convex_closure_of_pos_finite_measure μ hcK hmK
    (by simp [hvK]) (by simp [hvK])
  rw [← hrs,evariance_eq_ofReal_pairVarCap μ hL hvL,evariance_eq_ofReal_pairVarCap μ hK (hvol.trans hvK)]
  exact ENNReal.ofReal_le_ofReal (hmin _ hK hc (hvol.trans hvK))

#print axioms convex_compact_attains_pairVarCap
#print axioms convex_attains_extended_distance_variance
end Stein28ConvexAttains
/- SPDX-License-Identifier: MIT -/
namespace Stein28ConvexAttains
open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

lemma exists_compact_convex_mass_one (hd : 0<Module.finrank ℝ E) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ μ K=1 := by
  let U := Metric.closedBall (0:E) 1
  let v := μ U
  have hv0 : v≠0 := (measure_closedBall_pos μ 0 (by norm_num)).ne'
  have hvT : v≠∞ := (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hv : 0<v.toReal := ENNReal.toReal_pos hv0 hvT
  let r : ℝ := (v.toReal⁻¹) ^ ((Module.finrank ℝ E : ℝ)⁻¹)
  have hr : 0<r := Real.rpow_pos_of_pos (by positivity) _
  have hdR : (Module.finrank ℝ E : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hp : r ^ Module.finrank ℝ E = v.toReal⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hdR,
      Real.rpow_one]
  refine ⟨Metric.closedBall (0:E) r,isCompact_closedBall _ _,convex_closedBall _ _,?_⟩
  have he := addHaar_closedBall_mul_of_pos μ (0:E) hr 1
  rw [mul_one,hp] at he
  rw [he,ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hvT,ENNReal.inv_mul_cancel hv0 hvT]

/-- For positive finite prescribed Haar volume, a compact convex region
attains the minimum of the variance of distance between independent uniform
points, among all measurable convex regions of that volume. -/
theorem prescribed_volume_convex_attains_extended_distance_variance
    (hd : 0<Module.finrank ℝ E) (v : ℝ≥0∞) (hv0 : 0<v) (hvT : v<∞) :
    ∃ L : Set E, IsCompact L ∧ Convex ℝ L ∧ μ L=v ∧
      ∀ K : Set E, MeasurableSet K → Convex ℝ K → μ K=v →
      let ξL := v⁻¹ • μ.restrict L
      let ξK := v⁻¹ • μ.restrict K
      evariance (fun p : E×E => dist p.1 p.2) (ξL.prod ξL) ≤
      evariance (fun p : E×E => dist p.1 p.2) (ξK.prod ξK) := by
  let cap : Measure E := v⁻¹ • μ
  have hInv0 : v⁻¹ ≠ 0 := by simp [hvT.ne]
  have hInvT : v⁻¹ ≠ ∞ := by simp [hv0.ne']
  let hcap : Measure.IsAddHaarMeasure cap := Measure.IsAddHaarMeasure.smul μ hInv0 hInvT
  have hvM (K : Set E) : cap K=1 ↔ μ K=v := by
    change v⁻¹*μ K=1 ↔ μ K=v
    constructor
    · intro h
      calc
        μ K = v * (v⁻¹*μ K) := by rw [← mul_assoc,ENNReal.mul_inv_cancel hv0.ne' hvT.ne,one_mul]
        _ = v := by rw [h,mul_one]
    · intro h
      rw [h,ENNReal.inv_mul_cancel hv0.ne' hvT.ne]
  obtain ⟨L,hLc,hLconv,hLv,_,hmin⟩ := convex_attains_extended_distance_variance cap hd
    (exists_compact_convex_mass_one cap hd)
  refine ⟨L,hLc,hLconv,(hvM L).mp hLv,?_⟩
  intro K hm hc hv
  have h := hmin K hm hc ((hvM K).mpr hv)
  simpa only [cap,Measure.restrict_smul] using h

#print axioms prescribed_volume_convex_attains_extended_distance_variance
end Stein28ConvexAttains
