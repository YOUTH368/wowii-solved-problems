import UniqueVerifiedCoupledGamma
import UniqueSphereIsotropy
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Filter MeasureTheory
open scoped Topology ENNReal Interval InnerProductSpace
noncomputable section
namespace DistanceVariancePolar

theorem integral_unit_translate (f : ℝ → ℝ) (u : ℝ) :
    (∫ x in (0:ℝ)..1, f (u+x)) = ∫ x in u..u+1, f x := by
  simpa only [add_zero] using (intervalIntegral.integral_comp_add_left (a:=0) (b:=1) f u)

theorem kernelWindow_translate_unit (K : ℝ × ℝ → ℝ) (u : ℝ) :
    kernelWindow K u u = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, K (u+x,u+y) := by
  unfold kernelWindow unitWindow
  rw [← integral_unit_translate (fun s => ∫ t in u..u+1, K (s,t)) u]
  exact intervalIntegral.integral_congr fun x _ => (integral_unit_translate (fun t => K (u+x,t)) u).symm

/-- Integrate a separated common-window increment bound for a continuous
kernel. No differentiation of the pointwise bound is required. -/
theorem kernelWindow_diag_sub_le_separable {K : ℝ×ℝ → ℝ}
    (hK : Continuous K) {r : ℝ → ℝ} (hr : Continuous r) (u h C : ℝ)
    (hinc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      K (u+h+x,u+h+y) ≤ K (u+x,u+y) +
        C*((r (u+h+x)-r (u+x))+(r (u+h+y)-r (u+y)))) :
    kernelWindow K (u+h) (u+h) - kernelWindow K u u ≤
      2*C*(unitWindow r (u+h)-unitWindow r u) := by
  let f (x : ℝ) := r (u+h+x)-r (u+x)
  let A (x y : ℝ) := K (u+h+x,u+h+y)
  let B (x y : ℝ) := K (u+x,u+y)
  have hf : Continuous f := by unfold f; fun_prop
  have hA : Continuous (Function.uncurry A) := by
    unfold A Function.uncurry
    exact hK.comp (by fun_prop)
  have hB : Continuous (Function.uncurry B) := by
    unfold B Function.uncurry
    exact hK.comp (by fun_prop)
  have hci (G : ℝ → ℝ → ℝ) (hG : Continuous (Function.uncurry G)) :
      Continuous (fun x => ∫ y in (0:ℝ)..1, G x y) := by
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ)) (f := G) hG (isCompact_Icc (a := (0:ℝ)) (b := 1))
    simpa only [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] using h
  have hΔ : (∫ x in (0:ℝ)..1, f x) = unitWindow r (u+h)-unitWindow r u := by
    dsimp [f]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x => r (u+h+x))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun x => r (u+x))).intervalIntegrable 0 1),
      integral_unit_translate r (u+h), integral_unit_translate r u]
    rfl
  have hinner (x : ℝ) (hx : x ∈ Icc 0 1) :
      (∫ y in (0:ℝ)..1, A x y) ≤ (∫ y in (0:ℝ)..1, B x y)+
        C*(f x+(∫ y in (0:ℝ)..1, f y)) := by
    have ha : Continuous (A x) := hA.comp (by fun_prop : Continuous (fun y : ℝ => (x,y)))
    have hb : Continuous (B x) := hB.comp (by fun_prop : Continuous (fun y : ℝ => (x,y)))
    have hc : Continuous (fun y : ℝ => C*(f x+f y)) := by fun_prop
    have hi := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) zero_le_one
      (ha.intervalIntegrable 0 1) ((hb.add hc).intervalIntegrable 0 1)
      (fun y hy => hinc x hx y hy)
    change (∫ y in (0:ℝ)..1, A x y) ≤ ∫ y in (0:ℝ)..1, B x y+C*(f x+f y) at hi
    rw [intervalIntegral.integral_add (μ:=(volume : Measure ℝ)) (hb.intervalIntegrable 0 1) (hc.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hf.intervalIntegrable 0 1)] at hi
    simpa using hi
  have hbc : Continuous (fun x => (∫ y in (0:ℝ)..1, B x y)+
        C*(f x+(∫ y in (0:ℝ)..1, f y))) :=
    (hci B hB).add ((hf.add continuous_const).const_mul C)
  have hi := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) zero_le_one ((hci A hA).intervalIntegrable 0 1)
    (hbc.intervalIntegrable 0 1) hinner
  have he : (∫ x in (0:ℝ)..1, (∫ y in (0:ℝ)..1, B x y)+C*(f x+(∫ y in (0:ℝ)..1, f y))) =
      kernelWindow K u u+2*C*(unitWindow r (u+h)-unitWindow r u) := by
    have hc : Continuous (fun x : ℝ => C*(f x+(∫ y in (0:ℝ)..1, f y))) := by fun_prop
    rw [intervalIntegral.integral_add (μ:=(volume : Measure ℝ))
      ((hci B hB).intervalIntegrable 0 1) (hc.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf.intervalIntegrable 0 1) intervalIntegrable_const,
      kernelWindow_translate_unit K u]
    change _ = (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, B x y) + _
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, hΔ]
    ring
  rw [he] at hi
  rw [kernelWindow_translate_unit K (u+h)]
  exact sub_le_iff_le_add'.2 hi

theorem upper_deriv_from_right_increment {M T : ℝ → ℝ} {u m r C : ℝ}
    (hM : HasDerivAt M m u) (hT : HasDerivAt T r u)
    (hinc : ∀ h > 0, M (u+h)-M u ≤ C*(T (u+h)-T u)) :
    m ≤ C*r := by
  have hleft := hM.tendsto_slope_zero_right
  have hright := hT.tendsto_slope_zero_right.const_mul C
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [smul_eq_mul]
  calc
    _ ≤ h⁻¹*(C*(T (u+h)-T u)) := mul_le_mul_of_nonneg_left (hinc h hp) (inv_nonneg.mpr hp.le)
    _ = _ := by ring

theorem relativeRadiusGap_le {a r s R : ℝ}
    (ha : 0 < a) (har : a ≤ r) (has : a ≤ s) (hrR : r ≤ R) (hsR : s ≤ R) :
    |r-s|/(r+s) ≤ (R-a)/(R+a) := by
  have hr : 0 < r := ha.trans_le har
  have hs : 0 < s := ha.trans_le has
  have hR : 0 < R := hr.trans_le hrR
  apply (div_le_div_iff₀ (by positivity : 0 < r+s) (by positivity : 0 < R+a)).mpr
  rcases le_total r s with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_le_mul hsR har (show 0 ≤ a by positivity) (show 0 ≤ R by positivity)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_le_mul hrR has (show 0 ≤ a by positivity) (show 0 ≤ R by positivity)]

theorem relativeRadiusGap_mono_ratio {r s r' s' : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hr : s ≤ r) (hr' : s' ≤ r')
    (h : r'/s' ≤ r/s) :
    (r'-s')/(r'+s') ≤ (r-s)/(r+s) := by
  have q := (div_le_div_iff₀ hs' hs).mp h
  apply (div_le_div_iff₀ (by linarith : 0 < r'+s') (by linarith : 0 < r+s)).mpr
  nlinarith only [q]

/-- Increasing the common volume coordinate contracts relative radial
gaps at a fixed pair of offsets. -/
theorem relativeRadiusGap_commonWindow {u h x y p : ℝ}
    (hu : 0 < u) (hh : 0 ≤ h) (hy : 0 ≤ y) (hxy : y ≤ x) (hp : 0 ≤ p) :
    ((u+h+x)^p-(u+h+y)^p)/((u+h+x)^p+(u+h+y)^p) ≤
      ((u+x)^p-(u+y)^p)/((u+x)^p+(u+y)^p) := by
  have h1 : 0 < u+y := by linarith
  have h2 : 0 < u+h+y := by linarith
  have h3 : 0 ≤ u+x := by linarith
  have h4 : 0 ≤ u+h+x := by linarith
  have qr : (u+h+x)/(u+h+y) ≤ (u+x)/(u+y) := by
    apply (div_le_div_iff₀ h2 h1).mpr
    nlinarith only [mul_nonneg hh (sub_nonneg.mpr hxy)]
  apply relativeRadiusGap_mono_ratio (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)
    (Real.rpow_le_rpow h1.le (by linarith) hp) (Real.rpow_le_rpow h2.le (by linarith) hp)
  rw [← Real.div_rpow h4 h2.le,← Real.div_rpow h3 h1.le]
  exact Real.rpow_le_rpow (div_nonneg h4 h2.le) qr hp


theorem relativeRadiusGap_commonWindow_abs {u h x y p : ℝ}
    (hu : 0 < u) (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    |(u+h+x)^p-(u+h+y)^p|/((u+h+x)^p+(u+h+y)^p) ≤
      |(u+x)^p-(u+y)^p|/((u+x)^p+(u+y)^p) := by
  rcases le_total y x with hxy | hyx
  · have h₁ : (u+y)^p ≤ (u+x)^p := Real.rpow_le_rpow (by linarith) (by linarith) hp
    have h₂ : (u+h+y)^p ≤ (u+h+x)^p := Real.rpow_le_rpow (by linarith) (by linarith) hp
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact relativeRadiusGap_commonWindow hu hh hy hxy hp
  · have h₁ : (u+x)^p ≤ (u+y)^p := Real.rpow_le_rpow (by linarith) (by linarith) hp
    have h₂ : (u+h+x)^p ≤ (u+h+y)^p := Real.rpow_le_rpow (by linarith) (by linarith) hp
    rw [abs_sub_comm ((u+h+x)^p), abs_sub_comm ((u+x)^p),
      abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂),
      add_comm ((u+h+x)^p),add_comm ((u+x)^p)]
    exact relativeRadiusGap_commonWindow hu hh hx hyx hp

def angularGapFactor (t z : ℝ) : ℝ :=
  Real.sqrt ((1-z)/2+t^2*((1+z)/2))

theorem angularGapFactor_mono {a b z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hz : -1 ≤ z) :
    angularGapFactor a z ≤ angularGapFactor b z := by
  unfold angularGapFactor
  exact Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha hab 2) (show 0 ≤ (1+z)/2 by linarith)) _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_pair_eq_angularGapFactor {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ‖r • x-s • y‖ = (r+s)*angularGapFactor (|r-s|/(r+s)) ⟪x,y⟫_ℝ := by
  let z := ⟪x,y⟫_ℝ
  have hz : |z| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq (by rw [hx, hy, one_mul])
  have hP : 0 < r+s := by positivity
  have hA : 0 ≤ (1-z)/2+(|r-s|/(r+s))^2*((1+z)/2) := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp hz
    exact add_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hP.le (Real.sqrt_nonneg _))).mp
  change ‖r • x-s • y‖^2 = ((r+s)*Real.sqrt ((1-z)/2+(|r-s|/(r+s))^2*((1+z)/2)))^2
  rw [mul_pow, Real.sq_sqrt hA, norm_sub_sq_real,
    norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le,
    hx, hy, real_inner_smul_left, real_inner_smul_right, div_pow, sq_abs]
  field_simp
  ring

theorem norm_pair_commonWindow_increment {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {r s r' s' δ : ℝ} (hr : 0 < r) (hs : 0 < s) (hrr : r ≤ r') (hss : s ≤ s')
    (hgap : |r'-s'|/(r'+s') ≤ |r-s|/(r+s)) (hδ : |r-s|/(r+s) ≤ δ) :
    ‖r' • x-s' • y‖ ≤ ‖r • x-s • y‖ +
      angularGapFactor δ ⟪x,y⟫_ℝ * ((r'-r)+(s'-s)) := by
  have hr' := hr.trans_le hrr
  have hs' := hs.trans_le hss
  have hnon : 0 ≤ (r'-r)+(s'-s) := by linarith
  have hz : -1 ≤ ⟪x,y⟫_ℝ :=
    (abs_le.mp ((abs_real_inner_le_norm _ _).trans_eq (by rw [hx,hy,one_mul]))).1
  have hgap' := angularGapFactor_mono (by positivity) hgap hz
  have hδ' := angularGapFactor_mono (by positivity) hδ hz
  rw [norm_pair_eq_angularGapFactor hx hy hr hs,
    norm_pair_eq_angularGapFactor hx hy hr' hs']
  calc
    _ ≤ (r'+s')*angularGapFactor (|r-s|/(r+s)) ⟪x,y⟫_ℝ :=
      mul_le_mul_of_nonneg_left hgap' (by positivity)
    _ = (r+s)*angularGapFactor (|r-s|/(r+s)) ⟪x,y⟫_ℝ +
        angularGapFactor (|r-s|/(r+s)) ⟪x,y⟫_ℝ * ((r'-r)+(s'-s)) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hδ' hnon) _

#print axioms norm_pair_commonWindow_increment

section Ambient
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def angularGapAverage (δ : ℝ) : ℝ :=
  ∫ p : E × E, angularGapFactor δ ⟪p.1,p.2⟫_ℝ ∂(sphereAmbientLaw E).prod (sphereAmbientLaw E)

theorem thinAngular_ambientBridge (s t : ℝ) :
    angularVolumeKernel E s t =
      ∫ p : E×E, ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • p.1-
        t^((Module.finrank ℝ E : ℝ)⁻¹) • p.2‖ ∂(sphereAmbientLaw E).prod (sphereAmbientLaw E) := by
  let _ := sphereLaw_probability E
  let f : E×E → ℝ := fun p => ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • p.1-
      t^((Module.finrank ℝ E : ℝ)⁻¹) • p.2‖
  have hf : Continuous f := by unfold f; fun_prop
  rw [sphereAmbientLaw, Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    integral_map (measurable_subtype_coe.prodMap measurable_subtype_coe).aemeasurable hf.aestronglyMeasurable]
  exact (integral_prod _ angularVolumeKernel_integrable).symm

theorem angularVolumeKernel_commonWindow_upper {u h x y : ℝ}
    (hu : 0 < u) (hh : 0 ≤ h) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    let ρ := fun t : ℝ => t^((Module.finrank ℝ E : ℝ)⁻¹)
    let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
    angularVolumeKernel E (u+h+x) (u+h+y) ≤ angularVolumeKernel E (u+x) (u+y) +
      angularGapAverage E δ * ((ρ (u+h+x)-ρ (u+x))+(ρ (u+h+y)-ρ (u+y))) := by
  let μ := sphereAmbientLaw E
  let _ := sphereAmbientLaw_probability E
  let ν := μ.prod μ
  let a := ((Module.finrank ℝ E : ℝ)⁻¹)
  let ρ : ℝ → ℝ := fun t => t^a
  let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
  let r := ρ (u+x)
  let s := ρ (u+y)
  let r' := ρ (u+h+x)
  let s' := ρ (u+h+y)
  let Δ := (r'-r)+(s'-s)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hunit := sphereAmbientLaw_ae_unit E
  have hunitProd : ∀ᵐ p : E×E ∂ν, ‖p.1‖=1 ∧ ‖p.2‖=1 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hunit,
      measurePreserving_snd.quasiMeasurePreserving.ae hunit] with p hp hq
    exact ⟨hp,hq⟩
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith [hx.1]) _
  have hs : 0 < s := Real.rpow_pos_of_pos (by linarith [hy.1]) _
  have hrr : r ≤ r' := Real.rpow_le_rpow (by linarith [hx.1]) (by linarith) ha
  have hss : s ≤ s' := Real.rpow_le_rpow (by linarith [hy.1]) (by linarith) ha
  have hg : |r'-s'|/(r'+s') ≤ |r-s|/(r+s) :=
    relativeRadiusGap_commonWindow_abs hu hh hx.1 hy.1 ha
  have hδ : |r-s|/(r+s) ≤ δ := relativeRadiusGap_le (Real.rpow_pos_of_pos hu _)
    (Real.rpow_le_rpow hu.le (by linarith [hx.1]) ha)
    (Real.rpow_le_rpow hu.le (by linarith [hy.1]) ha)
    (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) ha)
    (Real.rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) ha)
  have hI (b c : ℝ) :
      Integrable (fun p : E×E => ‖b • p.1-c • p.2‖) ν := by
    apply (integrable_const (|b|+|c|)).mono' (by fun_prop)
    filter_upwards [hunitProd] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,norm_smul,hp.1,hp.2,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs])
  have hG : Integrable (fun p : E×E => angularGapFactor δ ⟪p.1,p.2⟫_ℝ) ν := by
    apply (integrable_const (Real.sqrt (1+δ^2))).mono' (by unfold angularGapFactor; fun_prop)
    filter_upwards [hunitProd] with p hp
    have hz : |⟪p.1,p.2⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [hp.1,hp.2,mul_one])
    rw [angularGapFactor, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact add_le_add (by linarith [(abs_le.mp hz).1])
      ((mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hz).2] : (1+⟪p.1,p.2⟫_ℝ)/2 ≤ 1)
        (sq_nonneg δ)).trans_eq (mul_one _))
  have hhI := integral_mono_ae (hI r' s') ((hI r s).add (hG.mul_const Δ)) (by
    filter_upwards [hunitProd] with p hp
    exact norm_pair_commonWindow_increment hp.1 hp.2 hr hs hrr hss hg hδ)
  change (∫ p : E×E, ‖r' • p.1-s' • p.2‖ ∂ν) ≤
    ∫ p : E×E, ‖r • p.1-s • p.2‖+angularGapFactor δ ⟪p.1,p.2⟫_ℝ * Δ ∂ν at hhI
  rw [integral_add (hI r s) (hG.mul_const Δ), integral_mul_const] at hhI
  simpa only [angularGapAverage, thinAngular_ambientBridge, ρ, r, s, r', s', Δ, ν, μ] using hhI

end Ambient
#print axioms angularVolumeKernel_commonWindow_upper

theorem unitWindow_deriv_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (unitWindow f) (f (u+1)-f u) u := by
  let G (v : ℝ) := ∫ t in (0:ℝ)..v, f t
  have hG (v : ℝ) : HasDerivAt G (f v) v :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h := ((hG (u+1)).comp_add_const u 1).sub (hG u)
  have he : (fun v => G (v+1)-G v) = unitWindow f := by
    funext v
    exact intervalIntegral.integral_interval_sub_left (μ:=(volume : Measure ℝ)) (hf.intervalIntegrable 0 (v+1))
      (hf.intervalIntegrable 0 v)
  change HasDerivAt (fun v => G (v+1)-G v) _ _ at h
  rwa [he] at h

section ThinActual
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem angularWindow_deriv_upper {u : ℝ} (hu : 0 < u) :
    let ρ := fun t : ℝ => t^((Module.finrank ℝ E : ℝ)⁻¹)
    let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
    deriv (fun v => kernelWindow (fun p => angularVolumeKernel E p.1 p.2) v v) u ≤
      2*angularGapAverage E δ*(ρ (u+1)-ρ u) := by
  let ρ : ℝ → ℝ := fun t => t^((Module.finrank ℝ E : ℝ)⁻¹)
  let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
  let K : ℝ×ℝ → ℝ := fun p => angularVolumeKernel E p.1 p.2
  have hK : Continuous K := continuous_angularVolumeKernel E
  have hρ : Continuous ρ := Real.continuous_rpow_const (by positivity)
  have hM := kernelWindow_diagonal_hasDerivAt hK
    (fun s t => angularVolumeKernel_symmetric (E:=E) s t) u
  have hT := unitWindow_deriv_of_continuous hρ u
  rw [hM.deriv]
  refine upper_deriv_from_right_increment hM hT (C:=2*angularGapAverage E δ) ?_
  intro h hh
  exact kernelWindow_diag_sub_le_separable hK hρ u h (angularGapAverage E δ)
    (fun x hx y hy => angularVolumeKernel_commonWindow_upper E hu hh.le hx hy)

theorem shell_pair_mean_thin_deriv_upper {u : ℝ} (hu : 0 < u) :
    let ρ := fun t : ℝ => t^((Module.finrank ℝ E : ℝ)⁻¹)
    let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
    deriv (fun v => VarianceCut.innerSpaceMean (volumeShellMeasure E v (v+1))
      (volumeShellMeasure E v (v+1))) u ≤
      2*angularGapAverage E δ*(ρ (u+1)-ρ u) := by
  have hEq :
      (fun v => VarianceCut.innerSpaceMean (volumeShellMeasure E v (v+1))
        (volumeShellMeasure E v (v+1))) =ᶠ[𝓝 u]
      fun v => kernelWindow (fun p => angularVolumeKernel E p.1 p.2) v v := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    exact shell_pair_mean_volume_coordinates E hv.le
  rw [hEq.deriv_eq]
  exact angularWindow_deriv_upper E hu

end ThinActual
#print axioms shell_pair_mean_thin_deriv_upper
#print axioms kernelWindow_diag_sub_le_separable
#print axioms upper_deriv_from_right_increment
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem angularGapAverage_upper {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hscalar : ∀ x : ℝ, |x| ≤ 1 →
      (Real.sqrt (1+x)+Real.sqrt (1-x))/2 ≤ 1-x^2/8) :
    let c := (1-δ^2)/(1+δ^2)
    angularGapAverage E δ ≤ Real.sqrt ((1+δ^2)/2)*
      (1-c^2/8*(Module.finrank ℝ E : ℝ)⁻¹) := by
  let c := (1-δ^2)/(1+δ^2)
  let A := (1+δ^2)/2
  have hD : 0 < 1+δ^2 := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hδ2 : δ^2 ≤ 1 := (pow_le_pow_left₀ hδ₀ hδ₁ 2).trans_eq (by norm_num)
  have hc₀ : 0 ≤ c := div_nonneg (sub_nonneg.mpr hδ2) hD.le
  have hc₁ : c ≤ 1 := (div_le_iff₀ hD).2 (by nlinarith [sq_nonneg δ])
  let μ := sphereAmbientLaw E
  let ν := μ.prod μ
  let Z : E×E → ℝ := fun p => ⟪p.1,p.2⟫_ℝ
  have hZ : Measurable Z := by unfold Z; fun_prop
  have he (z : ℝ) : angularGapFactor δ z = Real.sqrt A * Real.sqrt (1-c*z) := by
    rw [← Real.sqrt_mul hA]
    unfold angularGapFactor A c
    congr 1
    field_simp
    ring
  have hSym : (∫ p, Real.sqrt (1-c*Z p) ∂ν) = ∫ p, Real.sqrt (1+c*Z p) ∂ν := by
    have hh := congrArg (fun ρ : Measure ℝ => ∫ z, Real.sqrt (1+c*z) ∂ρ)
      (sphere_product_inner_symmetric E)
    change (∫ z, Real.sqrt (1+c*z) ∂ν.map (fun p => -Z p)) =
      ∫ z, Real.sqrt (1+c*z) ∂ν.map Z at hh
    have hZ' : Measurable (fun p : E×E => -Z p) := hZ.neg
    have hG : Continuous (fun z : ℝ => Real.sqrt (1+c*z)) := by fun_prop
    rw [integral_map (f := fun z : ℝ => Real.sqrt (1+c*z)) hZ'.aemeasurable hG.aestronglyMeasurable,
      integral_map (f := fun z : ℝ => Real.sqrt (1+c*z)) hZ.aemeasurable hG.aestronglyMeasurable] at hh
    simpa only [mul_neg, sub_eq_add_neg] using hh
  change (∫ p, angularGapFactor δ (Z p) ∂ν) ≤ _
  simp_rw [he, integral_const_mul, hSym]
  exact mul_le_mul_of_nonneg_left (sphere_product_sqrt_tangent E c hc₀ hc₁ hscalar)
    (Real.sqrt_nonneg _)

theorem angularVolumeKernel_gap_upper {u s t : ℝ}
    (hu : 0 < u) (hs : s ∈ Icc u (u+1)) (ht : t ∈ Icc u (u+1)) :
    let ρ := fun x : ℝ => x^((Module.finrank ℝ E : ℝ)⁻¹)
    let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
    angularVolumeKernel E s t ≤ (ρ s+ρ t)*angularGapAverage E δ := by
  let μ := sphereAmbientLaw E
  let _ := sphereAmbientLaw_probability E
  let ν := μ.prod μ
  let a := ((Module.finrank ℝ E : ℝ)⁻¹)
  let ρ : ℝ → ℝ := fun t => t^a
  let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs₀ : 0 < s := hu.trans_le hs.1
  have ht₀ : 0 < t := hu.trans_le ht.1
  have hr : 0 < ρ s := Real.rpow_pos_of_pos hs₀ _
  have hq : 0 < ρ t := Real.rpow_pos_of_pos ht₀ _
  have hδ : |ρ s-ρ t|/(ρ s+ρ t) ≤ δ :=
    relativeRadiusGap_le (Real.rpow_pos_of_pos hu _)
      (Real.rpow_le_rpow hu.le hs.1 ha) (Real.rpow_le_rpow hu.le ht.1 ha)
      (Real.rpow_le_rpow hs₀.le hs.2 ha) (Real.rpow_le_rpow ht₀.le ht.2 ha)
  have hunit := sphereAmbientLaw_ae_unit E
  have hunitProd : ∀ᵐ p : E×E ∂ν, ‖p.1‖=1 ∧ ‖p.2‖=1 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hunit,
      measurePreserving_snd.quasiMeasurePreserving.ae hunit] with p hp hq
    exact ⟨hp,hq⟩
  have hI : Integrable (fun p : E×E => ‖ρ s • p.1-ρ t • p.2‖) ν := by
    apply (integrable_const (ρ s+ρ t)).mono' (by fun_prop)
    filter_upwards [hunitProd] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,norm_smul,hp.1,hp.2,mul_one,mul_one,
      Real.norm_of_nonneg hr.le,Real.norm_of_nonneg hq.le])
  have hG : Integrable (fun p : E×E => angularGapFactor δ ⟪p.1,p.2⟫_ℝ) ν := by
    apply (integrable_const (Real.sqrt (1+δ^2))).mono' (by unfold angularGapFactor; fun_prop)
    filter_upwards [hunitProd] with p hp
    have hz : |⟪p.1,p.2⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [hp.1,hp.2,mul_one])
    rw [angularGapFactor, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact add_le_add (by linarith [(abs_le.mp hz).1])
      ((mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hz).2] : (1+⟪p.1,p.2⟫_ℝ)/2 ≤ 1)
        (sq_nonneg δ)).trans_eq (mul_one _))
  have hi := integral_mono_ae hI (hG.const_mul (ρ s+ρ t)) (by
    filter_upwards [hunitProd] with p hp
    have hz : -1 ≤ ⟪p.1,p.2⟫_ℝ := (abs_le.mp
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [hp.1,hp.2,mul_one]))).1
    change ‖ρ s • p.1-ρ t • p.2‖ ≤ (ρ s+ρ t)*angularGapFactor δ ⟪p.1,p.2⟫_ℝ
    rw [norm_pair_eq_angularGapFactor hp.1 hp.2 hr hq]
    exact mul_le_mul_of_nonneg_left (angularGapFactor_mono (by positivity) hδ hz) (by positivity))
  rw [integral_const_mul] at hi
  simpa only [thinAngular_ambientBridge, angularGapAverage, ρ,a,δ,ν,μ] using hi

theorem shell_pair_mean_thin_upper {u : ℝ} (hu : 0 < u) :
    let ρ := fun t : ℝ => t^((Module.finrank ℝ E : ℝ)⁻¹)
    let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
    innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) ≤
      2*angularGapAverage E δ*unitWindow ρ u := by
  let ρ : ℝ → ℝ := fun t => t^((Module.finrank ℝ E : ℝ)⁻¹)
  let δ := (ρ (u+1)-ρ u)/(ρ (u+1)+ρ u)
  let C := angularGapAverage E δ
  let K : ℝ×ℝ → ℝ := fun p => angularVolumeKernel E p.1 p.2
  have hK : Continuous K := continuous_angularVolumeKernel E
  have hρ : Continuous ρ := Real.continuous_rpow_const (by positivity)
  have hC (s : ℝ) : Continuous (fun t => (ρ s+ρ t)*C) :=
    (continuous_const.add hρ).mul_const C
  have hlen : u ≤ u+1 := by linarith
  have hinner (s : ℝ) (hs : s ∈ Icc u (u+1)) :
      unitWindow (fun t => K (s,t)) u ≤ (ρ s+unitWindow ρ u)*C := by
    have hi := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) hlen
      ((hK.comp (by fun_prop : Continuous (fun t : ℝ => (s,t)))).intervalIntegrable u (u+1))
      ((hC s).intervalIntegrable u (u+1))
      (fun t ht => angularVolumeKernel_gap_upper E hu hs ht)
    change (∫ t in u..u+1, K (s,t)) ≤ ∫ t in u..u+1, (ρ s+ρ t)*C at hi
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const (hρ.intervalIntegrable u (u+1)),
      intervalIntegral.integral_const] at hi
    simpa only [add_sub_cancel_left, smul_eq_mul, one_mul, unitWindow] using hi
  have hU : Continuous (fun s => (ρ s+unitWindow ρ u)*C) :=
    (hρ.add continuous_const).mul_const C
  have hi := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) hlen
    ((continuous_unitWindow_kernel K hK u).intervalIntegrable u (u+1))
    (hU.intervalIntegrable u (u+1)) hinner
  change (∫ s in u..u+1, unitWindow (fun t => K (s,t)) u) ≤
    ∫ s in u..u+1, (ρ s+unitWindow ρ u)*C at hi
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hρ.intervalIntegrable u (u+1)) intervalIntegrable_const,
    intervalIntegral.integral_const] at hi
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hi
  rw [shell_pair_mean_volume_coordinates E hu.le]
  change kernelWindow K u u ≤ 2*C*unitWindow ρ u
  change kernelWindow K u u ≤ (unitWindow ρ u+unitWindow ρ u)*C at hi
  linarith only [hi]

#print axioms shell_pair_mean_thin_upper
#print axioms angularGapAverage_upper
#print axioms angularVolumeKernel_gap_upper
end DistanceVariancePolar
