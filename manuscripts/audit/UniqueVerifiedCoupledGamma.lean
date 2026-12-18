import UniqueMomentBase
import GeFiveAll
set_option maxHeartbeats 300000
open Set Filter Metric MeasureTheory
open scoped Topology Interval ENNReal
noncomputable section

namespace DistanceVariancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
theorem spherePotential_antipodal_radius (x : E) (r : ℝ) :
    (∫ η : sphere (0:E) 1, ‖x - (-r) • η.1‖ ∂sphereLaw E) =
      ∫ η : sphere (0:E) 1, ‖x - r • η.1‖ ∂sphereLaw E := by
  have hh := integral_map (μ := sphereLaw E) (measurable_antipodalSphere E).aemeasurable
    (f := fun η : sphere (0:E) 1 => ‖x-r • η.1‖)
    ((by fun_prop : Continuous (fun η : sphere (0:E) 1 => ‖x-r • η.1‖)).aestronglyMeasurable)
  rw [sphereLaw_antipodal] at hh
  simpa only [antipodalSphere, smul_neg, neg_smul] using hh.symm

theorem spherePotential_mono_radius (x : E) {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    (∫ η : sphere (0:E) 1, ‖x-r • η.1‖ ∂sphereLaw E) ≤
      ∫ η : sphere (0:E) 1, ‖x-R • η.1‖ ∂sphereLaw E := by
  by_cases hz : R = 0
  · have he : r = R := by linarith
    rw [he]
  have hp : 0 < R := lt_of_le_of_ne (hr.trans hR) (Ne.symm hz)
  let w := (1+r/R)/2
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : 0 ≤ 1-w := by
    have := (div_le_one hp).mpr hR
    unfold w
    linarith
  let _ := sphereLaw_probability E
  have hi (a : ℝ) : Integrable (fun η : sphere (0:E) 1 => ‖x-a • η.1‖) (sphereLaw E) := by
    apply (integrable_const (‖x‖+|a|)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun η => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, mem_sphere_zero_iff_norm.mp η.2,mul_one,Real.norm_eq_abs])
  refine (integral_mono (hi r) (((hi R).const_mul w).add ((hi (-R)).const_mul (1-w))) ?_).trans_eq ?_
  · intro η
    have he : x-r • η.1=w • (x-R • η.1)+(1-w) • (x-(-R) • η.1) := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, sub_add_sub_comm, ← add_smul, ← add_smul]
      rw [show w+(1-w)=1 by ring, one_smul]
      have hv : w*R+(1-w)*(-R)=r := by
        unfold w
        field_simp
        ring
      rw [hv]
    change ‖x-r • η.1‖ ≤ w*‖x-R • η.1‖+(1-w)*‖x-(-R) • η.1‖
    rw [he]
    exact (norm_add_le _ _).trans_eq (by simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,abs_of_nonneg hw'])
  · simp only [Pi.add_apply]
    rw [integral_add ((hi R).const_mul w) ((hi (-R)).const_mul (1-w)),integral_const_mul,
      integral_const_mul,spherePotential_antipodal_radius]
    ring

#print axioms spherePotential_mono_radius
end DistanceVariancePolar


namespace DistanceVariancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem angularVolumeKernel_integrable {s t : ℝ} :
    Integrable (fun p : sphere (0:E) 1 × sphere (0:E) 1 =>
      ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • p.1.1-t^((Module.finrank ℝ E : ℝ)⁻¹) • p.2.1‖)
      ((sphereLaw E).prod (sphereLaw E)) := by
  let _ := sphereLaw_probability E
  let : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem angularVolumeKernel_symmetric (s t : ℝ) :
    angularVolumeKernel E s t = angularVolumeKernel E t s := by
  let _ := sphereLaw_probability E
  unfold angularVolumeKernel
  rw [integral_integral_swap (angularVolumeKernel_integrable (E:=E) (s:=s) (t:=t))]
  simp_rw [norm_sub_rev]

theorem angularVolumeKernel_mono₂ (s : ℝ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    angularVolumeKernel E s t ≤ angularVolumeKernel E s T := by
  unfold angularVolumeKernel
  have h (r : ℝ) : Continuous (fun η : sphere (0:E) 1 =>
    ∫ ζ : sphere (0:E) 1, ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • η.1-r • ζ.1‖ ∂sphereLaw E) := by
    have ha : Continuous (fun η : sphere (0:E) 1 =>
      (s^((Module.finrank ℝ E : ℝ)⁻¹) • η.1,r)) := by fun_prop
    exact (spherePotential_lipschitz E).continuous.comp ha
  let _ := sphereLaw_probability E
  let : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply integral_mono
    ((h _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((h _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro η
  exact spherePotential_mono_radius _ (Real.rpow_nonneg ht _)
    (Real.rpow_le_rpow ht hT (by positivity))

theorem angularVolumeKernel_mono₁ (t : ℝ) {s S : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) :
    angularVolumeKernel E s t ≤ angularVolumeKernel E S t := by
  rw [angularVolumeKernel_symmetric s t, angularVolumeKernel_symmetric S t]
  exact angularVolumeKernel_mono₂ t hs hS

#print axioms angularVolumeKernel_mono₁
#print axioms angularVolumeKernel_mono₂
end DistanceVariancePolar


namespace DistanceVariancePolar
open scoped Interval
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem continuous_interval_kernel (K : ℝ×ℝ → ℝ) (hK : Continuous K) (a b : ℝ) :
    Continuous (fun x : ℝ => ∫ y : ℝ in a..b, K (x,y)) := by
  rcases le_total a b with hab | hab
  · have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ)) (f := fun s t : ℝ => K (s,t))
      hK (isCompact_Icc (a := a) (b := b))
    simpa only [intervalIntegral.integral_of_le hab,restrict_Ioc_eq_restrict_Icc] using h
  · have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ)) (f := fun s t : ℝ => K (s,t))
      hK (isCompact_Icc (a := b) (b := a))
    have h' : Continuous (fun x : ℝ => -(∫ y : ℝ in b..a, K (x,y))) := by
      simpa only [intervalIntegral.integral_of_le hab,restrict_Ioc_eq_restrict_Icc] using (show Continuous (fun x : ℝ => -∫ y in Icc b a, K (x,y)) from h.neg)
    convert h' using 1
    funext x
    exact intervalIntegral.integral_symm b a

theorem continuous_angularVolumeKernel :
    Continuous (fun p : ℝ×ℝ => angularVolumeKernel E p.1 p.2) := by
  let H := fun (p : ℝ×ℝ) (η : sphere (0:E) 1) =>
    (p.1^((Module.finrank ℝ E : ℝ)⁻¹) • η.1,p.2^((Module.finrank ℝ E : ℝ)⁻¹))
  have hc := Real.continuous_rpow_const (q := ((Module.finrank ℝ E : ℝ)⁻¹)) (by positivity)
  have hh : Continuous (fun q : (ℝ×ℝ) × sphere (0:E) 1 => H q.1 q.2) := by
    unfold H
    exact (((hc.comp (continuous_fst.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).prodMk (hc.comp (continuous_snd.comp continuous_fst)))
  let _ := sphereLaw_probability E
  let : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  simpa [angularVolumeKernel,Measure.restrict_univ,H] using
    (continuous_parametric_integral_of_continuous (μ := sphereLaw E)
      (f := fun p η => ∫ ζ : sphere (0:E) 1,
      ‖(H p η).1-(H p η).2 • ζ.1‖ ∂sphereLaw E)
      ((spherePotential_lipschitz E).continuous.comp hh)
      (isCompact_univ (X := sphere (0:E) 1)))

omit [Nontrivial E] in
theorem angularVolumeKernel_mul {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    angularVolumeKernel E (a*s) (a*t) = a^((Module.finrank ℝ E : ℝ)⁻¹) * angularVolumeKernel E s t := by
  unfold angularVolumeKernel
  simp_rw [Real.mul_rpow ha hs, Real.mul_rpow ha ht, ← smul_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg ha _), integral_const_mul]

theorem angularKernel_shell_ge_ball {u : ℝ} (hu : 0 ≤ u) :
    (u+1)^((Module.finrank ℝ E : ℝ)⁻¹) *
      (∫ s : ℝ in (0:ℝ)..1, ∫ t : ℝ in (0:ℝ)..1, angularVolumeKernel E s t) ≤
    ∫ s : ℝ in u..u+1, ∫ t : ℝ in u..u+1, angularVolumeKernel E s t := by
  let K : ℝ×ℝ → ℝ := fun p => angularVolumeKernel E p.1 p.2
  have hK : Continuous K := continuous_angularVolumeKernel E
  have hA : Continuous (fun p : ℝ×ℝ => K ((u+1)*p.1,(u+1)*p.2)) := hK.comp (by fun_prop)
  have hB : Continuous (fun p : ℝ×ℝ => K (u+p.1,u+p.2)) := hK.comp (by fun_prop)
  have hmono : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      K ((u+1)*s,(u+1)*t) ≤ K (u+s,u+t) := by
    intro s hs t ht
    apply (angularVolumeKernel_mono₁ ((u+1)*t) (mul_nonneg (by positivity) hs.1)
      (show (u+1)*s ≤ u+s by nlinarith [mul_nonneg hu (sub_nonneg.mpr hs.2)])).trans
    exact angularVolumeKernel_mono₂ (u+s) (mul_nonneg (by positivity) ht.1)
      (show (u+1)*t ≤ u+t by nlinarith [mul_nonneg hu (sub_nonneg.mpr ht.2)])
  have hmain :
      (∫ s : ℝ in (0:ℝ)..1, ∫ t : ℝ in (0:ℝ)..1, K ((u+1)*s,(u+1)*t)) ≤
      ∫ s : ℝ in (0:ℝ)..1, ∫ t : ℝ in (0:ℝ)..1, K (u+s,u+t) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((continuous_interval_kernel _ hA _ _).intervalIntegrable _ _)
      ((continuous_interval_kernel _ hB _ _).intervalIntegrable _ _)
    intro s hs
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hA.comp (by fun_prop : Continuous (fun t : ℝ => (s,t)))).intervalIntegrable _ _)
      ((hB.comp (by fun_prop : Continuous (fun t : ℝ => (s,t)))).intervalIntegrable _ _) (hmono s hs)
  refine le_trans ?_ (le_trans hmain ?_)
  · apply le_of_eq
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at hs ht
    exact (angularVolumeKernel_mul E (by positivity) hs.1 ht.1).symm
  · apply le_of_eq
    have he (s : ℝ) : (∫ t : ℝ in (0:ℝ)..1, K (u+s,u+t)) =
        ∫ t : ℝ in u..u+1, K (u+s,t) := by
      simpa only [zero_add,add_zero,add_comm] using
        (intervalIntegral.integral_comp_add_right (fun t => K (u+s,t)) (a := (0:ℝ)) (b := 1) u)
    simp_rw [he]
    simpa only [zero_add,add_zero,add_comm] using
      (intervalIntegral.integral_comp_add_right (fun v => ∫ t : ℝ in u..u+1, K (v,t))
        (a := (0:ℝ)) (b := 1) u)

#print axioms angularKernel_shell_ge_ball
end DistanceVariancePolar

namespace VarianceQuantitativeConcavity

theorem repaired_dim_ratio_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    (1-1/x)*(1-5/(x+2)) ≤ (1-1/y)*(1-5/(y+2)) := by
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (show 0 < x by linarith) hxy
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (show 0 < x+2 by linarith)
    (show x+2≤y+2 by linarith)
  have h3 : 0 ≤ 1-5/(x+2) :=
    sub_nonneg.mpr ((div_le_one (show 0 < x+2 by linarith)).mpr (by linarith))
  have h4 : 0 ≤ 1-1/y :=
    sub_nonneg.mpr ((div_le_one (show 0 < y by linarith)).mpr (by linarith))
  exact mul_le_mul (by linarith) (by linarith) h3 h4

/-- Exact arithmetic of the corrected thick-case test; k is the normalized
curvature factor, including the previously omitted multiplier R⁻ᵈ. -/
theorem repaired_thick_margin (d : ℕ) (hd : 33 ≤ d) {m k δ : ℝ}
    (hm : Steinerberger28.gammaMean d ≤ m) (hδ : 0 ≤ δ)
    (hs : d ≤ 35 → (1435/1000:ℝ) ≤ k ∧ 1/50 ≤ δ)
    (hl : 36 ≤ d → (1439/1000:ℝ) ≤ k) :
    1 < m^3 * (k*((1-1/(d:ℝ))*(1-5/((d:ℝ)+2)))/(4*Real.sqrt 2) +
      Real.sqrt 2/8*(1+δ)^2) := by
  have hx : (33:ℝ) ≤ d := by exact_mod_cast hd
  have hM := (gammaMean_33 d hd).le.trans hm
  have hm3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13675/10000) hM 3
  have hrt : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hru : Real.sqrt 2 ≤ 1415/1000 := by
    by_contra! h
    have := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 1415/1000) (by decide : (2:ℕ) ≠ 0)
    norm_num at this
  have hrl : (1414/1000:ℝ) ≤ Real.sqrt 2 := by
    by_contra! h
    have := pow_lt_pow_left₀ h hp.le (by decide : (2:ℕ) ≠ 0)
    norm_num at this
  have go (n : ℝ) (hn : 3 ≤ n) (hnd : n ≤ d) (b e : ℝ)
      (hb : 0 ≤ b) (hk : b ≤ k) (he : 0 ≤ e) (heδ : e ≤ δ)
      (hc : 1 < (13675/10000:ℝ)^3 *
        (b*((1-1/n)*(1-5/(n+2)))/(4*(1415/1000))+(1414/1000)/8*(1+e)^2)) :
      1 < m^3 * (k*((1-1/(d:ℝ))*(1-5/((d:ℝ)+2)))/(4*Real.sqrt 2) +
        Real.sqrt 2/8*(1+δ)^2) := by
    have hA : 0 ≤ (1-1/n)*(1-5/(n+2)) :=
      mul_nonneg
        (sub_nonneg.mpr ((div_le_one (show 0 < n by linarith)).mpr (by linarith)))
        (sub_nonneg.mpr ((div_le_one (show 0 < n+2 by linarith)).mpr (by linarith)))
    have hB := repaired_dim_ratio_mono hn hnd
    have hC := mul_le_mul hk hB hA (hb.trans hk)
    have hD : b*((1-1/n)*(1-5/(n+2)))/(4*(1415/1000)) ≤
       k*((1-1/(d:ℝ))*(1-5/((d:ℝ)+2)))/(4*Real.sqrt 2) :=
      (div_le_div_of_nonneg_right hC (by norm_num)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (hb.trans hk) (hA.trans hB)) (by positivity)
          (by linarith))
    have hE := pow_le_pow_left₀ (by linarith : 0 ≤ 1+e) (show 1+e ≤ 1+δ by linarith) 2
    have hF := mul_le_mul (div_le_div_of_nonneg_right hrl (by norm_num : (0:ℝ) ≤ 8))
      hE (sq_nonneg _) (by positivity : 0 ≤ Real.sqrt 2/8)
    have hL : 0 ≤ b*((1-1/n)*(1-5/(n+2)))/(4*(1415/1000))+(1414/1000)/8*(1+e)^2 := by
      exact add_nonneg (div_nonneg (mul_nonneg hb hA) (by norm_num)) (by positivity)
    exact hc.trans_le (mul_le_mul hm3 (add_le_add hD hF) hL (pow_nonneg ((by norm_num : (0:ℝ) ≤ 13675/10000).trans hM) _))
  by_cases hsmall : d ≤ 35
  · exact go 33 (by norm_num) hx (1435/1000) (1/50) (by norm_num) (hs hsmall).1
      (by norm_num) (hs hsmall).2 (by norm_num)
  · have hlarge : 36 ≤ d := by omega
    exact go 36 (by norm_num) (by exact_mod_cast hlarge) (1439/1000) 0 (by norm_num)
      (hl hlarge) le_rfl hδ (by norm_num)

theorem repaired_thin_margin {d : ℝ} (hd : 33 ≤ d) :
    (1-(49/200-16/825)/d)*(1+16/(75*d))<1 := by
  have hp : 0 < d := by linarith
  have ha : 0 < (49/200-16/825:ℝ)/d := by positivity
  have hb : 0 < (16:ℝ)/(75*d) := by positivity
  have hc : (16:ℝ)/(75*d) < (49/200-16/825:ℝ)/d := by
    rw [show (16:ℝ)/(75*d)=(16/75)/d by ring]
    exact div_lt_div_of_pos_right (by norm_num) hp
  nlinarith [mul_pos ha hb]

#print axioms repaired_thick_margin
#print axioms repaired_thin_margin
end VarianceQuantitativeConcavity

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace VarianceQuantitativeConcavity

theorem sharper_gap_pointwise_aux {x c k : ℝ} (hx : x ≤ 4) (hc : 0 < c) (hk : 0 < k)
    (hmono : (x-2)*(c-k) ≥ 0) :
    (4-x)/k - 2*(c-k)/k^2 ≤ (4-x)/c := by
  have he : (4-x)/c - ((4-x)/k-(4-x)*(c-k)/k^2) =
      (4-x)*(c-k)^2/(c*k^2) := by
    field_simp
    ring
  have hp : 0 ≤ (4-x)*(c-k)^2/(c*k^2) := by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (by positivity)
  have hm : (4-x)*(c-k) ≤ 2*(c-k) := by nlinarith
  have hv := div_le_div_of_nonneg_right hm (sq_nonneg k)
  linarith

theorem pair_sqrt_tangent {x : ℝ} (hx : |x| ≤ 1) :
    (Real.sqrt (1+x)+Real.sqrt (1-x))/2 ≤ 1-x^2/8 := by
  have he := abs_le.mp hx
  have hx₁ : 0 ≤ 1+x := by linarith
  have hx₂ : 0 ≤ 1-x := by linarith
  have hp : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg hx₁ hx₂]
  have hq : (Real.sqrt (1+x)*Real.sqrt (1-x)) = Real.sqrt (1-x^2) := by
    rw [← Real.sqrt_mul hx₁]; congr 1; ring
  have ht : Real.sqrt (1-x^2) ≤ 1-x^2/2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by nlinarith)).mp
    rw [Real.sq_sqrt hp]
    nlinarith [sq_nonneg (x^2)]
  apply (sq_le_sq₀ (by positivity) (by nlinarith)).mp
  have hh : ((Real.sqrt (1+x)+Real.sqrt (1-x))/2)^2 =
      (1+Real.sqrt (1-x^2))/2 := by
    nlinarith [Real.sq_sqrt hx₁, Real.sq_sqrt hx₂]
  rw [hh]
  nlinarith [sq_nonneg (x^2)]

#print axioms sharper_gap_pointwise_aux
#print axioms pair_sqrt_tangent
end VarianceQuantitativeConcavity


namespace VarianceQuantitativeConcavity
/-- Scale conversion retaining the volume multiplier R⁻ᵈ. Abstract F
represents (1−t^d)(1+t^(2−d))/(1−t²), not the older missing-factor ratio. -/
theorem repaired_local_margin_convert {m R D C W J f G : ℝ}
    (hm : 0 < m) (hR : 0 < R) (hD : 0 < D)
    (hC : C * W * R^3 = D*f)
    (hJ : G*D^2 ≤ 2*J*R^3)
    (hmargin : 1 < (m/R)^3*(f+G)) :
    0 < m*C*D*W+2*m*J-D^2/m^2 := by
  have hR₃ : 0 < R^3 := pow_pos hR _
  have hm₂ : 0 < m^2 := pow_pos hm _
  have hD₂ : 0 < D^2 := pow_pos hD _
  have hfirst : m*C*D*W*(m^2*R^3)=D^2*m^3*f := by
    linear_combination (m^3*D)*hC
  have hsecond : D^2*m^3*G ≤ (2*m*J)*(m^2*R^3) := by
    linear_combination (m^3)*hJ
  have hmargin' : D^2*R^3 < D^2*m^3*(f+G) := by
    rw [div_pow] at hmargin
    have he : m^3/R^3*(f+G)=m^3*(f+G)/R^3 := by ring
    rw [he] at hmargin
    have hp := (lt_div_iff₀ hR₃).mp hmargin
    nlinarith only [mul_lt_mul_of_pos_left hp hD₂]
  have hlast : (D^2/m^2)*(m^2*R^3)=D^2*R^3 := by
    field_simp
  have hfin : 0 < (m*C*D*W+2*m*J-D^2/m^2)*(m^2*R^3) := by
    nlinarith only [hfirst,hsecond,hmargin',hlast]
  exact pos_of_mul_pos_left hfin (mul_nonneg hm₂.le hR₃.le)

#print axioms repaired_local_margin_convert
end VarianceQuantitativeConcavity


namespace DistanceVariancePolar
open VarianceCut VarianceDGeFive
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem volumeShell_zero_one : volumeShell E 0 1 = closedBall (0:E) 1 := by
  ext x
  change (0 ≤ ‖x‖^(Module.finrank ℝ E) ∧ ‖x‖^(Module.finrank ℝ E) ≤ 1) ↔ x ∈ closedBall (0:E) 1
  rw [mem_closedBall_zero_iff, and_iff_right (by positivity : 0 ≤ ‖x‖^(Module.finrank ℝ E))]
  have hn : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  simpa only [one_pow] using
    (pow_le_pow_iff_left₀ (norm_nonneg x) (zero_le_one : (0:ℝ) ≤ 1) hn)

theorem volumeShellMeasure_zero_one : volumeShellMeasure E 0 1 = unitBallLaw E := by
  unfold volumeShellMeasure
  rw [volumeShell_zero_one,unit_ball_law_as_closed_restrict]
  rfl

theorem volumeShell_mean_lower_gamma {u : ℝ} (hu : 0 ≤ u) (hd : 2 ≤ Module.finrank ℝ E) :
    (u+1)^((Module.finrank ℝ E : ℝ)⁻¹) * Steinerberger28.gammaMean (Module.finrank ℝ E) ≤
      innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) := by
  have h := shell_pair_mean_volume_coordinates E (u := 0) le_rfl
  simp only [zero_add,volumeShellMeasure_zero_one E,unit_ball_mean_gamma hd] at h
  rw [h,shell_pair_mean_volume_coordinates E hu]
  exact angularKernel_shell_ge_ball E hu

#print axioms volumeShell_mean_lower_gamma
end DistanceVariancePolar
