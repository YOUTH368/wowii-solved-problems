
import BandBase

set_option maxHeartbeats 80000

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian ENNReal Topology

namespace VarianceQuantitativeConcavity

open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem convex_inverse_rpow_on {ε p : ℝ} (he : 0 < ε) (hp : p ≤ 0) :
    ConvexOn ℝ (Ici ε) (fun x : ℝ => x^p) := by
  apply convexOn_of_deriv2_nonneg (convex_Ici ε)
  · intro x hx
    exact (Real.continuousAt_rpow_const x p (Or.inl (he.trans_le hx).ne')).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact ((Real.differentiableAt_rpow_const_of_ne p (he.trans hx).ne')).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [Real.deriv_rpow_const' p]
    exact ((Real.differentiableAt_rpow_const_of_ne (p-1) (he.trans hx).ne').const_mul p).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have ha : 0 < x := he.trans hx
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [Real.deriv_rpow_const' p, deriv_const_mul_field, Real.deriv_rpow_const]
    exact mul_nonneg_of_nonpos_of_nonpos hp
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg ha.le _))

theorem centered_distanceSquared_integrable_and_mean {c : ℝ≥0∞} {μ : Measure E}
    (hμ : CenteredCappedLaw c μ) (x : E) (ε : ℝ) :
    Integrable (fun y : E => ‖x-y‖^2+ε) μ ∧
    (∫ y : E, (‖x-y‖^2+ε) ∂μ) = ‖x‖^2+(∫ y : E, ‖y‖^2 ∂μ)+ε := by
  let _ := hμ.probability
  have hi : Integrable (fun y : E => y) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).mp hμ.firstMoment
  have hinner : Integrable (fun y : E => (@inner ℝ E _ x y)) μ := (innerSL ℝ x).integrable_comp hi
  have hint : (∫ y : E, (@inner ℝ E _ x y) ∂μ) = 0 := by
    rw [show (∫ y : E, (@inner ℝ E _ x y) ∂μ) = (innerSL ℝ x) (∫ y : E, y ∂μ) from
      (innerSL ℝ x).integral_comp_comm hi, hμ.centered, map_zero]
  simp_rw [norm_sub_sq_real]
  refine ⟨(((integrable_const _).sub (hinner.const_mul 2)).add hμ.h₂).add (integrable_const _),?_⟩
  have h₀ : Integrable (fun _ : E => ‖x‖^2) μ := integrable_const _
  have hε : Integrable (fun _ : E => ε) μ := integrable_const _
  have he₁ := integral_add ((h₀.sub (hinner.const_mul 2)).add hμ.h₂) hε
  have he₂ := integral_add (h₀.sub (hinner.const_mul 2)) hμ.h₂
  have he₃ := integral_sub h₀ (hinner.const_mul 2)
  simp only [Pi.add_apply, Pi.sub_apply] at he₁ he₂ he₃
  rw [he₁, he₂, he₃, MeasureTheory.integral_const_mul, hint]
  simp

/-- The regularized bi-Laplacian bound controlled by the second moment,
using Jensen instead of the larger bound from the diameter of the support. -/
theorem centered_bilaplace_bound {c : ℝ≥0∞} {μ : Measure E}
    (hμ : CenteredCappedLaw c μ) (ε : ℝ) (he : 0 < ε)
    (hd : 4 ≤ Module.finrank ℝ E) (x : E) :
    (∫ y, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ∂μ) ≤
    -((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
        (‖x‖^2+(∫ y : E, ‖y‖^2 ∂μ)+ε)^(-3/2:ℝ) := by
  let _ := hμ.probability
  let d : ℝ := Module.finrank ℝ E
  let f (y : E) := ‖x-y‖^2 + ε
  have hd' : 4 ≤ d := by unfold d; exact_mod_cast hd
  have hdf : 0 ≤ (d-1)*(d-3) := mul_nonneg (by linarith) (by linarith)
  have i₀ := centered_distanceSquared_integrable_and_mean hμ x ε
  have im (p : ℝ) (hp : p ≤ 0) : Integrable (fun y : E => f y ^ p) μ :=
    integrable_negative_radial_translate ε he p hp x
  have hJ := (convex_inverse_rpow_on he (p := (-3/2:ℝ)) (by norm_num)).map_integral_le
    (fun s hs => (Real.continuousAt_rpow_const s (-3/2) (Or.inl (he.trans_le hs).ne')).continuousWithinAt) isClosed_Ici
    (Filter.Eventually.of_forall (fun y : E => show f y ∈ Ici ε from by unfold f; simp))
    i₀.1 (im _ (by norm_num))
  change (∫ y : E, f y ∂μ)^(-3/2:ℝ) ≤ (∫ y : E, f y ^ (-3/2:ℝ) ∂μ) at hJ
  rw [show (∫ y : E, f y ∂μ) = _ from i₀.2] at hJ
  have hJ' := mul_le_mul_of_nonneg_left hJ hdf
  simp_rw [laplacian_squared_regularized_norm_exact ε he]
  change (∫ y : E, (-(d-1)*(d-3)*f y^(-3/2:ℝ) -
    6*(d-3)*ε*f y^(-5/2:ℝ) - 15*ε^2*f y^(-7/2:ℝ)) ∂μ) ≤ _
  have h1 : Integrable (fun y => -(d-1)*(d-3)*f y^(-3/2:ℝ)) μ := (im _ (by norm_num)).const_mul _
  have h2 : Integrable (fun y => 6*(d-3)*ε*f y^(-5/2:ℝ)) μ := (im _ (by norm_num)).const_mul _
  have h3 : Integrable (fun y => 15*ε^2*f y^(-7/2:ℝ)) μ := (im _ (by norm_num)).const_mul _
  have he₁ := integral_sub (h1.sub h2) h3
  have he₂ := integral_sub h1 h2
  simp only [Pi.sub_apply] at he₁ he₂
  rw [he₁, he₂]
  simp only [MeasureTheory.integral_const_mul]
  have h5 : 0 ≤ (∫ y, f y^(-5/2:ℝ) ∂μ) := integral_nonneg (fun y => by unfold f; positivity)
  have h7 : 0 ≤ (∫ y, f y^(-7/2:ℝ) ∂μ) := integral_nonneg (fun y => by unfold f; positivity)
  have hC : 0 ≤ 6*(d-3)*ε := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) he.le
  change _ ≤ -(d-1)*(d-3)*(‖x‖^2+(∫ y : E, ‖y‖^2 ∂μ)+ε)^(-3/2:ℝ)
  nlinarith only [hJ', mul_nonneg hC h5,
    mul_nonneg (by positivity : 0 ≤ 15*ε^2) h7]

#print axioms centered_bilaplace_bound
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage VarianceCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Quantitative concavity in squared radius. The Jensen moment bound is
retained all the way to the nonsmoothed norm, with its explicit coefficient. -/
theorem centered_quadratic_concavity {c₀ : ℝ≥0∞} {μ : Measure E}
    (hLaw : CenteredCappedLaw c₀ μ) (hd : 4 ≤ Module.finrank ℝ E)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) (e : E) (he : ‖e‖ = 1)
    {T : ℝ} (hT : 0 < T) :
    let d : ℝ := Module.finrank ℝ E
    let Q := ∫ y : E, ‖y‖^2 ∂μ
    ConcaveOn ℝ (Icc 0 T)
      (fun s => kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e) +
        ((d-1)*(d-3)*(T+Q)^(-3/2:ℝ)/(8*d*(d+2)))*s^2) := by
  let _ := hLaw.probability
  have hm := hLaw.firstMoment
  intro d Q
  let P (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let F (n : ℕ) (s : ℝ) := kernelAverage μ (radialPower (ε n) (1/2)) (Real.sqrt s • e)
  let K (n : ℕ) := (d-1)*(d-3)*(T+Q+ε n)^(-3/2:ℝ)
  let c (n : ℕ) := K n / (8*d*(d+2))
  let L := (d-1)*(d-3)*(T+Q)^(-3/2:ℝ)/(8*d*(d+2))
  have hd' : 4 ≤ d := by unfold d; exact_mod_cast hd
  have hd0 : 0 < d := by linarith
  have hQ : 0 ≤ Q := integral_nonneg (fun y => sq_nonneg ‖y‖)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hP (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (P s)) := by
    have hs0 : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ ε) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hεlim)
    have hu := (tendsto_const_nhds (x := P s)).add hs0
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      exact (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm _).1
    · intro n
      unfold F P
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
        (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm (Real.sqrt s • e)).2
  have hc (n : ℕ) : ConcaveOn ℝ (Icc 0 T) (fun s => F n s + c n*s^2) := by
    let U := kernelAverage μ (radialPower (ε n) (1/2))
    let V := Δ U
    have hU : ContDiff ℝ 2 U := (laplacian_radialPower_average μ (ε n) (1/2)
      (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).1
    have hV' : V = kernelAverage μ
      ((d-1) • radialPower (ε n) (-1/2) + ε n • radialPower (ε n) (-3/2)) := by
      unfold V U
      rw [(laplacian_radialPower_average μ (ε n) (1/2)
        (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).2,
        laplacian_regularized_norm _ (hε n)]
    have hV : ContDiff ℝ 2 V := by
      rw [hV']
      exact (smul_pair_laplacian_average μ (ε n) (-1/2) (-3/2) (d-1) (ε n)
        (hε n) (by norm_num) (by norm_num)).1
    have hnorm (x : E) : ‖x‖ = ‖‖x‖ • e‖ := by simp [norm_smul, he]
    have hUr (x : E) : U x = U (‖x‖ • e) := by
      apply kernelAverage_radial μ _ (radialPower_smooth _ _ (hε n)).continuous
        (by intro x y h; simp only [radialPower,h]) hμ (hnorm x)
    have hVr (x : E) : V x = V (‖x‖ • e) := by
      rw [hV']
      apply kernelAverage_radial μ _ _
        (by intro x y h; simp only [Pi.add_apply, Pi.smul_apply,radialPower,h]) hμ (hnorm x)
      exact (((radialPower_smooth _ _ (hε n)).const_smul (d-1)).add
        ((radialPower_smooth _ _ (hε n)).const_smul (ε n))).continuous
    let f (r : ℝ) := U (r • e)
    let g (r : ℝ) := V (r • e)
    apply concave_with_quadratic_correction (d := d) (by linarith) f g
      (hU.comp (contDiff_id.smul contDiff_const)) (hV.comp (contDiff_id.smul contDiff_const))
    · intro r hr _
      exact laplacian_radial_restriction U hU e he hUr r hr
    · intro r hr hrT
      rw [← laplacian_radial_restriction V hV e he hVr r hr]
      change (Δ (Δ U)) (r • e) ≤ _
      rw [bilaplacian_regularized_norm_average μ (ε n) (hε n) hm]
      have hBound : ‖r • e‖ ≤ Real.sqrt T := by
        simpa [norm_smul, he, abs_of_pos hr] using hrT.le
      have hh := centered_bilaplace_bound hLaw (ε n) (hε n) hd (r • e)
      change (∫ y, (Δ (Δ (radialPower (E := E) (ε n) (1/2)))) (r • e-y) ∂μ) ≤ -8*d*(d+2)*c n
      have hcancel : -8*d*(d+2)*c n = -K n := by
        unfold c
        field_simp
      rw [hcancel]
      have hq : ‖r • e‖^2+Q+ε n ≤ T+Q+ε n := by
        have hs := pow_le_pow_left₀ (norm_nonneg _) hBound 2
        rw [Real.sq_sqrt hT.le] at hs
        linarith
      have hpow := Real.rpow_le_rpow_of_nonpos
        (show 0 < ‖r • e‖^2+Q+ε n by positivity) hq
        (show (-3/2:ℝ) ≤ 0 by norm_num)
      have hneg : -(d-1)*(d-3) ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hhh := mul_le_mul_of_nonpos_left hpow hneg
      have heq : -(d-1)*(d-3)*(T+Q+ε n)^(-3/2:ℝ) = -K n := by unfold K; ring
      exact hh.trans (hhh.trans_eq heq)
  have hc_lim : Tendsto c atTop (𝓝 L) := by
    have ht : Tendsto (fun n => T+Q+ε n) atTop (𝓝 (T+Q)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := T+Q)).add hεlim
    have hp := (Real.continuousAt_rpow_const (T+Q) (-3/2)
      (Or.inl (add_pos_of_pos_of_nonneg hT hQ).ne')).tendsto.comp ht
    exact ((tendsto_const_nhds (x := (d-1)*(d-3))).mul hp).div_const _
  let G (s : ℝ) := P s+L*s^2
  let Gₙ (n : ℕ) (s : ℝ) := F n s+c n*s^2
  have hG (s : ℝ) : Tendsto (fun n => Gₙ n s) atTop (𝓝 (G s)) :=
    (hP s).add (hc_lim.mul_const _)
  change ConcaveOn ℝ (Icc 0 T) G
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto
    (((hG x).const_mul a).add ((hG y).const_mul b))
    (hG (a • x+b • y))
    (Filter.Eventually.of_forall fun n => (hc n).2 hx hy ha hb hab)

#print axioms centered_quadratic_concavity
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity

/-- A rational global bound on the exponential ratio used in coercivity at
stationary points; proved by the tangent inequality and a Taylor lower bound. -/
theorem linear_exp_bound (x : ℝ) : (179/50 : ℝ)*x ≤ 1 + Real.exp x := by
  let k : ℝ := 179/50
  have hk : 0 < k := by norm_num [k]
  have ht := Real.sum_le_exp_of_nonneg (x := 1+1/k) (by positivity) 6
  have hp : k < ∑ i ∈ Finset.range 6, (1+1/k)^i / (i.factorial : ℝ) := by
    norm_num [k, Finset.sum_range_succ, Nat.factorial]
  have he := hp.trans_le ht
  have hl : Real.log k < 1+1/k := by
    nth_rw 1 [← Real.exp_log hk] at he
    exact Real.exp_lt_exp.mp he
  have hh := Real.add_one_le_exp (x-Real.log k)
  rw [Real.exp_sub, Real.exp_log hk] at hh
  have hh' := (le_div_iff₀ hk).mp hh
  change k*x ≤ 1+Real.exp x
  have hb := mul_lt_mul_of_pos_right hl hk
  rw [add_mul, one_mul, div_mul_cancel₀ _ hk.ne'] at hb
  linarith [hh', hb]

theorem lower_33 (d : ℕ) (hd : 33 ≤ d) :
    (13675:ℚ)/10000 < Steinerberger28.lower d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d ≤ 34
    · interval_cases d <;> norm_num [Steinerberger28.lower, Steinerberger28.meanRatio]
    · have hdecomp : d-2+2 = d := by omega
      have hp := ih (d-2) (by omega) (by omega)
      have hL : 0 < Steinerberger28.lower (d-2) := by linarith
      have hR := Steinerberger28.meanRatio_gt_one (d-2 : ℕ)
        (by exact_mod_cast (show 0 < d-2 by omega))
      rw [← hdecomp, Steinerberger28.lower_step _ (by omega)]
      exact hp.trans (lt_mul_of_one_lt_left hL hR)

theorem gammaMean_33 (d : ℕ) (hd : 33 ≤ d) :
    (13675:ℝ)/10000 < Steinerberger28.gammaMean d := by
  have h2 : (448:ℝ)/495 ≤ Steinerberger28.gammaMean 2 := by
    rw [Steinerberger28.gammaMean_two, le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d4]
  have hh := Rat.cast_lt (K := ℝ).2 (lower_33 d hd)
  norm_num at hh ⊢
  exact hh.trans_le (Steinerberger28.lower_of_recurrence Steinerberger28.gammaMean
    Steinerberger28.gammaMean_one.ge h2 Steinerberger28.gammaMean_step d (by omega))

/-- Rational certificate for the scalar factor in the d≥33 paper proof.
This lemma does not itself identify the derivative of the shell objective. -/
theorem high_dim_curvature_factor (d : ℕ) (hd : 33 ≤ d) :
    1 < (Steinerberger28.gammaMean d)^3 *
      ((179/50:ℝ)*((d:ℝ)-1)*((d:ℝ)-2)*((d:ℝ)-3) /
        (8*Real.sqrt 2*(d:ℝ)^2*((d:ℝ)+2)) + (2-Real.sqrt 2)/4) := by
  let m₀ : ℝ := 13675/10000
  let s₀ : ℝ := 1415/1000
  let s := Real.sqrt 2
  let x : ℝ := d
  have hx : 33 ≤ x := by unfold x; exact_mod_cast hd
  have hs : 0 < s := by unfold s; positivity
  have hs₀ : 0 < s₀ := by norm_num [s₀]
  have hs' : s ≤ s₀ := by
    have hq : s^2 = 2 := Real.sq_sqrt (by norm_num)
    by_contra! ht
    have hh := pow_lt_pow_left₀ ht hs₀.le (by decide : (2:ℕ) ≠ 0)
    unfold s₀ at hh
    norm_num at hh
    linarith
  let F (x : ℝ) := (1-1/x)*(1-2/x)*(1-5/(x+2))
  have hm₀ : 0 < m₀ := by norm_num [m₀]
  have hM : m₀ ≤ Steinerberger28.gammaMean d := (gammaMean_33 d hd).le
  have hM3 := pow_le_pow_left₀ hm₀.le hM 3
  have hF : F 33 ≤ F x := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 33) hx
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 33) hx
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) < 33+2)
      (show (33:ℝ)+2 ≤ x+2 by linarith)
    have hA : 1-1/(33:ℝ) ≤ 1-1/x := by linarith
    have hB : 1-2/(33:ℝ) ≤ 1-2/x := by linarith
    have hC : 1-5/((33:ℝ)+2) ≤ 1-5/(x+2) := by linarith
    exact mul_le_mul (mul_le_mul hA hB (by norm_num) (by linarith))
      hC (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hF₀ : 0 ≤ F 33 := by norm_num [F]
  have hW : ((179/50:ℝ)*F 33)/(8*s₀)+(2-s₀)/4 ≤
      ((179/50:ℝ)*F x)/(8*s)+(2-s)/4 := by
    have u := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ) ≤ 179/50))
      (by positivity : 0 ≤ 8*s₀)
    have v := div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 179/50) (hF₀.trans hF))
      (by positivity : 0 < 8*s) (show 8*s ≤ 8*s₀ by linarith)
    exact add_le_add (u.trans v)
      (div_le_div_of_nonneg_right (sub_le_sub_left hs' 2) (by norm_num))
  have h0 : 1 < m₀^3 * (((179/50:ℝ)*F 33)/(8*s₀)+(2-s₀)/4) := by
    norm_num [m₀,s₀,F]
  have hN : 0 ≤ ((179/50:ℝ)*F 33)/(8*s₀)+(2-s₀)/4 := by norm_num [s₀,F]
  have hP : 0 ≤ (Steinerberger28.gammaMean d)^3 := pow_nonneg (hm₀.le.trans hM) _
  have hh := h0.trans_le (mul_le_mul hM3 hW hN hP)
  change 1 < (Steinerberger28.gammaMean d)^3 *
    ((179/50:ℝ)*(x-1)*(x-2)*(x-3)/(8*s*x^2*(x+2))+(2-s)/4)
  have hx0 : 0 < x := by linarith
  have heq : ((179/50:ℝ)*F x)/(8*s) =
      (179/50:ℝ)*(x-1)*(x-2)*(x-3)/(8*s*x^2*(x+2)) := by
    unfold F
    field_simp
    ring
  rwa [← heq]

#print axioms linear_exp_bound
#print axioms high_dim_curvature_factor

end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity

/-- For a convex scalar cost with equal endpoint values, the affine chord
lies above the cost inside and below the cost outside its endpoints. This
form isolates the quadratic correction used in the moving-shell proof. -/
theorem convex_quadratic_chord {D : Set ℝ} {f : ℝ → ℝ} {k a b : ℝ}
    (hf : ConvexOn ℝ D (fun x => f x-k*x^2))
    (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) (heq : f a = f b) :
    (∀ x ∈ Icc a b, f x ≤ f a + k*(x-a)*(x-b)) ∧
    (∀ x ∈ D, (x ≤ a ∨ b ≤ x) → f a + k*(x-a)*(x-b) ≤ f x) := by
  let w (x : ℝ) := f x - f a - k*(x-a)*(x-b)
  have hw : ConvexOn ℝ D w := by
    refine ⟨hf.1, ?_⟩
    intro x hx y hy p q hp hq hpq
    have h := hf.2 hx hy hp hq hpq
    simp only [smul_eq_mul] at h ⊢
    let l (s : ℝ) := k*(a+b)*s-k*a*b-f a
    have hw' (s : ℝ) : w s = (f s-k*s^2)+l s := by unfold w l; ring
    have hl : l (p*x+q*y) = p*l x+q*l y := by
      unfold l
      linear_combination (k*a*b+f a)*hpq
    rw [hw', hw' x, hw' y, hl]
    linarith
  have hwa : w a = 0 := by simp [w]
  have hwb : w b = 0 := by simp [w, ← heq]
  constructor
  · intro x hx
    let p := (b-x)/(b-a)
    let q := (x-a)/(b-a)
    have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
    have hd : b-a ≠ 0 := (sub_pos.mpr hab).ne'
    have hpq : p+q=1 := by unfold p q; rw [← add_div, show b-x+(x-a)=b-a by ring, div_self hd]
    have he : p • a+q • b=x := by
      simp only [smul_eq_mul]
      unfold p q
      field_simp [hd]
      ring
    have h := hw.2 ha hb hp hq hpq
    rw [he,hwa,hwb,smul_zero,smul_zero,add_zero] at h
    unfold w at h
    linarith
  · intro x hx he
    have hh : 0 ≤ w x := by
      rcases he with hxL | hxR
      · let p := (b-a)/(b-x)
        let q := (a-x)/(b-x)
        have hd : 0 < b-x := by linarith
        have hp : 0 < p := div_pos (sub_pos.mpr hab) hd
        have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxL) hd.le
        have hpq : p+q=1 := by unfold p q; rw [← add_div, show b-a+(a-x)=b-x by ring, div_self hd.ne']
        have he : p • x+q • b=a := by simp only [smul_eq_mul]; unfold p q; field_simp; ring
        have h := hw.2 hx hb hp.le hq hpq
        rw [he,hwa,hwb,smul_zero,add_zero,smul_eq_mul] at h
        exact nonneg_of_mul_nonneg_right h hp
      · let p := (x-b)/(x-a)
        let q := (b-a)/(x-a)
        have hd : 0 < x-a := by linarith
        have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hxR) hd.le
        have hq : 0 < q := div_pos (sub_pos.mpr hab) hd
        have hpq : p+q=1 := by unfold p q; rw [← add_div, show x-b+(b-a)=x-a by ring, div_self hd.ne']
        have he : p • a+q • x=b := by simp only [smul_eq_mul]; unfold p q; field_simp; ring
        have h := hw.2 ha hx hp hq.le hpq
        rw [he,hwa,hwb,smul_zero,zero_add,smul_eq_mul] at h
        exact nonneg_of_mul_nonneg_right h hq
    unfold w at hh
    linarith

#print axioms convex_quadratic_chord
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity
open VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_sub_replacement {f : E → ℝ} {μ ν ι σ τ : Measure E}
    (hμ : μ=ι+τ) (hν : ν=ι+σ) (hfi : Integrable f μ) (hfj : Integrable f ν) :
    (∫ x, f x ∂ν) - (∫ x, f x ∂μ) = (∫ x, f x ∂σ) - (∫ x, f x ∂τ) := by
  have hι : ι ≤ μ := hμ ▸ Measure.le_add_right le_rfl
  have hτ : τ ≤ μ := hμ ▸ Measure.le_add_left le_rfl
  have hσ : σ ≤ ν := hν ▸ Measure.le_add_left le_rfl
  rw [hμ, hν, integral_add_measure (hfi.mono_measure hι) (hfi.mono_measure hτ),
    integral_add_measure (hfi.mono_measure hι) (hfj.mono_measure hσ)]
  ring

/-- Exact second-order variance algebra for replacement, without using signed
measures and without differentiating the distance kernel. -/
theorem centered_variance_replacement_exact {c c' : ℝ≥0∞} {μ ν ι σ τ : Measure E}
    (hμ : CenteredCappedLaw c μ) (hν : CenteredCappedLaw c' ν)
    (hu : μ=ι+τ) (hv : ν=ι+σ) :
    let m := innerSpaceMean μ μ
    let m' := innerSpaceMean ν ν
    let J := 2*innerSpaceMean ν μ-m-m'
    let f (x : E) := ‖x‖^2-2*m*distancePotential μ x
    pairDistanceVariance ν-pairDistanceVariance μ =
      2*((∫ x, f x ∂σ)-(∫ x, f x ∂τ)) + 2*m*J - (m'-m)^2 := by
  intro m m' J f
  let _ := hμ.probability
  let _ := hν.probability
  have hI := integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment
  have hI' := integrable_distancePotential ν μ hν.firstMoment hμ.firstMoment
  have hfI : Integrable f μ := hμ.h₂.sub (hI.const_mul _)
  have hfI' : Integrable f ν := hν.h₂.sub (hI'.const_mul _)
  have h := integral_sub_replacement hu hv hfI hfI'
  have hm1 := potential_integral μ μ hμ.firstMoment hμ.firstMoment
  have hm2 := potential_integral ν μ hν.firstMoment hμ.firstMoment
  change (∫ x, ‖x‖^2-2*m*distancePotential μ x ∂ν) -
      (∫ x, ‖x‖^2-2*m*distancePotential μ x ∂μ) = _ at h
  rw [integral_sub hν.h₂ (hI'.const_mul _), integral_sub hμ.h₂ (hI.const_mul _),
     MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hm1, hm2] at h
  rw [← hμ.objective_eq, ← hν.objective_eq]
  change 2*(∫ y, ‖y‖^2 ∂ν)-m'^2-(2*(∫ y, ‖y‖^2 ∂μ)-m^2) = _
  unfold J
  linear_combination 2*h

#print axioms centered_variance_replacement_exact
end VarianceQuantitativeConcavity

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace DistanceVariancePolar

abbrev PositiveReal := ↥(Ioi (0:ℝ))

def radialPowerCoordinate (d : ℕ) (x : PositiveReal) : PositiveReal :=
  ⟨(x.1 : ℝ)^d, Set.mem_Ioi.mpr (pow_pos (Set.mem_Ioi.mp x.2) _)⟩

noncomputable def radialRootCoordinate (d : ℕ) (x : PositiveReal) : PositiveReal :=
  ⟨x.1^((d:ℝ)⁻¹), Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (Set.mem_Ioi.mp x.2) _)⟩

theorem powerCoordinate_root (d : ℕ) (hd : d ≠ 0) (x : PositiveReal) :
    radialPowerCoordinate d (radialRootCoordinate d x) = x := by
  apply Subtype.ext
  exact Real.rpow_inv_natCast_pow (Set.mem_Ioi.mp x.2).le hd

theorem preimage_Iio_radialPowerCoordinate (d : ℕ) (hd : d ≠ 0) (x : PositiveReal) :
    radialPowerCoordinate d ⁻¹' Iio x = Iio (radialRootCoordinate d x) := by
  ext y
  have hr := congrArg Subtype.val (powerCoordinate_root d hd x)
  change ((y : ℝ)^d < (x : ℝ)) ↔ (y : ℝ) < (radialRootCoordinate d x : ℝ)
  rw [← hr]
  change (y : ℝ)^d < (radialRootCoordinate d x : ℝ)^d ↔ _
  exact pow_lt_pow_iff_left₀ y.2.le (radialRootCoordinate d x).2.le hd

/-- Passing from radius to radius-to-the-d uses ordinary Lebesgue measure
in the volume coordinate. This is the radial part of shell transport. -/
theorem map_radialPowerCoordinate (d : ℕ) (hd : 0 < d) :
    (Measure.volumeIoiPow (d-1)).map (radialPowerCoordinate d) =
      (d : ℝ≥0∞)⁻¹ • ((volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ)) := by
  let funP := radialPowerCoordinate d
  have hg : Measurable funP := by
    have h : Measurable (fun x : PositiveReal => (x:ℝ)^d) := by fun_prop
    exact h.subtype_mk
  have hI (x : PositiveReal) :
      ((Measure.volumeIoiPow (d-1)).map funP) (Iio x) =
        ((d : ℝ≥0∞)⁻¹ • ((volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ))) (Iio x) := by
    rw [Measure.map_apply hg measurableSet_Iio, preimage_Iio_radialPowerCoordinate d hd.ne',
      Measure.volumeIoiPow_apply_Iio, show d-1+1=d by omega]
    have hroot : (radialRootCoordinate d x : ℝ)^d = x.1 := Real.rpow_inv_natCast_pow x.2.le hd.ne'
    have hdcast : (↑(d-1):ℝ)+1 = d := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
    rw [hroot, hdcast, Measure.smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply,
      image_subtype_val_Ioi_Iio, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_div_of_pos (show (0:ℝ) < d by exact_mod_cast hd)]
    simp [div_eq_mul_inv, mul_comm]
  let B (n : ℕ) : Set PositiveReal := Iio ⟨n+1, Set.mem_Ioi.mpr (Nat.cast_add_one_pos n)⟩
  apply Measure.ext_of_generateFrom_of_iUnion (range Iio) B
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio _))
    isPiSystem_Iio
  · exact iUnion_eq_univ_iff.2 fun x => ⟨⌊x.1⌋₊, Nat.lt_floor_add_one x.1⟩
  · intro n
    exact mem_range_self _
  · intro n
    rw [Measure.map_apply hg measurableSet_Iio, preimage_Iio_radialPowerCoordinate d hd.ne',
      Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  · rintro s ⟨x,rfl⟩
    exact hI x

#print axioms map_radialPowerCoordinate
end DistanceVariancePolar

namespace VarianceQuantitativeConcavity

/-- Every stationary point being a strict local minimizer implies that there
is at most one stationary point on the open interval. This avoids a global
monotonicity premise for the stationarity quotient. -/
theorem stationary_unique_of_strict_local_min
    (f : ℝ → ℝ)
    (hd : ∀ x > 0, DifferentiableAt ℝ f x)
    (hm : ∀ x > 0, deriv f x = 0 →
      ∃ ε > 0, ∀ y : ℝ, |y-x| < ε → y ≠ x → f x < f y) :
    (Ioi (0:ℝ) ∩ {x | deriv f x = 0}).Subsingleton := by
  intro a ha b hb
  have prove (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
      (hda : deriv f a = 0) (hdb : deriv f b = 0) (hab : a < b) : False := by
    have hc : ContinuousOn f (Icc a b) := by
      intro x hx
      exact (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a,⟨le_rfl,hab.le⟩⟩ hc
    have hzmid : z ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
      · intro h
        subst z
        obtain ⟨ε,hε,hstrict⟩ := hm a ha hda
        let q := min (ε/2) ((b-a)/2)
        have hq : 0 < q := lt_min (by positivity) (by linarith)
        have hqε : q < ε := (min_le_left _ _).trans_lt (by linarith)
        have hqb : a+q ≤ b := by have := min_le_right (ε/2) ((b-a)/2); linarith
        have hlt := hstrict (a+q) (by rw [add_sub_cancel_left, abs_of_pos hq]; exact hqε) (by linarith)
        exact (not_lt_of_ge (hmax (show a+q ∈ Icc a b from ⟨by linarith,hqb⟩))) hlt
      · intro h
        subst z
        obtain ⟨ε,hε,hstrict⟩ := hm b hb hdb
        let q := min (ε/2) ((b-a)/2)
        have hq : 0 < q := lt_min (by positivity) (by linarith)
        have hqε : q < ε := (min_le_left _ _).trans_lt (by linarith)
        have hqa : a ≤ b-q := by have := min_le_right (ε/2) ((b-a)/2); linarith
        have hlt := hstrict (b-q) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hq]; exact hqε) (by linarith)
        exact (not_lt_of_ge (hmax (show b-q ∈ Icc a b from ⟨hqa,by linarith⟩))) hlt
    have hlocal : IsLocalMax f z := hmax.isLocalMax (Icc_mem_nhds hzmid.1 hzmid.2)
    obtain ⟨ε,hε,hstrict⟩ := hm z (ha.trans hzmid.1) hlocal.deriv_eq_zero
    let q := min (ε/2) ((b-z)/2)
    have hq : 0 < q := lt_min (by positivity) (by linarith [hzmid.2])
    have hqε : q < ε := (min_le_left _ _).trans_lt (by linarith)
    have hqb : z+q ≤ b := by have := min_le_right (ε/2) ((b-z)/2); linarith [hzmid.2]
    have hlt := hstrict (z+q) (by rw [add_sub_cancel_left, abs_of_pos hq]; exact hqε) (by linarith)
    exact (not_lt_of_ge (hmax (show z+q ∈ Icc a b from ⟨by linarith [hzmid.1],hqb⟩))) hlt
  rcases lt_trichotomy a b with h | h | h
  · exact (prove a b ha.1 hb.1 ha.2 hb.2 h).elim
  · exact h
  · exact (prove b a hb.1 ha.1 hb.2 ha.2 h).elim

#print axioms stationary_unique_of_strict_local_min
end VarianceQuantitativeConcavity

namespace DistanceVariancePolar

theorem positive_volume_sigmaFinite :
    SigmaFinite ((volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ)) := by
  apply SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
  rw [map_comap_subtype_coe measurableSet_Ioi]
  infer_instance

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

noncomputable def sphereLaw : Measure (sphere (0:E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

theorem sphereLaw_probability : IsProbabilityMeasure (sphereLaw E) := by
  constructor
  rw [sphereLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun hh => Measure.toSphere_ne_zero (μ := (volume : Measure E)) (Measure.measure_univ_eq_zero.mp hh))
    (measure_ne_top _ _)

noncomputable def polarVolumeCoordinate (x : ↥(({0}ᶜ : Set E))) :
    sphere (0:E) 1 × PositiveReal :=
  let p := homeomorphUnitSphereProd E x
  (p.1, radialPowerCoordinate (Module.finrank ℝ E) p.2)

theorem measurePreserving_polarVolumeCoordinate :
    MeasurePreserving (polarVolumeCoordinate E)
      (((volume : Measure E) (ball 0 1))⁻¹ •
        (volume : Measure E).comap (Subtype.val : ↥(({0}ᶜ : Set E)) → E))
      ((sphereLaw E).prod ((volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ))) := by
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let S := (volume : Measure E).toSphere
  let M := (volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ)
  let _ : SigmaFinite M := positive_volume_sigmaFinite
  let B := (volume : Measure E) (ball 0 1)
  let D := (volume : Measure E).comap (Subtype.val : ↥(({0}ᶜ : Set E)) → E)
  have h1 : MeasurePreserving (homeomorphUnitSphereProd E) D (S.prod (Measure.volumeIoiPow (d-1))) :=
    Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)
  have h2 : MeasurePreserving (radialPowerCoordinate d) (Measure.volumeIoiPow (d-1))
      ((d:ℝ≥0∞)⁻¹ • M) := by
    refine ⟨?_, map_radialPowerCoordinate d hd⟩
    have h : Measurable (fun x : PositiveReal => (x:ℝ)^d) := by fun_prop
    exact h.subtype_mk
  have h3 := ((MeasurePreserving.id S).prod h2).comp h1
  have hB0 : B ≠ 0 := (isOpen_ball.measure_pos (volume : Measure E) ⟨0, by simp⟩).ne'
  have hBf : B ≠ ∞ := measure_ball_ne_top
  change MeasurePreserving (polarVolumeCoordinate E) (B⁻¹ • D)
    (((S univ)⁻¹ • S).prod M)
  refine ⟨h3.measurable,?_⟩
  rw [Measure.map_smul, show (D.map (polarVolumeCoordinate E)) = S.prod ((d:ℝ≥0∞)⁻¹ • M) from h3.map_eq,
    Measure.prod_smul_right, smul_smul, Measure.prod_smul_left]
  congr 1
  change B⁻¹*(d:ℝ≥0∞)⁻¹=((volume : Measure E).toSphere univ)⁻¹
  rw [Measure.toSphere_apply_univ, show ((Module.finrank ℝ E : ℕ):ℝ≥0∞) = d by rfl,
    ENNReal.mul_inv (Or.inr hBf) (Or.inr hB0), mul_comm]

#print axioms sphereLaw_probability
#print axioms measurePreserving_polarVolumeCoordinate
end DistanceVariancePolar

namespace DistanceVariancePolar

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

noncomputable def reconstructPoint (q : sphere (0:E) 1 × PositiveReal) : E :=
  (radialRootCoordinate (Module.finrank ℝ E) q.2 : ℝ) • q.1.1

omit [MeasurableSpace E] [BorelSpace E] in
theorem reconstruct_polarVolumeCoordinate (x : ↥(({0}ᶜ : Set E))) :
    reconstructPoint E (polarVolumeCoordinate E x) = (x : E) := by
  let p := homeomorphUnitSphereProd E x
  have hp := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
  rw [homeomorphUnitSphereProd_symm_apply_coe] at hp
  change (p.2 : ℝ) • p.1.1 = (x : E) at hp
  change ((((p.2 : ℝ)^(Module.finrank ℝ E))^((Module.finrank ℝ E : ℝ)⁻¹)) : ℝ) • p.1.1 = (x : E)
  rw [Real.pow_rpow_inv_natCast p.2.2.le (Module.finrank_pos : 0 < Module.finrank ℝ E).ne']
  exact hp

omit [Nontrivial E] in
theorem measurable_reconstructPoint : Measurable (reconstructPoint E) := by
  change Measurable (fun q : sphere (0:E) 1 × PositiveReal =>
     ((q.2 : ℝ)^((Module.finrank ℝ E : ℝ)⁻¹)) • (q.1 : E))
  fun_prop

def volumeShell (u v : ℝ) : Set E := {x | u ≤ ‖x‖^(Module.finrank ℝ E) ∧ ‖x‖^(Module.finrank ℝ E) ≤ v}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem volumeShell_measurable (u v : ℝ) : MeasurableSet (volumeShell E u v) :=
  (isClosed_Icc.preimage (continuous_norm.pow _)).measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem volumeShell_polar_preimage (u v : ℝ) :
    polarVolumeCoordinate E ⁻¹'
      ((univ : Set (sphere (0:E) 1)) ×ˢ ((Subtype.val : PositiveReal → ℝ) ⁻¹' Icc u v)) =
    (Subtype.val : ↥(({0}ᶜ : Set E)) → E) ⁻¹' volumeShell E u v := by
  ext x
  change True ∧ ((homeomorphUnitSphereProd E x).2.1^(Module.finrank ℝ E) ∈ Icc u v) ↔ _
  rw [homeomorphUnitSphereProd_apply_snd_coe]
  simp [volumeShell]

/-- Shells become a product of angular probability and a Lebesgue interval
in the volume coordinate. The normalization is the unit-ball volume. -/
theorem map_reconstructPoint_restricted {u v : ℝ} :
    (((sphereLaw E).prod
      (((volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ)).restrict
        ((Subtype.val : PositiveReal → ℝ) ⁻¹' Icc u v)))).map (reconstructPoint E) =
    (((volume : Measure E) (ball 0 1))⁻¹ • (volume : Measure E)).restrict (volumeShell E u v) := by
  let F := polarVolumeCoordinate E
  let G := reconstructPoint E
  let B := (volume : Measure E) (ball 0 1)
  let C := (volume : Measure E).comap (Subtype.val : ↥(({0}ᶜ : Set E)) → E)
  let D := (volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ)
  let _ : SigmaFinite D := positive_volume_sigmaFinite
  let _ : IsProbabilityMeasure (sphereLaw E) := sphereLaw_probability E
  let S := volumeShell E u v
  let I := ((Subtype.val : PositiveReal → ℝ) ⁻¹' Icc u v)
  let T := (univ : Set (sphere (0:E) 1)) ×ˢ I
  let M := B⁻¹ • C
  let N := (sphereLaw E).prod D
  have hMP : MeasurePreserving F M N := measurePreserving_polarVolumeCoordinate E
  have hI : MeasurableSet I := measurable_subtype_coe measurableSet_Icc
  have hT : MeasurableSet T := MeasurableSet.univ.prod hI
  have hS : MeasurableSet S := volumeShell_measurable E u v
  have hpre : F ⁻¹' T = (Subtype.val : ↥(({0}ᶜ : Set E)) → E) ⁻¹' S :=
    volumeShell_polar_preimage E u v
  have hRest : (M.restrict (F ⁻¹' T)).map F = N.restrict T := by
    ext U hU
    rw [Measure.map_apply hMP.measurable hU, Measure.restrict_apply (hMP.measurable hU),
      Measure.restrict_apply hU, ← preimage_inter, ← Measure.map_apply hMP.measurable (hU.inter hT),
      hMP.map_eq]
  have hprod : (sphereLaw E).prod (D.restrict I) = N.restrict T := by
    simpa [N, T, Measure.restrict_univ] using
      (Measure.prod_restrict (μ := sphereLaw E) (ν := D) (univ : Set (sphere (0:E) 1)) I)
  have hcompose : G ∘ F = (Subtype.val : ↥(({0}ᶜ : Set E)) → E) :=
    funext (reconstruct_polarVolumeCoordinate E)
  change ((sphereLaw E).prod (D.restrict I)).map G = (B⁻¹ • (volume : Measure E)).restrict S
  rw [hprod, ← hRest, Measure.map_map (measurable_reconstructPoint E) hMP.measurable, hcompose, hpre]
  ext U hU
  rw [Measure.map_apply measurable_subtype_coe hU, Measure.restrict_apply (measurable_subtype_coe hU),
    Measure.restrict_apply hU, Measure.smul_apply, Measure.smul_apply]
  congr 1
  rw [← preimage_inter, show C = Measure.comap (Subtype.val : ↥(({0}ᶜ : Set E)) → E) volume from rfl,
      ← Measure.map_apply measurable_subtype_coe (hU.inter hS),
      map_comap_subtype_coe (measurableSet_singleton (0:E)).compl,
      Measure.restrict_apply (hU.inter hS)]
  exact measure_inter_conull (by simp)

#print axioms map_reconstructPoint_restricted
end DistanceVariancePolar

namespace VarianceQuantitativeConcavity
open VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mixed_unit_sphere_distance_bound {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hv : 0 < r+s) {x y : E} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    (r+s)*((1-(r-s)^2/(r+s)^2)*(‖x-y‖/2)+(r-s)^2/(r+s)^2) ≤ ‖r • x-s • y‖ := by
  let v := r+s
  let n := ‖x-y‖
  let θ := (r-s)^2/v^2
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hONE : θ ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hv)).mpr
    nlinarith [mul_nonneg hr hs]
  have hz : ‖r • x-s • y‖^2 = r*s*n^2+(r-s)^2 := by
    unfold n
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs,
      hx, hy, mul_one, one_pow, real_inner_smul_left, real_inner_smul_right]
    ring
  have hvθ : v^2*θ=(r-s)^2 := by
    have hv0 : v ≠ 0 := hv.ne'
    unfold θ
    field_simp [hv0]
  have hvθ' : v^2*(1-θ)=4*r*s := by unfold v at *; nlinarith only [hvθ]
  change v*((1-θ)*(n/2)+θ) ≤ ‖r • x-s • y‖
  apply (sq_le_sq₀ (by unfold v n; positivity) (norm_nonneg _)).mp
  have hsq : ‖r • x-s • y‖^2 - (v*((1-θ)*(n/2)+θ))^2 =
      v^2*θ*(1-θ)*(1-n/2)^2 := by
    rw [hz]
    linear_combination -hvθ - ((n/2)^2)*hvθ'
  linarith only [hsq, mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg v) hθ)
    (sub_nonneg.mpr hONE)) (sq_nonneg (1-n/2))]

/-- Sphere-gap lower bound for any centered probability measure supported
on the unit sphere. The actual Haar angular law will be one instance. -/
theorem mixed_unit_sphere_gap (μ : Measure E) [IsProbabilityMeasure μ]
    (he : ∀ᵐ x ∂μ, ‖x‖=1) (hcenter : (∫ x : E, x ∂μ)=0)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : 0 < r+s) :
    2*(∫ p : E×E, ‖r • p.1-s • p.2‖ ∂μ.prod μ)-(r+s)*innerSpaceMean μ μ ≥
      (2-Real.sqrt 2)*(r-s)^2/(r+s) := by
  let v := r+s
  let θ := (r-s)^2/v^2
  let n (p : E×E) := ‖p.1-p.2‖
  let D (p : E×E) := ‖r•p.1-s•p.2‖
  let m := innerSpaceMean μ μ
  have h1 : Integrable (fun x : E => ‖x‖) μ :=
    (integrable_const (1:ℝ)).congr (he.mono (fun x hx => hx.symm))
  have h2 : Integrable (fun x : E => ‖x‖^2) μ :=
    (integrable_const (1:ℝ)).congr (he.mono fun x hx => by simp [hx])
  have hFst : Measure.QuasiMeasurePreserving (Prod.fst : E×E → E) (μ.prod μ) μ := Measure.quasiMeasurePreserving_fst
  have hSnd : Measure.QuasiMeasurePreserving (Prod.snd : E×E → E) (μ.prod μ) μ := Measure.quasiMeasurePreserving_snd
  have hboth : ∀ᵐ p ∂μ.prod μ, ‖p.1‖=1 ∧ ‖p.2‖=1 :=
    (hFst.tendsto_ae.eventually he).and (hSnd.tendsto_ae.eventually he)
  have hnB : ∀ᵐ p ∂μ.prod μ, n p ≤ 2 := hboth.mono (fun p hp => by
    exact (norm_sub_le _ _).trans (by rw [hp.1,hp.2]; norm_num))
  have hn : Integrable n (μ.prod μ) := by
    apply (integrable_const (2:ℝ)).mono' (by unfold n; fun_prop)
    filter_upwards [hnB] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hp
  have hn2 : Integrable (fun p => (n p)^2) (μ.prod μ) := by
    apply (integrable_const (4:ℝ)).mono' (by unfold n; fun_prop)
    filter_upwards [hnB] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [show 0 ≤ n p by unfold n; positivity]
  have hD : Integrable D (μ.prod μ) := by
    apply (integrable_const (r+s)).mono' (by unfold D; fun_prop)
    filter_upwards [hboth] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,norm_smul,hp.1,hp.2,
      Real.norm_of_nonneg hr,Real.norm_of_nonneg hs,mul_one,mul_one])
  have hmn : 0 ≤ m := integral_nonneg (fun _ => norm_nonneg _)
  have hc : m ≤ Real.sqrt 2 := by
    have hh := (convexOn_pow 2).map_integral_le
      (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall (fun p => show n p ∈ Ici (0:ℝ) from norm_nonneg _)) hn hn2
    change m^2 ≤ (∫ p : E×E, ‖p.1-p.2‖^2 ∂μ.prod μ) at hh
    rw [centered_pair_square μ h1 h2 hcenter] at hh
    have hq : (∫ y : E, ‖y‖^2 ∂μ) = 1 := by
      have hAE : (fun y : E => ‖y‖^2) =ᵐ[μ] (fun _ => 1: E→ℝ) := he.mono (by
        intro y hy
        simp [hy])
      rw [integral_congr_ae hAE, integral_const]
      simp
    rw [hq, mul_one] at hh
    exact (sq_le_sq₀ hmn (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))])
  have hlin : Integrable (fun p : E×E => v*((1-θ)*(n p/2)+θ)) (μ.prod μ) :=
    (((hn.div_const 2).const_mul (1-θ)).add (integrable_const θ)).const_mul v
  have h := integral_mono_ae hlin hD (hboth.mono fun p hp =>
    mixed_unit_sphere_distance_bound hr hs hv hp.1 hp.2)
  rw [MeasureTheory.integral_const_mul,
    integral_add ((hn.div_const 2).const_mul (1-θ)) (integrable_const θ),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_div, integral_const] at h
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  change v*((1-θ)*(m/2)+θ) ≤ _ at h
  change 2*(∫ p, D p ∂μ.prod μ)-v*m ≥ (2-Real.sqrt 2)*(r-s)^2/v
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hg := mul_le_mul_of_nonneg_left hc (mul_nonneg hv.le hθ)
  have hvθ : v*θ=(r-s)^2/v := by unfold θ; field_simp
  have hrhs : (2-Real.sqrt 2)*(r-s)^2/v = v*θ*(2-Real.sqrt 2) := by
    rw [hvθ]
    ring
  rw [hrhs]
  nlinarith only [h,hg]

#print axioms mixed_unit_sphere_gap
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity

theorem stationary_ratio_lower (d t : ℝ) (hd : 2 < d) (ht₀ : 0 < t) (ht₁ : t < 1) :
    (179/50:ℝ)*(d-2)/2 ≤ (1+t^(2-d))/(1-t^2) := by
  let x := -(d-2)*Real.log t
  have hT : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht₁) (by linarith : 0 < 1+t)]
  have h := linear_exp_bound x
  have he : Real.exp x = t^(2-d) := by
    rw [Real.rpow_def_of_pos ht₀]
    congr 1
    unfold x
    ring
  rw [he] at h
  have hq := Real.log_le_sub_one_of_pos (sq_pos_of_pos ht₀)
  rw [Real.log_pow] at hq
  norm_num at hq
  have hx : (d-2)*(1-t^2)/2 ≤ x := by
    have hb := mul_le_mul_of_nonneg_left (show 0 ≤ -(Real.log t)-(1-t^2)/2 by linarith)
      (show 0 ≤ d-2 by linarith)
    unfold x
    nlinarith only [hb]
  apply (le_div_iff₀ hT).mpr
  have hh := mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 179/50)
  nlinarith only [hh,h]

/-- The exact normalized second-order margin is strictly positive in
dimension at least 33, for every admissible ratio and mean ≥ ball mean. -/
theorem stationary_margin_ge33 (d : ℕ) (hd : 33 ≤ d) (t m : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hm : Steinerberger28.gammaMean d ≤ m) :
    1 < m^3 * (((d:ℝ)-1)*((d:ℝ)-3)/(4*Real.sqrt 2*(d:ℝ)^2*((d:ℝ)+2)) *
      ((1+t^(2-(d:ℝ)))/(1-t^2)) + 2*(2-Real.sqrt 2)/(1+t)^3) := by
  let x : ℝ := d
  let s := Real.sqrt 2
  let A := (x-1)*(x-3)/(4*s*x^2*(x+2))
  let B := (179/50:ℝ)*(x-1)*(x-2)*(x-3)/(8*s*x^2*(x+2))
  have hx : (33:ℝ) ≤ x := by unfold x; exact_mod_cast hd
  have hx0 : 0 < x := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hS : 0 ≤ 2-s := by
    have hh : s^2=2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (s-1)]
  have hA : 0 ≤ A := by
    have ha : 0 ≤ x-1 := by linarith
    have hb : 0 ≤ x-3 := by linarith
    unfold A
    positivity
  have hB : 0 ≤ B := by
    have h₁ : 0 ≤ x-1 := by linarith
    have h₂ : 0 ≤ x-2 := by linarith
    have h₃ : 0 ≤ x-3 := by linarith
    unfold B
    positivity
  have he : A*((179/50:ℝ)*(x-2)/2)=B := by
    unfold A B
    field_simp [hs.ne',hx0.ne',show x+2 ≠ 0 by linarith]
    ring
  have ha : B ≤ A*((1+t^(2-x))/(1-t^2)) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (stationary_ratio_lower x t (by linarith) ht₀ ht₁) hA
  have hb : (2-s)/4 ≤ 2*(2-s)/(1+t)^3 := by
    have htp : 0 < 1+t := by linarith
    have hh : (1+t)^3 ≤ 8 := by
      simpa only [show (2:ℝ)^3=8 by norm_num] using
        (pow_le_pow_left₀ htp.le (by linarith : 1+t≤2) 3)
    have h' := div_le_div_of_nonneg_left (show 0 ≤ 2*(2-s) by positivity)
      (pow_pos htp _) hh
    linarith
  have hbase := high_dim_curvature_factor d hd
  have hp : 0 ≤ B+(2-s)/4 := by positivity
  have hm0 : 0 ≤ Steinerberger28.gammaMean d :=
    (by norm_num : (0:ℝ) ≤ 13675/10000).trans (gammaMean_33 d hd).le
  have hm3 : (Steinerberger28.gammaMean d)^3 ≤ m^3 := pow_le_pow_left₀ hm0 hm _
  exact hbase.trans_le (mul_le_mul hm3 (add_le_add ha hb) hp (pow_nonneg (hm0.trans hm) _))

#print axioms stationary_ratio_lower
#print axioms stationary_margin_ge33
end VarianceQuantitativeConcavity

namespace DistanceVariancePolar
open scoped Pointwise

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def antipodalSphere (x : sphere (0:E) 1) : sphere (0:E) 1 :=
  ⟨-x.1, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp x.2⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem measurable_antipodalSphere : Measurable (antipodalSphere E) :=
  measurable_subtype_coe.neg.subtype_mk

omit [Nontrivial E] in
theorem sphereLaw_antipodal :
    (sphereLaw E).map (antipodalSphere E) = sphereLaw E := by
  unfold sphereLaw
  rw [Measure.map_smul]
  congr 1
  ext U hU
  rw [Measure.map_apply (measurable_antipodalSphere E) hU,
    Measure.toSphere_apply' volume ((measurable_antipodalSphere E) hU),
    Measure.toSphere_apply' volume hU]
  let A : Set E := Ioo (0:ℝ) 1 • ((Subtype.val : sphere (0:E) 1 → E) '' U)
  have hA : Ioo (0:ℝ) 1 • ((Subtype.val : sphere (0:E) 1 → E) '' (antipodalSphere E ⁻¹' U)) =
      (fun x : E => -x) ⁻¹' A := by
    ext z
    constructor
    · intro hz
      obtain ⟨r,hr,y,⟨x,hx,rfl⟩,rfl⟩ := hz
      change -(r • x.1) ∈ A
      exact ⟨r,hr,-x.1,⟨antipodalSphere E x,hx,rfl⟩,by simp⟩
    · intro hz
      change -z ∈ A at hz
      obtain ⟨r,hr,y,⟨x,hx,rfl⟩,hz⟩ := hz
      refine ⟨r,hr,-x.1,⟨antipodalSphere E x, ?_, rfl⟩,?_⟩
      · change antipodalSphere E (antipodalSphere E x) ∈ U
        have hh : antipodalSphere E (antipodalSphere E x) = x := by ext; simp [antipodalSphere]
        rwa [hh]
      · change r • (-x.1) = z
        change r • x.1 = -z at hz
        rw [smul_neg, hz, neg_neg]
  rw [hA, (Measure.measurePreserving_neg (volume : Measure E)).measure_preimage_emb measurableEmbedding_neg]

noncomputable def sphereAmbientLaw : Measure E :=
  (sphereLaw E).map (Subtype.val : sphere (0:E) 1 → E)

theorem sphereAmbientLaw_probability : IsProbabilityMeasure (sphereAmbientLaw E) := by
  let _ := sphereLaw_probability E
  exact (sphereLaw E).isProbabilityMeasure_map measurable_subtype_coe.aemeasurable

omit [Nontrivial E] in
theorem sphereAmbientLaw_ae_unit : ∀ᵐ x ∂sphereAmbientLaw E, ‖x‖=1 := by
  rw [sphereAmbientLaw, ae_map_iff measurable_subtype_coe.aemeasurable]
  · exact Filter.Eventually.of_forall fun x : sphere (0:E) 1 => mem_sphere_zero_iff_norm.mp x.2
  · exact measurableSet_eq_fun continuous_norm.measurable measurable_const

omit [Nontrivial E] in
theorem sphereAmbientLaw_centered : (∫ x : E, x ∂sphereAmbientLaw E) = 0 := by
  let σ := sphereAmbientLaw E
  have hMap : σ.map (fun x : E => -x) = σ := by
    unfold σ sphereAmbientLaw
    rw [Measure.map_map measurable_neg measurable_subtype_coe,
      show (fun x : E => -x) ∘ (Subtype.val : sphere (0:E) 1 → E) = Subtype.val ∘ antipodalSphere E from rfl,
      ← Measure.map_map measurable_subtype_coe (measurable_antipodalSphere E), sphereLaw_antipodal]
  have hh := congrArg (fun μ : Measure E => ∫ x : E, x ∂μ) hMap
  rw [measurableEmbedding_neg.integral_map (fun x : E => x)] at hh
  change (∫ x : E, -x ∂σ) = (∫ x : E, x ∂σ) at hh
  rw [integral_neg] at hh
  let b := ∫ x : E, x ∂σ
  have he : -b=b := hh
  have hb : (2:ℝ) • b = 0 := by
    rw [two_smul]
    nth_rw 2 [← he]
    exact add_neg_cancel b
  exact (smul_eq_zero.mp hb).resolve_left (by norm_num)

#print axioms sphereAmbientLaw_centered
end DistanceVariancePolar

namespace DistanceVariancePolar
open scoped Pointwise

theorem map_positive_restrict_coe {u v : ℝ} (hu : 0 ≤ u) :
    (((volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ)).restrict
      ((Subtype.val : PositiveReal → ℝ) ⁻¹' Icc u v)).map (Subtype.val : PositiveReal → ℝ) =
    volume.restrict (Icc u v) := by
  ext S hS
  rw [Measure.map_apply measurable_subtype_coe hS,
    Measure.restrict_apply (measurable_subtype_coe hS), ← preimage_inter,
    ← Measure.map_apply measurable_subtype_coe (hS.inter measurableSet_Icc),
    map_comap_subtype_coe measurableSet_Ioi,
    Measure.restrict_apply (hS.inter measurableSet_Icc), Measure.restrict_apply hS]
  apply measure_inter_conull'
  exact measure_mono_null (t := ({0} : Set ℝ)) (fun x hx => by
    have h₀ : 0 ≤ x := hu.trans hx.1.2.1
    have h₁ : x ≤ 0 := le_of_not_gt hx.2
    exact Set.mem_singleton_iff.mpr (le_antisymm h₁ h₀)) (measure_singleton 0)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

noncomputable def reconstructReal (q : sphere (0:E) 1 × ℝ) : E :=
  (q.2^((Module.finrank ℝ E : ℝ)⁻¹)) • q.1.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_reconstructReal : Continuous (reconstructReal E) := by
  unfold reconstructReal
  have hc := Real.continuous_rpow_const (q := ((Module.finrank ℝ E : ℝ)⁻¹)) (by positivity)
  exact (hc.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)

theorem map_reconstructReal_shell {u v : ℝ} (hu : 0 ≤ u) :
    ((sphereLaw E).prod (volume.restrict (Icc u v))).map (reconstructReal E) =
      (((volume : Measure E) (ball 0 1))⁻¹ • (volume : Measure E)).restrict (volumeShell E u v) := by
  let _ := sphereLaw_probability E
  let I := ((Subtype.val : PositiveReal → ℝ) ⁻¹' Icc u v)
  let D := ((volume : Measure ℝ).comap (Subtype.val : PositiveReal → ℝ)).restrict I
  let H := Prod.map (id : sphere (0:E) 1 → sphere (0:E) 1) (Subtype.val : PositiveReal → ℝ)
  have hD : SigmaFinite D := by
    have h := positive_volume_sigmaFinite
    unfold D
    infer_instance
  have hH : Measurable H := measurable_id.prodMap measurable_subtype_coe
  have hp : ((sphereLaw E).prod D).map H = (sphereLaw E).prod (volume.restrict (Icc u v)) := by
    unfold H
    rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe, Measure.map_id]
    congr 1
    exact map_positive_restrict_coe hu
  rw [← hp, Measure.map_map (continuous_reconstructReal E).measurable hH]
  exact map_reconstructPoint_restricted E

/-- Single-shell averages in the volume coordinate, with no derivative
under the distance integral. -/
theorem integral_shell_volumeCoordinate {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (f : E → ℝ) (hf : Measurable f)
    (hI : Integrable (f ∘ reconstructReal E) ((sphereLaw E).prod (volume.restrict (Icc u v)))) :
    (∫ x : E, f x ∂(((volume : Measure E) (ball 0 1))⁻¹ • (volume : Measure E)).restrict (volumeShell E u v)) =
      ∫ s : ℝ in u..v, ∫ ω : sphere (0:E) 1, f (s^((Module.finrank ℝ E : ℝ)⁻¹) • ω.1) ∂sphereLaw E := by
  let _ := sphereLaw_probability E
  rw [← map_reconstructReal_shell E hu,
      integral_map (continuous_reconstructReal E).measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, (f ∘ reconstructReal E) p ∂(sphereLaw E).prod (volume.restrict (Icc u v))) = _
  rw [integral_prod_symm _ hI, intervalIntegral.integral_of_le huv,
    ← restrict_Ioc_eq_restrict_Icc]
  rfl

#print axioms map_reconstructReal_shell
#print axioms integral_shell_volumeCoordinate
end DistanceVariancePolar

namespace DistanceVariancePolar
open MeasureTheory Set
open scoped ENNReal

/-- Fubini for continuous functions on two ordered real intervals. -/
theorem intervalIntegral_swap_continuous {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (g : ℝ×ℝ → ℝ) (hg : Continuous g) :
    (∫ x : ℝ in a..b, ∫ y : ℝ in c..d, g (x,y)) =
      ∫ y : ℝ in c..d, ∫ x : ℝ in a..b, g (x,y) := by
  have hcompact : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have h : IntegrableOn g (Icc a b ×ˢ Icc c d) := hg.continuousOn.integrableOn_compact hcompact
  have h' := h.mono_set (show Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d
    from Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h'
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact integral_integral_swap h'

/-- First moment obtained by differentiating a moving interval with
continuous integrand evaluated at two endpoints. -/
theorem moving_interval_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun z : ℝ => ∫ s : ℝ in z..z+1, f s) (f (u+1)-f u) u := by
  let F (z : ℝ) := ∫ s : ℝ in (0:ℝ)..z, f s
  have hF (z : ℝ) : HasDerivAt F (f z) z :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h : HasDerivAt (fun z : ℝ => F (z+1)-F z) (f (u+1)-f u) u := by
    have h₁ := (hF (u+1)).comp u ((hasDerivAt_id u).add_const 1)
    change HasDerivAt ((F ∘ (fun x : ℝ => x+1))-F) (f (u+1)-f u) u
    simpa only [one_mul,mul_one,id_eq] using h₁.sub (hF u)
  convert h using 1
  funext z
  unfold F
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 _) (hf.intervalIntegrable 0 _)]

#print axioms intervalIntegral_swap_continuous
#print axioms moving_interval_hasDerivAt
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Shell volume measure, normalized by the unit-ball volume, but not
the shell length. Its mass is exactly the length in volume coordinates. -/
noncomputable def volumeShellMeasure (u v : ℝ) : Measure E :=
  (((volume : Measure E) (ball 0 1))⁻¹ • (volume : Measure E)).restrict (volumeShell E u v)

theorem volumeShellMeasure_mass {u v : ℝ} (hu : 0 ≤ u) :
    volumeShellMeasure E u v univ = ENNReal.ofReal (v-u) := by
  let _ := sphereLaw_probability E
  rw [volumeShellMeasure, ← map_reconstructReal_shell E hu,
    Measure.map_apply (continuous_reconstructReal E).measurable MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
    Measure.restrict_apply_univ, Real.volume_Icc]

theorem volumeShellMeasure_one_centered {u : ℝ} (hu : 0 ≤ u) :
    CenteredCappedLaw (((volume : Measure E) (ball 0 1))⁻¹) (volumeShellMeasure E u (u+1)) := by
  let d := Module.finrank ℝ E
  let R : ℝ := (u+1)^((d:ℝ)⁻¹)
  have hd : 0 < d := Module.finrank_pos
  have hR : 0 < R := by unfold R; positivity
  apply symmetric_cap_restrict_feasible _ _ (volumeShell_measurable E u (u+1)) R
  · intro x hx
    have hRpow : R^d = u+1 := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le hd.ne').mp
    rw [hRpow]
    exact hx.2
  · intro x
    simp only [volumeShell,mem_ofPred_eq,norm_neg]
  · rw [← Measure.restrict_apply_univ, ← volumeShellMeasure,
      volumeShellMeasure_mass E hu]
    norm_num

theorem integral_shell_volumeCoordinate_continuous {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (f : E → ℝ) (hf : Continuous f) :
    (∫ x : E, f x ∂volumeShellMeasure E u v) =
      ∫ s : ℝ in u..v, ∫ ω : sphere (0:E) 1, f (s^((Module.finrank ℝ E : ℝ)⁻¹) • ω.1) ∂sphereLaw E := by
  let _ := sphereLaw_probability E
  let : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply integral_shell_volumeCoordinate E hu huv f hf.measurable
  rw [← Measure.restrict_univ (μ := sphereLaw E), Measure.prod_restrict]
  exact (hf.comp (continuous_reconstructReal E)).continuousOn.integrableOn_compact
    (isCompact_univ.prod isCompact_Icc)


/-- The spherical angular integral is Lipschitz in the vector and scalar
radius before composition with the real-power radius. -/
theorem spherePotential_lipschitz :
    LipschitzWith 2 (fun p : E×ℝ =>
      ∫ η : sphere (0:E) 1, ‖p.1-p.2 • η.1‖ ∂sphereLaw E) := by
  let _ := sphereLaw_probability E
  let f (p : E×ℝ) (η : sphere (0:E) 1) := ‖p.1-p.2 • η.1‖
  have hi (p : E×ℝ) : Integrable (f p) (sphereLaw E) := by
    apply (integrable_const (‖p.1‖+‖p.2‖)).mono' (by unfold f; fun_prop)
    exact Filter.Eventually.of_forall fun η => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, mem_sphere_zero_iff_norm.mp η.2,mul_one])
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  rw [← integral_sub (hi p) (hi q)]
  have hN : (sphereLaw E).real univ = 1 := by simp [measureReal_def]
  have hb : ∀ᵐ η ∂sphereLaw E, ‖f p η-f q η‖ ≤ 2*‖p-q‖ := by
    refine Filter.Eventually.of_forall (fun η => ?_)
    have hh : (p.1-p.2 • η.1) - (q.1-q.2 • η.1) =
        (p.1-q.1)-(p.2-q.2) • η.1 := by module
    calc
      ‖f p η-f q η‖ ≤ ‖(p.1-p.2 • η.1)-(q.1-q.2 • η.1)‖ := by
        simpa only [f,Real.norm_eq_abs] using abs_norm_sub_norm_le _ _
      _ ≤ ‖p.1-q.1‖+‖p.2-q.2‖ := by
        rw [hh]
        exact (norm_sub_le _ _).trans_eq
          (by rw [norm_smul,mem_sphere_zero_iff_norm.mp η.2,mul_one])
      _ ≤ 2*‖p-q‖ := by
        rw [Prod.norm_def, Prod.fst_sub,Prod.snd_sub,two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by rw [hN,mul_one])

/-- Angular pair distance averaged over the product sphere, expressed as
a kernel in the two radial volume coordinates. -/
noncomputable def angularVolumeKernel (s t : ℝ) : ℝ :=
  ∫ ω : sphere (0:E) 1, ∫ η : sphere (0:E) 1,
    ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • ω.1-t^((Module.finrank ℝ E : ℝ)⁻¹) • η.1‖ ∂sphereLaw E ∂sphereLaw E

theorem shell_pair_mean_volume_coordinates {u : ℝ} (hu : 0 ≤ u) :
    innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) =
        ∫ s in u..u+1, ∫ t in u..u+1, angularVolumeKernel E s t := by
  let μ := volumeShellMeasure E u (u+1)
  let d := Module.finrank ℝ E
  have hμ := volumeShellMeasure_one_centered E hu
  let _ := hμ.probability
  let _ := sphereLaw_probability E
  have hc : Continuous (distancePotential μ) := (potential_lipschitz μ hμ.firstMoment).continuous
  change innerSpaceMean μ μ = _
  rw [← potential_integral μ μ hμ.firstMoment hμ.firstMoment]
  rw [integral_shell_volumeCoordinate_continuous E hu (by linarith : u ≤ u+1) _ hc]
  have he (s : ℝ) (ω : sphere (0:E) 1) :
      distancePotential μ (s^((d:ℝ)⁻¹) • ω.1) =
        ∫ t : ℝ in u..u+1, ∫ η : sphere (0:E) 1,
          ‖s^((d:ℝ)⁻¹) • ω.1-t^((d:ℝ)⁻¹) • η.1‖ ∂sphereLaw E := by
    exact integral_shell_volumeCoordinate_continuous E hu (by linarith)
      _ (continuous_norm.comp (continuous_const.sub continuous_id))
  apply intervalIntegral.integral_congr
  intro s _
  change (∫ ω : sphere (0:E) 1, distancePotential μ (s^((d:ℝ)⁻¹) • ω.1) ∂sphereLaw E) = _
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun ω => he s ω))]
  simp_rw [intervalIntegral.integral_of_le (by linarith : u ≤ u+1)]
  have hsC : Continuous (fun q : sphere (0:E) 1 × ℝ =>
      ∫ η : sphere (0:E) 1, ‖s^((d:ℝ)⁻¹) • q.1.1-q.2^((d:ℝ)⁻¹) • η.1‖ ∂sphereLaw E) := by
    have hLip := spherePotential_lipschitz E
    let H (q : sphere (0:E) 1 × ℝ) : E×ℝ := (s^((d:ℝ)⁻¹) • q.1.1,q.2^((d:ℝ)⁻¹))
    have hH : Continuous H := by
      unfold H
      apply Continuous.prodMk
      · fun_prop
      · exact (Real.continuous_rpow_const (by positivity)).comp continuous_snd
    exact hLip.continuous.comp hH
  let f (q : sphere (0:E) 1 × ℝ) :=
    ∫ η : sphere (0:E) 1, ‖s^((d:ℝ)⁻¹) • q.1.1-q.2^((d:ℝ)⁻¹) • η.1‖ ∂sphereLaw E
  have hI : Integrable f ((sphereLaw E).prod (volume.restrict (Ioc u (u+1)))) := by
    let : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    rw [← Measure.restrict_univ (μ := sphereLaw E), Measure.prod_restrict]
    apply IntegrableOn.mono_set (t := (univ : Set (sphere (0:E) 1)) ×ˢ Icc u (u+1)) _ (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
    exact hsC.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
  exact integral_integral_swap hI

end DistanceVariancePolar

#print axioms DistanceVariancePolar.shell_pair_mean_volume_coordinates

namespace DistanceVariancePolar
open Asymptotics
open scoped Interval

noncomputable def unitWindow (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in u..u+1, f s

noncomputable def boundaryIncrement (f : ℝ → ℝ) (u h : ℝ) : ℝ :=
  (∫ s in u+1..u+1+h, f s)-(∫ s in u..u+h, f s)

theorem unitWindow_increment (f : ℝ → ℝ) (hf : Continuous f) (u h : ℝ) :
    unitWindow f (u+h)-unitWindow f u = boundaryIncrement f u h := by
  let P (t : ℝ) := ∫ s in (0:ℝ)..t, f s
  have he (a b : ℝ) : (∫ s in a..b, f s) = P b-P a :=
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 b)
      (hf.intervalIntegrable 0 a)).symm
  unfold unitWindow boundaryIncrement
  simp_rw [he, show u+h+1=u+1+h by ring]
  ring

theorem boundaryIncrement_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (u h : ℝ) :
    boundaryIncrement (f-g) u h = boundaryIncrement f u h-boundaryIncrement g u h := by
  unfold boundaryIncrement
  simp only [Pi.sub_apply, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  ring

theorem norm_boundaryIncrement_le (f : ℝ → ℝ) (u h C : ℝ) (hh : |h|≤1)
    (hbound : ∀ s ∈ Icc (u-1) (u+2), ‖f s‖ ≤ C) :
    ‖boundaryIncrement f u h‖ ≤ 2*C*|h| := by
  have hlow := (abs_le.mp hh).1
  have hhi := (abs_le.mp hh).2
  have hb₀ (s : ℝ) (hs : s ∈ Ι u (u+h)) : ‖f s‖ ≤ C := by
    apply hbound
    exact ⟨(le_min (by linarith) (by linarith)).trans hs.1.le,
      hs.2.trans (max_le (by linarith) (by linarith))⟩
  have hb₁ (s : ℝ) (hs : s ∈ Ι (u+1) (u+1+h)) : ‖f s‖ ≤ C := by
    apply hbound
    exact ⟨(le_min (by linarith) (by linarith)).trans hs.1.le,
      hs.2.trans (max_le (by linarith) (by linarith))⟩
  have h₀ := intervalIntegral.norm_integral_le_of_norm_le_const hb₀
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const hb₁
  rw [show u+h-u=h by ring] at h₀
  rw [show u+1+h-(u+1)=h by ring] at h₁
  unfold boundaryIncrement
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₀).trans_eq (by ring))

theorem continuous_unitWindow_kernel (K : ℝ×ℝ → ℝ) (hK : Continuous K) (u : ℝ) :
    Continuous (fun s : ℝ => unitWindow (fun t : ℝ => K (s,t)) u) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure ℝ)) (f := fun s t : ℝ => K (s,t)) hK (isCompact_Icc (a := u) (b := u+1))
  simpa only [unitWindow, intervalIntegral.integral_of_le (show u ≤ u+1 by linarith),
    restrict_Ioc_eq_restrict_Icc] using h

noncomputable def kernelWindow (K : ℝ×ℝ → ℝ) (x y : ℝ) : ℝ :=
  unitWindow (fun s => unitWindow (fun t => K (s,t)) y) x

theorem kernelWindow_comm {K : ℝ×ℝ → ℝ} (hK : Continuous K)
    (hSym : ∀ s t : ℝ, K (s,t)=K (t,s)) (a b : ℝ) :
    kernelWindow K a b = kernelWindow K b a := by
  unfold kernelWindow unitWindow
  rw [intervalIntegral_swap_continuous (show a ≤ a+1 by linarith) (show b ≤ b+1 by linarith) K hK]
  simp_rw [hSym]

/-- Moving-box derivative for a symmetric continuous kernel. No derivative
of the kernel is required: the term with two moving boundaries is O(h²). -/
theorem kernelWindow_diagonal_hasDerivAt {K : ℝ×ℝ → ℝ}
    (hK : Continuous K) (hSym : ∀ s t : ℝ, K (s,t)=K (t,s)) (u : ℝ) :
    HasDerivAt (fun x : ℝ => kernelWindow K x x)
      (2*(unitWindow (fun t => K (u+1,t)) u-unitWindow (fun t => K (u,t)) u)) u := by
  let F (v s : ℝ) := unitWindow (fun t => K (s,t)) v
  let M (v : ℝ) := kernelWindow K v v
  let A (v : ℝ) := 2*kernelWindow K v u
  let Z (h : ℝ) := boundaryIncrement (F (u+h)-F u) u h
  have hF (v : ℝ) : Continuous (F v) := continuous_unitWindow_kernel K hK v
  have hident (h : ℝ) :
      (M (u+h)-A (u+h))-(M u-A u)=Z h := by
    have h1 := unitWindow_increment (F (u+h)) (hF (u+h)) u h
    have h2 := unitWindow_increment (F u) (hF u) u h
    change kernelWindow K (u+h) (u+h)-kernelWindow K u (u+h) = _ at h1
    change kernelWindow K (u+h) u-kernelWindow K u u = _ at h2
    rw [kernelWindow_comm hK hSym u (u+h)] at h1
    unfold M A Z
    rw [boundaryIncrement_sub _ _ (hF (u+h)) (hF u), ← h1, ← h2]
    ring
  let I := Icc (u-1) (u+2)
  have hcompact : IsCompact ((fun z : ℝ×ℝ => ‖K z‖) '' (I ×ˢ I)) :=
    (isCompact_Icc.prod isCompact_Icc).image hK.norm
  obtain ⟨C,hC⟩ := hcompact.bddAbove
  have hib : ∀ s ∈ I, ∀ t ∈ I, ‖K (s,t)‖ ≤ C := by
    intro s hs t ht
    exact hC (mem_image_of_mem _ ⟨hs,ht⟩)
  have hz : Z =O[𝓝 0] (fun h : ℝ => h^2) := by
    apply Asymptotics.IsBigO.of_bound (4*C)
    have hneigh : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hneigh] with h hh
    have hh' : |h|≤1 := abs_le.mpr ⟨hh.1.le,hh.2.le⟩
    have hbd : ∀ s ∈ I, ‖(F (u+h)-F u) s‖ ≤ 2*C*|h| := by
      intro s hs
      have hc : Continuous (fun t : ℝ => K (s,t)) := hK.comp (by fun_prop)
      have he := unitWindow_increment (fun t => K (s,t)) hc u h
      change F (u+h) s-F u s = _ at he
      simp only [Pi.sub_apply,he]
      exact norm_boundaryIncrement_le _ _ _ _ hh' (hib s hs)
    have hres := norm_boundaryIncrement_le (F (u+h)-F u) u h _ hh' hbd
    unfold Z
    rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs] 
    have hEq : 2*(2*C*|h|)*|h|=4*C*|h|^2 := by
      ring
    rwa [hEq] at hres
  have hsmall := hz.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (show 1 < (2:ℕ) by decide))
  have hder0 : HasDerivAt (fun x => M x-A x) 0 u := by
    apply hasDerivAt_iff_isLittleO_nhds_zero.2
    simp only [smul_zero,sub_zero,pow_one] at hsmall ⊢
    exact hsmall.congr (fun h => (hident h).symm) (fun _ => rfl)
  have hderA := (moving_interval_hasDerivAt (F u) (hF u) u).const_mul (2:ℝ)
  have hder := hder0.add hderA
  have he : (fun x => M x - A x) + (fun y => 2 * ∫ s in y..y+1, F u s) = M := by
    funext v
    change (M v-A v)+A v = M v
    ring
  rw [he, zero_add] at hder
  exact hder

#print axioms kernelWindow_diagonal_hasDerivAt
end DistanceVariancePolar

