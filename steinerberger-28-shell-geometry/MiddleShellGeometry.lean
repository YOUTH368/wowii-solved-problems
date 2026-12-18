import AngularVolumeSeries
import AngularExplicitSeries
import UniqueVerifiedCoupledGamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import GeFiveAll

open Set MeasureTheory VarianceSphereHeight GenericAngularODE
open scoped Interval
namespace VarianceAngularSeries
noncomputable section

theorem angular_volume_kernel_swap {n : ℕ} (hn : 2 ≤ n)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    DistanceVariancePolar.angularVolumeKernel (Space n) x y =
      DistanceVariancePolar.angularVolumeKernel (Space n) y x := by
  rw [angular_volume_kernel_eq hn hx hy, angular_volume_kernel_eq hn hy hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro z _
  change sphereWeight n z * Real.sqrt (chordSq (volumeRadius n x) (volumeRadius n y) z) =
    sphereWeight n z * Real.sqrt (chordSq (volumeRadius n y) (volumeRadius n x) z)
  rw [show chordSq (volumeRadius n x) (volumeRadius n y) z =
    chordSq (volumeRadius n y) (volumeRadius n x) z by unfold chordSq; ring]

theorem angular_volume_kernel_power_series {n : ℕ} (hn : 2 ≤ n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    DistanceVariancePolar.angularVolumeKernel (Space n) x y =
      ∑' j : ℕ, angularCoeff (sphereExponent n) j *
        ((max x y)^((1-2*(j:ℝ))/((n+1:ℕ):ℝ)) *
          (min x y)^((2*(j:ℝ))/((n+1:ℕ):ℝ))) := by
  have hh {u v : ℝ} (hu : 0 < u) (huv : u < v) :
      DistanceVariancePolar.angularVolumeKernel (Space n) v u =
        ∑' j : ℕ, angularCoeff (sphereExponent n) j *
          (v^((1-2*(j:ℝ))/((n+1:ℕ):ℝ)) * u^((2*(j:ℝ))/((n+1:ℕ):ℝ))) := by
    have hv := hu.trans huv
    have hD : 0 < (((n+1:ℕ):ℝ)) := by positivity
    have hR : 0 < volumeRadius n v := Real.rpow_pos_of_pos hv _
    have hU : 0 < volumeRadius n u := Real.rpow_pos_of_pos hu _
    have hlt : volumeRadius n u < volumeRadius n v :=
      Real.rpow_lt_rpow hu.le huv (inv_pos.mpr hD)
    have hr : (volumeRadius n u / volumeRadius n v) ∈ Ico (0:ℝ) 1 :=
      ⟨div_nonneg hU.le hR.le, (div_lt_iff₀ hR).2 (by simpa only [one_mul] using hlt)⟩
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 ≤ sphereExponent n := by unfold sphereExponent; linarith
    rw [angular_volume_kernel_eq_normalized hn hu.le hv, angular_integral_eq_explicit_series hp hr, ← tsum_mul_left]
    apply tsum_congr
    intro j
    let d : ℝ := ((n+1:ℕ):ℝ)
    let T := volumeRadius n u / volumeRadius n v
    have hT : 0 ≤ T := hr.1
    have hPow (z : ℝ) (hz : 0 ≤ z) :
        (volumeRadius n z)^((2:ℝ)*(j:ℝ)) = z^((2*(j:ℝ))/d) := by
      unfold volumeRadius
      rw [← Real.rpow_mul hz, show d⁻¹*(2*(j:ℝ)) = 2*(j:ℝ)/d by ring]
    have hTpow : ((T)^2)^j = T^((2:ℝ)*(j:ℝ)) := by
      rw [Real.rpow_mul hT, Real.rpow_two, Real.rpow_natCast]
    change volumeRadius n v * (angularCoeff (sphereExponent n) j * (T^2)^j) =
      angularCoeff (sphereExponent n) j * (v^((1-2*(j:ℝ))/d) * u^(2*(j:ℝ)/d))
    rw [hTpow]
    unfold T
    rw [Real.div_rpow hU.le hR.le, hPow u hu.le, hPow v hv.le,
      show (1-2*(j:ℝ))/d = d⁻¹ + -(2*(j:ℝ)/d) by ring, Real.rpow_add hv, Real.rpow_neg hv.le]
    unfold volumeRadius
    ring
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rw [angular_volume_kernel_swap hn hx.le hy.le, max_eq_right hxy.le, min_eq_left hxy.le]
    exact hh hx hxy
  · rw [max_eq_left hyx.le, min_eq_right hyx.le]
    exact hh hy hyx

theorem angular_volume_coeff_summable {n : ℕ} (hn : 2 ≤ n) :
    Summable fun j => |angularCoeff (sphereExponent n) j| := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ sphereExponent n := by unfold sphereExponent; linarith
  exact (angJets_summable_of_second_moment
    (angularRecurrence_summable hp (fun _ => rfl))).1

theorem angular_volume_coeff_nonresonance {n j : ℕ}
    (hj : angularCoeff (sphereExponent n) j ≠ 0) :
    (((n+1:ℕ):ℝ)+1-2*(j:ℝ)) ≠ 0 := by
  intro he
  have he' : (n+1)+1 = 2*j := by
    have h : (((n+1:ℕ):ℝ)+1) = 2*(j:ℝ) := by linarith
    exact_mod_cast h
  let k := j-1
  have hn : n = 2*k := by dsimp [k]; omega
  have hkj : k < j := by dsimp [k]; omega
  have hp : sphereExponent n = (k:ℝ)-1 := by rw [hn]; unfold sphereExponent; push_cast; ring
  apply hj
  exact angSequence_finite (c := (k:ℝ)+1/2) (a := angularCoeff (sphereExponent n)) (by
    intro m
    change angularCoeff (sphereExponent n) m * angularRatio (sphereExponent n) m = _
    rw [angularRatio, hp]
    ring) j hkj

#print axioms angular_volume_coeff_nonresonance
#print axioms angular_volume_kernel_power_series
#print axioms angular_volume_coeff_summable
end
end VarianceAngularSeries
open Set Filter MeasureTheory Metric intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceRadialSeries
def pairPower (α β x y : ℝ) : ℝ := (max x y)^α*(min x y)^β

theorem pairPowerTerm_inner_continuousOn (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (pairPower α β x) (Ioi 0) := by
  intro y hy
  have hy₀ : 0 < y := hy
  have h₁ := Real.continuousAt_rpow_const (max x y) α (Or.inl (lt_max_of_lt_left hx).ne')
  have h₂ := Real.continuousAt_rpow_const (min x y) β (Or.inl (lt_min hx hy₀).ne')
  have hf₁ : ContinuousAt (fun t : ℝ => max x t) y := by fun_prop
  have hf₂ : ContinuousAt (fun t : ℝ => min x t) y := by fun_prop
  exact ((h₁.comp' hf₁).mul (h₂.comp' hf₂)).continuousWithinAt

theorem pairPowerTerm_inner_splits {a b x α β : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b)
    (hα : α ≠ -1) (hβ : -1 < β) :
    (∫ y : ℝ in a..b, pairPower α β x y) =
      (1/(β+1)-1/(α+1))*x^(α+β+1)-
        (a^(β+1)/(β+1))*x^α+(b^(α+1)/(α+1))*x^β := by
  have hx₀ := ha.trans_le hx.1
  have hc := pairPowerTerm_inner_continuousOn α β hx₀
  have h1 : IntervalIntegrable (pairPower α β x) volume a x :=
    (hc.mono (fun y hy => ha.trans_le hy.1)).intervalIntegrable_of_Icc hx.1
  have h2 : IntervalIntegrable (pairPower α β x) volume x b :=
    (hc.mono (fun y hy => hx₀.trans_le hy.1)).intervalIntegrable_of_Icc hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have e1 : (∫ y : ℝ in a..x, pairPower α β x y) =
      x^α*(∫ y : ℝ in a..x, y^β) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp [pairPower,max_eq_left hy.2,min_eq_right hy.2]
  have e2 : (∫ y : ℝ in x..b, pairPower α β x y) =
      x^β*(∫ y : ℝ in x..b, y^α) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp [pairPower,max_eq_right hy.1,min_eq_left hy.1,mul_comm]
  have hz : (0:ℝ) ∉ uIcc x b := by rw [uIcc_of_le hx.2]; exact fun h => (not_le_of_gt hx₀) h.1
  rw [e1,e2,integral_rpow (Or.inl hβ),integral_rpow (Or.inr ⟨hα,hz⟩)]
  have hαp : α+1 ≠ 0 := by intro h; apply hα; linarith
  have hβp : β+1 ≠ 0 := by linarith
  have hA : x^α*x^(β+1)=x^(α+β+1) := by
    rw [← Real.rpow_add hx₀]; congr 1; ring
  have hB : x^β*x^(α+1)=x^(α+β+1) := by
    rw [← Real.rpow_add hx₀]; congr 1; ring
  linear_combination (β+1)⁻¹*hA - (α+1)⁻¹*hB

theorem pairPowerTerm_double_integral {a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hα : α ≠ -1) (hβ : -1 < β) (hγ : -1 < α+β+1) :
    (∫ x : ℝ in a..b, ∫ y : ℝ in a..b, pairPower α β x y) =
      2/(β+1)*((b^(α+β+2)-a^(α+β+2))/(α+β+2) -
        a^(β+1)*(b^(α+1)-a^(α+1))/(α+1)) := by
  have hz : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (not_le_of_gt ha) h.1
  have hiγ : IntervalIntegrable (fun x : ℝ => x^(α+β+1)) volume a b := intervalIntegrable_rpow' hγ
  have hiα : IntervalIntegrable (fun x : ℝ => x^α) volume a b := intervalIntegrable_rpow (Or.inr hz)
  have hiβ : IntervalIntegrable (fun x : ℝ => x^β) volume a b := intervalIntegrable_rpow' hβ
  let f (x : ℝ) := (1/(β+1)-1/(α+1))*x^(α+β+1)-
        (a^(β+1)/(β+1))*x^α+(b^(α+1)/(α+1))*x^β
  have he : (∫ x : ℝ in a..b, ∫ y : ℝ in a..b, pairPower α β x y)=∫ x : ℝ in a..b, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact pairPowerTerm_inner_splits ha hx hα hβ
  rw [he]
  unfold f
  rw [intervalIntegral.integral_add ((hiγ.const_mul _).sub (hiα.const_mul _)) (hiβ.const_mul _),
    intervalIntegral.integral_sub (hiγ.const_mul _) (hiα.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hγ),integral_rpow (Or.inr ⟨hα,hz⟩),integral_rpow (Or.inl hβ)]
  rw [show α+β+1+1 = α+β+2 by ring]
  have ea : a^(α+1)*a^(β+1)=a^(α+β+2) := by rw [← Real.rpow_add ha]; congr 1; ring
  have eb : b^(α+1)*b^(β+1)=b^(α+β+2) := by rw [← Real.rpow_add (ha.trans_le hab)]; congr 1; ring
  have hαp : α+1 ≠ 0 := by intro h; apply hα; linarith
  have hβp : β+1 ≠ 0 := by linarith
  have hγp : α+β+2 ≠ 0 := by linarith
  rw [← ea,← eb]
  field_simp [hαp,hβp,hγp]
  ring


theorem interval_tsum_uniform {a b : ℝ} (hab : a ≤ b) (f : ℕ → ℝ → ℝ)
    (B : ℕ → ℝ) (hB : Summable B)
    (hf : ∀ n, ContinuousOn (f n) (Icc a b))
    (hbound : ∀ n x, x ∈ Icc a b → ‖f n x‖ ≤ B n) :
    (∫ x in a..b, ∑' n, f n x) = ∑' n, ∫ x in a..b, f n x := by
  have hI (n : ℕ) : Integrable (f n) (volume.restrict (Ioc a b)) :=
    ((hf n).intervalIntegrable_of_Icc hab).1
  have hV : ((volume : Measure ℝ).restrict (Ioc a b)).real univ = b-a := by
    rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hUB (n : ℕ) : (∫ x, ‖f n x‖ ∂(volume.restrict (Ioc a b))) ≤ (b-a)*B n := by
    calc
      _ ≤ ∫ _ : ℝ, B n ∂(volume.restrict (Ioc a b)) := by
        apply MeasureTheory.integral_mono_ae (hI n).norm (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hbound n x ⟨hx.1.le,hx.2⟩
      _ = _ := by rw [MeasureTheory.integral_const,hV,smul_eq_mul]
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hI
    (.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _)) hUB (hB.mul_left _))).symm


def volumeDegreeInverse (d : ℕ) : ℝ := (d:ℝ)⁻¹

def radialWTerm (d j : ℕ) (t : ℝ) : ℝ :=
  (2*(d:ℝ)^2/(d+2*j:ℕ)) * ((1-t^(2*d+1))/(2*d+1:ℕ) -
    (t^(d+2*j)-t^(2*d+1))/((d:ℝ)+1-2*j))
  
theorem pairPower_volume_exact {u : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d) (j : ℕ)
    (hj : (d:ℝ)+1-2*j ≠ 0) :
    let R := (u+1)^volumeDegreeInverse d
    let a := u^volumeDegreeInverse d
    (∫ x in u..u+1, ∫ y in u..u+1,
      pairPower ((1-2*(j:ℝ))/d) (2*(j:ℝ)/d) x y) =
        R^(2*d+1) * radialWTerm d j (a/R) := by
  intro R a
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hα : (1-2*(j:ℝ))/d ≠ -1 := by
    intro h
    have hh := (div_eq_iff hd₀.ne').mp h
    apply hj
    linarith
  have hβ₀ : 0 ≤ 2*(j:ℝ)/d := by positivity
  have hβ : -1 < 2*(j:ℝ)/d := by linarith
  have hγ : -1 < (1-2*(j:ℝ))/d+2*(j:ℝ)/d+1 := by
    rw [show (1-2*(j:ℝ))/d+2*(j:ℝ)/d+1=1/(d:ℝ)+1 by ring]
    linarith [show 0 ≤ (1:ℝ)/d by positivity]
  rw [pairPowerTerm_double_integral hu (by linarith) hα hβ hγ]
  have hpower (x : ℝ) (hx : 0 < x) (k l : ℕ) :
      x^(((k:ℝ)-l)/d) = (x^(volumeDegreeInverse d))^k/(x^(volumeDegreeInverse d))^l := by
    unfold volumeDegreeInverse
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
    congr 1
    ring
  have hsum (x : ℝ) (hx : 0 < x) (k : ℕ) : x^((k:ℝ)/d)=(x^(volumeDegreeInverse d))^k := by
    simpa only [Nat.cast_zero,sub_zero,pow_zero,div_one] using hpower x hx k 0
  have h1 : (1-2*(j:ℝ))/d+2*(j:ℝ)/d+2=((2*d+1:ℕ):ℝ)/d := by
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hd₀.ne']
    ring
  have h2 : 2*(j:ℝ)/d+1=((d+2*j:ℕ):ℝ)/d := by
    push_cast
    rw [add_div, div_self hd₀.ne']
    ring
  have h3 : (1-2*(j:ℝ))/d+1=(((d+1:ℕ):ℝ)-(2*j:ℕ))/d := by
    push_cast
    field_simp [hd₀.ne']
    ring
  have hN : 0 < u+1 := by positivity
  rw [h1,h2,h3,hsum _ hN,hsum _ hu,hsum _ hu,hpower _ hN (d+1) (2*j),hpower _ hu (d+1) (2*j)]
  change 2/(((d+2*j:ℕ):ℝ)/d)*((R^(2*d+1)-a^(2*d+1))/(((2*d+1:ℕ):ℝ)/d)-
    a^(d+2*j)*(R^(d+1)/R^(2*j)-a^(d+1)/a^(2*j))/((((d+1:ℕ):ℝ)-(2*j:ℕ))/d)) =
      R^(2*d+1)*radialWTerm d j (a/R)
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hdj : 0 < (d:ℝ)+2*j := by positivity
  have hd1 : (2*(d:ℝ)+1) ≠ 0 := by positivity
  have hN1 (x : ℝ) : x^(2*d+1) = x^d*x^(d+1) := by
    rw [← pow_add]
    congr 1
    omega
  unfold radialWTerm
  simp_rw [div_pow, hN1]
  rw [pow_add R d (2*j),pow_add a d (2*j)]
  push_cast
  field_simp [hR.ne',ha.ne',hd₀.ne',hdj.ne',hd1,hj]

theorem pairPower_dim_bound {u x y : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d)
    (hx : x ∈ Icc u (u+1)) (hy : y ∈ Icc u (u+1)) (j : ℕ) :
    |pairPower ((1-2*(j:ℝ))/d) (2*(j:ℝ)/d) x y| ≤ (u+1)^((d:ℝ)⁻¹) := by
  have hx₀ := hu.trans_le hx.1
  have hy₀ := hu.trans_le hy.1
  have hm : 0 < max x y := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hn : 0 < min x y := lt_min hx₀ hy₀
  have hq : min x y / max x y ≤ 1 := (div_le_one hm).mpr (min_le_max)
  have hp : 0 ≤ 2*(j:ℝ)/d := by positivity
  have he : pairPower ((1-2*(j:ℝ))/d) (2*(j:ℝ)/d) x y =
      (max x y)^((d:ℝ)⁻¹)*(min x y/max x y)^(2*(j:ℝ)/d) := by
    unfold pairPower
    rw [Real.div_rpow hn.le hm.le]
    have H : (max x y)^((1-2*(j:ℝ))/d)=
        (max x y)^((d:ℝ)⁻¹)*((max x y)^(2*(j:ℝ)/d))⁻¹ := by
      rw [← Real.rpow_neg hm.le,← Real.rpow_add hm]
      congr 1
      ring
    rw [H]
    ring
  rw [he,abs_of_nonneg (by positivity)]
  have hpow := Real.rpow_le_rpow (div_nonneg hn.le hm.le) hq hp
  rw [Real.one_rpow] at hpow
  exact (mul_le_of_le_one_right (Real.rpow_nonneg hm.le _) hpow).trans
    (Real.rpow_le_rpow hm.le (max_le hx.2 hy.2) (by positivity))



open DistanceVariancePolar VarianceCut

theorem shell_mean_series (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {u : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|)
    (hDen : ∀ j, c j ≠ 0 → (d:ℝ)+1-2*j ≠ 0)
    (hKer : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≠ y →
      angularVolumeKernel E x y = ∑' j : ℕ, c j*pairPower ((1-2*(j:ℝ))/d) (2*(j:ℝ)/d) x y) :
    let R := (u+1)^volumeDegreeInverse d
    let a := u^volumeDegreeInverse d
    innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) =
      R^(2*d+1)*(∑' j : ℕ, c j * radialWTerm d j (a/R)) := by
  intro R a
  let f (j : ℕ) (v w : ℝ) :=
    c j*pairPower ((1-2*(j:ℝ))/d) (2*(j:ℝ)/d) v w
  let B (j : ℕ) := |c j| * R
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hB : Summable B := hc.mul_right _
  have hab : u≤u+1 := by linarith
  have hnorm (j : ℕ) (v w : ℝ) (hv : v ∈ Icc u (u+1)) (hw : w ∈ Icc u (u+1)) :
      ‖f j v w‖ ≤ B j := by
    unfold f B
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (pairPower_dim_bound hu hd hv hw j) (abs_nonneg _)
  have hcv (j : ℕ) {v : ℝ} (hv : v ∈ Icc u (u+1)) :
      ContinuousOn (f j v) (Icc u (u+1)) :=
    ((pairPowerTerm_inner_continuousOn _ _ (hu.trans_le hv.1)).mono (fun _ hw =>
      hu.trans_le hw.1)).const_mul _
  have hs (v : ℝ) (hv : v ∈ Icc u (u+1)) :
      (∫ w in u..u+1, angularVolumeKernel E v w) =
        ∫ w in u..u+1, ∑' j : ℕ, f j v w := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ w : ℝ ∂volume, w ≠ v := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with w hw hmem
    rw [uIoc_of_le hab] at hmem
    exact hKer (hu.trans_le hv.1) (hu.trans hmem.1) hw.symm
  have hinner (v : ℝ) (hv : v ∈ Icc u (u+1)) :
      (∫ w in u..u+1, angularVolumeKernel E v w) =
        ∑' j, ∫ w in u..u+1, f j v w := by
    rw [hs v hv,interval_tsum_uniform hab _ B hB (fun j => hcv j hv)
      (fun j w hw => hnorm j v w hv hw)]
  rw [shell_pair_mean_volume_coordinates E hu.le]
  have hOut : (∫ v in u..u+1, ∫ w in u..u+1, angularVolumeKernel E v w) =
    ∫ v in u..u+1, ∑' j, ∫ w in u..u+1, f j v w := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact hinner v (by simpa only [uIcc_of_le hab] using hv)
  rw [hOut]
  rw [interval_tsum_uniform hab _ B hB]
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    simp_rw [show f j = (fun v w => c j*pairPower ((1-2*(j:ℝ))/d) (2*(j:ℝ)/d) v w) from rfl,
      intervalIntegral.integral_const_mul]
    by_cases hj₀ : c j = 0
    · simp [hj₀]
    · rw [pairPower_volume_exact hu hd j (hDen j hj₀)]
      ring
  · intro j
    by_cases hj₀ : c j = 0
    · simpa [f,hj₀] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc u (u+1)))
    have hα : (1-2*(j:ℝ))/d ≠ -1 := by
      intro h
      have hh := (div_eq_iff hd₀.ne').mp h
      exact hDen j hj₀ (by linarith)
    have hβ : -1 < 2*(j:ℝ)/d := by linarith [show 0 ≤ 2*(j:ℝ)/d by positivity]
    let α := (1-2*(j:ℝ))/d
    let β := 2*(j:ℝ)/d
    let g (x : ℝ) := (1/(β+1)-1/(α+1))*x^(α+β+1)-
      (u^(β+1)/(β+1))*x^α+((u+1)^(α+1)/(α+1))*x^β
    have hcont (p : ℝ) : ContinuousOn (fun x : ℝ => x^p) (Icc u (u+1)) :=
      fun x hx => (Real.continuousAt_rpow_const x p (Or.inl (hu.trans_le hx.1).ne')).continuousWithinAt
    have hg : ContinuousOn g (Icc u (u+1)) := (((hcont _).const_mul _).sub
      ((hcont _).const_mul _)).add ((hcont _).const_mul _)
    apply (hg.const_mul (c j)).congr
    intro x hx
    change (∫ w in u..u+1, c j*pairPower α β x w) = (c j)*g x
    rw [intervalIntegral.integral_const_mul,pairPowerTerm_inner_splits hu hx hα hβ]
  · intro j v hv
    rw [intervalIntegral.integral_of_le hab]
    have hN := MeasureTheory.norm_integral_le_integral_norm (μ:=volume.restrict (Ioc u (u+1))) (f j v)
    apply hN.trans
    have hI := ((hcv j hv).intervalIntegrable_of_Icc (μ:=volume) hab).1
    have hh : (∫ w, ‖f j v w‖ ∂(volume.restrict (Ioc u (u+1)))) ≤
        ∫ _ : ℝ, B j ∂(volume.restrict (Ioc u (u+1))) := by
      apply integral_mono_ae hI.norm (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      exact hnorm j v w hv ⟨hw.1.le,hw.2⟩
    rwa [MeasureTheory.integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),add_sub_cancel_left,one_smul] at hh



theorem shell_second_moment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {u : ℝ} (hu : 0 ≤ u) {d : ℕ} (hdE : Module.finrank ℝ E = d) :
    let R := (u+1)^volumeDegreeInverse d
    let a := u^volumeDegreeInverse d
    (∫ x : E, ‖x‖^2 ∂volumeShellMeasure E u (u+1)) =
      (d:ℝ)/(d+2:ℕ)*(R^(d+2)-a^(d+2)) := by
  intro R a
  have hd : 0 < d := hdE ▸ (Module.finrank_pos : 0 < Module.finrank ℝ E)
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [integral_shell_volumeCoordinate_continuous E hu (by linarith : u ≤ u+1)
    _ (by fun_prop),hdE]
  let _ := sphereLaw_probability E
  have he : (∫ s : ℝ in u..u+1, ∫ ω : sphere (0:E) 1,
        ‖s^((d:ℝ)⁻¹) • ω.1‖^2 ∂sphereLaw E) =
      ∫ s : ℝ in u..u+1, s^(2/(d:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : u≤u+1)] at hs
    have hs₀ := hu.trans hs.1
    have he' (ω : sphere (0:E) 1) : ‖s^((d:ℝ)⁻¹) • ω.1‖^2 = s^(2/(d:ℝ)) := by
      rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hs₀ _),← Real.rpow_mul_natCast hs₀]
      congr 1
      push_cast
      ring
    simp only [he',MeasureTheory.integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ s : ℝ in u..u+1, ∫ ω : sphere (0:E) 1,
    ‖s^((d:ℝ)⁻¹) • ω.1‖^2 ∂sphereLaw E) = _
  rw [he,integral_rpow (Or.inl (by linarith [show (0:ℝ) ≤ 2/d by positivity]))]
  have h9 (x : ℝ) (hx : 0 ≤ x) : x^(2/(d:ℝ)+1)=(x^volumeDegreeInverse d)^(d+2) := by
    unfold volumeDegreeInverse
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    push_cast
    field_simp [hd₀.ne']
    ring
  rw [h9 _ (by positivity),h9 _ hu]
  change (R^(d+2)-a^(d+2))/(2/(d:ℝ)+1)=(d:ℝ)/(d+2:ℕ)*(R^(d+2)-a^(d+2))
  push_cast
  have h₂ : 2/(d:ℝ)+1 ≠ 0 := by positivity
  have h₃ : (d:ℝ)+2 ≠ 0 := by positivity
  field_simp [hd₀.ne',h₂,h₃]
  ring

def normalizedRatio (d : ℕ) (u : ℝ) : ℝ :=
  u^volumeDegreeInverse d/(u+1)^volumeDegreeInverse d

theorem normalizedRatio_mem {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 < u) :
    normalizedRatio d u ∈ Ioo (0:ℝ) 1 := by
  unfold normalizedRatio
  have hR : 0 < (u+1)^volumeDegreeInverse d := Real.rpow_pos_of_pos (by positivity) _
  unfold volumeDegreeInverse at *
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  exact ⟨div_pos (Real.rpow_pos_of_pos hu _) hR,
    (div_lt_one hR).mpr (Real.rpow_lt_rpow hu.le (by linarith) (by positivity))⟩

theorem normalizedRatio_pow {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (normalizedRatio d u)^d = u/(u+1) := by
  unfold normalizedRatio volumeDegreeInverse
  rw [div_pow, Real.rpow_inv_natCast_pow hu hd.ne', Real.rpow_inv_natCast_pow (by positivity) hd.ne']

theorem normalizedRatio_surjOn {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ u > 0, normalizedRatio d u=t := by
  have hq : 0 < 1-t^d := by
    have h : t^d < (1:ℝ)^d := pow_lt_pow_left₀ ht.2 ht.1.le hd.ne'
    simpa only [one_pow,sub_pos] using h
  let u := t^d/(1-t^d)
  have hu : 0 < u := div_pos (pow_pos ht.1 _) hq
  refine ⟨u,hu,?_⟩
  apply (pow_left_inj₀ (normalizedRatio_mem hd hu).1.le ht.1.le hd.ne').mp
  rw [normalizedRatio_pow hd hu.le]
  unfold u
  field_simp [hq.ne']
  ring

def seriesW (d : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑' j : ℕ, c j * radialWTerm d j t

def shellVarianceScalar (d : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  let Q := 1-t^d
  (2*(d:ℝ)/(d+2:ℕ)*(1-t^(d+2))*Q^3-(seriesW d c t)^2)*Q^(-4-2/(d:ℝ))

theorem shell_variance_series (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {u : ℝ} (hu : 0 < u) {d : ℕ} (hdE : Module.finrank ℝ E = d) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|)
    (hDen : ∀ j, c j ≠ 0 → (d:ℝ)+1-2*j ≠ 0)
    (hKer : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≠ y →
      angularVolumeKernel E x y = ∑' j : ℕ, c j*pairPower ((1-2*(j:ℝ))/d) (2*(j:ℝ)/d) x y) :
    pairDistanceVariance (volumeShellMeasure E u (u+1)) =
      shellVarianceScalar d c (normalizedRatio d u) := by
  let μ := volumeShellMeasure E u (u+1)
  let R := (u+1)^volumeDegreeInverse d
  let a := u^volumeDegreeInverse d
  let t := normalizedRatio d u
  let Q := 1-t^d
  have hd : 0 < d := hdE ▸ (Module.finrank_pos : 0 < Module.finrank ℝ E)
  change pairDistanceVariance μ = shellVarianceScalar d c t
  have ht := normalizedRatio_mem hd hu
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hQ : 0 < Q := by
    unfold Q
    apply sub_pos.mpr
    simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne'
  have hRpow : R^d=u+1 := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  have hQmul : Q*(u+1)=1 := by
    unfold Q t
    rw [normalizedRatio_pow hd hu.le]
    have hpos : u+1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hQinv : Q⁻¹=u+1 := by
    rw [← one_div]
    apply (div_eq_iff hQ.ne').2
    rw [mul_comm, hQmul]
  have hRQ : R^d=Q⁻¹ := hRpow.trans hQinv.symm
  have hta : t*R=a := by
    change (a/R)*R=a
    field_simp [hR.ne']
  have hMean := shell_mean_series E hu hd c hc hDen hKer
  change innerSpaceMean μ μ = R^(2*d+1)*seriesW d c t at hMean
  have hMean' : innerSpaceMean μ μ = R*seriesW d c t/Q^2 := by
    rw [hMean,show 2*d+1=d*2+1 by omega, pow_succ, pow_mul, hRQ, inv_pow]
    ring
  have hSecond := shell_second_moment E hu.le hdE
  change (∫ x : E, ‖x‖^2 ∂μ) = (d:ℝ)/(d+2:ℕ)*(R^(d+2)-a^(d+2)) at hSecond
  have hSecond' : R^(d+2)-a^(d+2)=R^2*(1-t^(d+2))/Q := by
    rw [← hta,mul_pow,pow_add R d 2,hRQ]
    ring
  have hR₂ : R^2=Q^(-2/(d:ℝ)) := by
    unfold R volumeDegreeInverse
    rw [← hQinv,← Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le),
      Real.inv_rpow hQ.le,← Real.rpow_neg hQ.le]
    congr 1
    push_cast
    ring
  have hf : Q^(-4-2/(d:ℝ)) = R^2/(Q^4) := by
    rw [show (-4-2/(d:ℝ))=(-2/(d:ℝ))+(-4) by ring,Real.rpow_add hQ,
      ← hR₂, Real.rpow_neg hQ.le]
    rw [show Q^(4:ℝ)=Q^(4:ℕ) from Real.rpow_natCast Q 4]
    exact (div_eq_mul_inv (R^2) (Q^4)).symm
  have hLaw := volumeShellMeasure_one_centered E hu.le
  rw [← hLaw.objective_eq]
  change 2*(∫ x : E, ‖x‖^2 ∂μ)-(innerSpaceMean μ μ)^2 = shellVarianceScalar d c t
  rw [hMean',hSecond,hSecond']
  unfold shellVarianceScalar
  change 2*((d:ℝ)/(d+2:ℕ)*(R^2*(1-t^(d+2))/Q))-(R*seriesW d c t/Q^2)^2 =
    (2*(d:ℝ)/(d+2:ℕ)*(1-t^(d+2))*Q^3-(seriesW d c t)^2)*Q^(-4-2/(d:ℝ))
  rw [hf,div_pow,mul_pow]
  push_cast
  field_simp [hQ.ne']


theorem nonresonance_of_even {d : ℕ} (hd : Even d) (j : ℕ) :
    (d:ℝ)+1-2*j ≠ 0 := by
  intro he
  have hw : (d:ℝ)+1=2*j := by linarith
  have hn : d+1=2*j := by exact_mod_cast hw
  obtain ⟨k,hk⟩ := hd
  omega

theorem nonresonance_of_cutoff {d : ℕ} {c : ℕ → ℝ}
    (hCut : ∀ j, d ≤ 2*j → c j=0) (j : ℕ) (hj : c j ≠ 0) :
    (d:ℝ)+1-2*j ≠ 0 := by
  intro he
  have hw : (d:ℝ)+1=2*j := by linarith
  have hn : d+1=2*j := by exact_mod_cast hw
  exact hj (hCut j (by omega))

end VarianceRadialSeries
#print axioms VarianceRadialSeries.pairPower_volume_exact
#print axioms VarianceRadialSeries.pairPower_dim_bound
#print axioms VarianceRadialSeries.shell_mean_series
#print axioms VarianceRadialSeries.shell_second_moment
#print axioms VarianceRadialSeries.normalizedRatio_surjOn
#print axioms VarianceRadialSeries.shell_variance_series
#print axioms VarianceRadialSeries.nonresonance_of_even
#print axioms VarianceRadialSeries.nonresonance_of_cutoff


noncomputable section

namespace VarianceShellReduction
open MeasureTheory Metric
open VarianceRadialSeries

open VarianceCut VarianceDGeFive DistanceVariancePolar Filter Set
open scoped Topology ENNReal

section Generic
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
omit [MeasurableSpace E] [BorelSpace E] in
theorem volumeShell_eq_squaredShell {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volumeShell E ((Real.sqrt a)^(Module.finrank ℝ E)) ((Real.sqrt b)^(Module.finrank ℝ E)) =
      {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  ext x
  change ((Real.sqrt a)^Module.finrank ℝ E≤‖x‖^Module.finrank ℝ E ∧
      ‖x‖^Module.finrank ℝ E≤(Real.sqrt b)^Module.finrank ℝ E) ↔ _
  rw [pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (norm_nonneg _) hd,
    pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) hd,
    ← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt ha,Real.sq_sqrt hb]
  rfl

theorem centered_normalized_shell_exists {μ : Measure E}
    (hμ : CenteredCappedLaw (unitCap E) μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 5 ≤ Module.finrank ℝ E) :
    ∃ u > 0, μ=volumeShellMeasure E u (u+1) := by
  obtain ⟨a,b,ha,hab,hm⟩ := centered_minimizer_shell_positive_hole_dim_ge_five
    (unitCap_lt_top (Space:=E)) (unitCap_ne_zero (Space:=E)) hμ hmin hd
  let u := (Real.sqrt a)^(Module.finrank ℝ E)
  let v := (Real.sqrt b)^(Module.finrank ℝ E)
  have hu : 0 < u := by unfold u; positivity
  have hv : u < v := pow_lt_pow_left₀ (Real.sqrt_lt_sqrt ha.le hab) (Real.sqrt_nonneg _) Module.finrank_pos.ne'
  have he : μ=volumeShellMeasure E u v := by
    unfold volumeShellMeasure u v
    rw [volumeShell_eq_squaredShell E ha.le (ha.trans hab).le]
    exact hm
  have hM := volumeShellMeasure_mass E (u:=u) (v:=v) hu.le
  have hMass : μ univ = 1 := hμ.probability.measure_univ
  rw [← he,hMass] at hM
  have hU := congrArg ENNReal.toReal hM
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (sub_nonneg.mpr hv.le)] at hU
  have hV : v=u+1 := by linarith
  rw [hV] at he
  exact ⟨u,hu,he⟩


end Generic

theorem normalizedRatio_injOn {d : ℕ} (hd : 0 < d) :
    Set.InjOn (normalizedRatio d) (Ioi (0:ℝ)) := by
  intro u hu v hv he
  have h := congrArg (fun x : ℝ => x^d) he
  rw [normalizedRatio_pow hd (show 0 ≤ u from hu.le),
    normalizedRatio_pow hd (show 0 ≤ v from hv.le)] at h
  have hu1 : 0 < u+1 := by change 0<u at hu; positivity
  have hv1 : 0 < v+1 := by change 0<v at hv; positivity
  have h' := (div_eq_div_iff hu1.ne' hv1.ne').mp h
  linarith only [h']

section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {d : ℕ} (hdE : Module.finrank ℝ E=d)
variable (F : ℝ → ℝ)
variable (hF : ∀ {u : ℝ}, 0 < u →
  pairDistanceVariance (volumeShellMeasure E u (u+1)) = F (normalizedRatio d u))
include hdE hF

theorem centered_minimizer_ratio_min {μ : Measure E}
    (hμ : CenteredCappedLaw (unitCap E) μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 5 ≤ d) :
    ∃ u > 0, μ=volumeShellMeasure E u (u+1) ∧
      normalizedRatio d u ∈ Ioo (0:ℝ) 1 ∧
      IsMinOn F (Ioo (0:ℝ) 1) (normalizedRatio d u) ∧
      pairDistanceVariance μ = F (normalizedRatio d u) := by
  obtain ⟨u,hu,he⟩ := centered_normalized_shell_exists E hμ hmin (hdE.symm ▸ hd)
  have hd₀ : 0 < d := by omega
  refine ⟨u,hu,he,normalizedRatio_mem hd₀ hu,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,hvt⟩ := normalizedRatio_surjOn hd₀ ht
    change F (normalizedRatio d u) ≤ F t
    rw [← hvt,← hF hu,← hF hv,← he]
    exact hmin _ (volumeShellMeasure_one_centered E hv.le)
  · rw [he, hF hu]

theorem centered_minimizer_ratio_stationary {μ : Measure E}
    (hμ : CenteredCappedLaw (unitCap E) μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 5 ≤ d) :
    ∃ u > 0, μ=volumeShellMeasure E u (u+1) ∧
      normalizedRatio d u ∈ Ioo (0:ℝ) 1 ∧
      deriv F (normalizedRatio d u)=0 ∧
      pairDistanceVariance μ = F (normalizedRatio d u) := by
  obtain ⟨u,hu,he,ht,hS,hV⟩ := centered_minimizer_ratio_min E hdE F hF hμ hmin hd
  exact ⟨u,hu,he,ht,(hS.isLocalMin (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero,hV⟩

theorem unique_centered_minimizer_of_unique_stationary (hd : 5 ≤ d)
    (hU : ∀ ⦃s t : ℝ⦄, s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 →
      deriv F s=0 → deriv F t=0 → s=t) :
    ∃! μ : Measure E, CenteredCappedLaw (unitCap E) μ ∧
      ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  have hd₀ : 0 < d := by omega
  obtain ⟨μ,hμ,hmin⟩ := exists_centered_capped_minimizer (hdE.symm ▸ hd₀)
    (unitCap_lt_top (Space:=E)) (unitCap_ne_zero (Space:=E))
  refine ⟨μ,⟨hμ,hmin⟩,?_⟩
  intro ν hν
  obtain ⟨u,hu,he,htu,hsu,_⟩ := centered_minimizer_ratio_stationary E hdE F hF hμ hmin hd
  obtain ⟨v,hv,hf,htv,hsv,_⟩ := centered_minimizer_ratio_stationary E hdE F hF hν.1 hν.2 hd
  have huv : v=u := normalizedRatio_injOn hd₀ hv hu (hU htv htu hsv hsu)
  rw [hf,he,huv]

end
end VarianceShellReduction

#print axioms VarianceShellReduction.normalizedRatio_injOn
#print axioms VarianceShellReduction.centered_normalized_shell_exists
#print axioms VarianceShellReduction.centered_minimizer_ratio_min
#print axioms VarianceShellReduction.centered_minimizer_ratio_stationary
#print axioms VarianceShellReduction.unique_centered_minimizer_of_unique_stationary

open MeasureTheory VarianceSphereHeight VarianceAngularSeries GenericAngularODE
open DistanceVariancePolar VarianceCut VarianceRadialSeries
namespace VarianceShellSeries
noncomputable section

theorem actual_shell_variance_explicit {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure (Space n) u (u+1)) =
      shellVarianceScalar (n+1) (angularCoeff (sphereExponent n)) (normalizedRatio (n+1) u) := by
  refine shell_variance_series (Space n) hu (finrank_space n)
    (angularCoeff (sphereExponent n)) (angular_volume_coeff_summable hn) ?_ ?_
  · intro j hj
    exact angular_volume_coeff_nonresonance hj
  · intro x y hx hy hne
    exact angular_volume_kernel_power_series hn hx hy hne

#print axioms actual_shell_variance_explicit
end
end VarianceShellSeries

open Set Metric MeasureTheory DistanceVariancePolar VarianceSphereHeight VarianceCut
open scoped ENNReal
namespace VarianceShellSeries
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [MeasurableSpace F]
  [BorelSpace E] [BorelSpace F]

theorem volumeShellMeasure_map_isometry (L : E ≃ₗᵢ[ℝ] F) (u v : ℝ) :
    (volumeShellMeasure E u v).map L = volumeShellMeasure F u v := by
  have hL : Measurable L := L.continuous.measurable
  have hvol : (volume : Measure E).map L = (volume : Measure F) := L.measurePreserving.map_eq
  have hb : L ⁻¹' (ball (0:F) 1) = ball (0:E) 1 := by
    ext x
    simp
  have hB : (volume : Measure E) (ball 0 1) = (volume : Measure F) (ball 0 1) := by
    calc
      _ = (volume : Measure E) (L ⁻¹' ball (0:F) 1) := by rw [hb]
      _ = ((volume : Measure E).map L) (ball (0:F) 1) :=
        (Measure.map_apply hL isOpen_ball.measurableSet).symm
      _ = _ := by rw [hvol]
  have hS : L ⁻¹' volumeShell F u v = volumeShell E u v := by
    ext x
    simp [volumeShell, ← L.toLinearEquiv.finrank_eq]
  unfold volumeShellMeasure
  rw [hB, ← hS, ← Measure.restrict_map hL (volumeShell_measurable F u v),
    Measure.map_smul, hvol]

theorem pairDistanceVariance_map_isometry (L : E ≃ₗᵢ[ℝ] F)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    pairDistanceVariance (μ.map L) = pairDistanceVariance μ := by
  have hL : Measurable L := L.continuous.measurable
  let _ : IsProbabilityMeasure (μ.map L) := μ.isProbabilityMeasure_map hL.aemeasurable
  let g : E × E → F × F := Prod.map L L
  have hg : Measurable g := hL.prodMap hL
  have map_prod : (μ.map L).prod (μ.map L) = (μ.prod μ).map g :=
    Measure.map_prod_map _ _ hL hL
  have hnorm (p : E × E) : ‖(g p).1 - (g p).2‖ = ‖p.1 - p.2‖ := by
    change ‖L p.1 - L p.2‖ = _
    rw [← L.map_sub, L.norm_map]
  unfold pairDistanceVariance innerSpaceMean
  rw [map_prod]
  have hg1 : AEStronglyMeasurable (fun p : F × F => ‖p.1-p.2‖) ((μ.prod μ).map g) :=
    (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
  have hg2 : AEStronglyMeasurable (fun p : F × F => ‖p.1-p.2‖^2) ((μ.prod μ).map g) :=
    ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
  rw [integral_map hg.aemeasurable hg2, integral_map hg.aemeasurable hg1]
  simp only [hnorm]

def ambientShapeEquiv (n : ℕ) (hd : Module.finrank ℝ E = n+1) : E ≃ₗᵢ[ℝ] Space n :=
  (((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr).trans
    (((stdOrthonormalBasis ℝ (Space n)).reindex (finCongr (finrank_space n))).repr.symm)

#print axioms volumeShellMeasure_map_isometry
#print axioms pairDistanceVariance_map_isometry
end
end VarianceShellSeries

open MeasureTheory VarianceSphereHeight VarianceAngularSeries GenericAngularODE
open DistanceVariancePolar VarianceCut VarianceRadialSeries
namespace VarianceShellSeries
noncomputable section

theorem actual_shell_variance_explicit_ambient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℝ E = n+1) {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure E u (u+1)) =
      shellVarianceScalar (n+1) (angularCoeff (sphereExponent n)) (normalizedRatio (n+1) u) := by
  let L := ambientShapeEquiv n hd
  let _ : IsProbabilityMeasure (volumeShellMeasure E u (u+1)) :=
    ⟨by rw [volumeShellMeasure_mass E hu.le]; simp⟩
  rw [← pairDistanceVariance_map_isometry L (volumeShellMeasure E u (u+1)),
    volumeShellMeasure_map_isometry]
  exact actual_shell_variance_explicit hn hu

#print axioms actual_shell_variance_explicit_ambient
end
end VarianceShellSeries
