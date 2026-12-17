import Dim6AngleGeometry
import Dim6Diagonal
import Dim6PairTerm
import Dim6Uniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Metric MeasureTheory intervalIntegral
open scoped ENNReal Interval
noncomputable section
namespace VarianceDSix
open DistanceVariancePolar VarianceDGeFive VarianceCut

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

theorem angular_scalar_series_series {q : ℝ} (hq : |q|<1) :
    (8/(3*Real.pi)) * (∫ t in (-1:ℝ)..1, (1-t^2)^(3/2:ℝ)*Real.sqrt (1+q^2-2*q*t)) =
      ∑' j : ℕ, sixC j*q^(2*j) := by
  have hc := (angular_series_double hq).trans (angular_double_coeff_eq hq)
  have hqa : |q|≤1 := hq.le
  have hS : Summable (fun j : ℕ => sixC j*q^(2*j)) := by
    apply (sixC_summable_mul (fun j => q^(2*j)) (M:=1) (fun j => ?_)).of_abs
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg q) hqa (2*j)
  apply Complex.ofReal_injective
  have he : (∑' j : ℕ, ((sixC j*q^(2*j):ℝ):ℂ)) =
      ((∑' j : ℕ, sixC j*q^(2*j):ℝ):ℂ) :=
    ((Complex.ofRealCLM.hasSum hS.hasSum).tsum_eq)
  rw [← he,hc]
  simp only [sixC,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ratCast]

theorem angularVolumeKernel_six_series {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    angularVolumeKernel Space x y =
      ∑' j : ℕ, sixC j*pairPower ((1-2*(j:ℝ))/6) (2*(j:ℝ)/6) x y := by
  let M := max x y
  let m := min x y
  let R := M^((6:ℝ)⁻¹)
  let a := m^((6:ℝ)⁻¹)
  let q := a/R
  have hm : 0 < m := lt_min hx hy
  have hM : m < M := min_lt_max.mpr hxy
  have hM₀ : 0 < M := hm.trans hM
  have ha : 0 < a := Real.rpow_pos_of_pos hm _
  have hR : 0 < R := Real.rpow_pos_of_pos hM₀ _
  have hlt : a < R := Real.rpow_lt_rpow hm.le hM (by norm_num)
  have hq : |q| < 1 := by rw [abs_of_pos (div_pos ha hR)]; exact (div_lt_one hR).mpr hlt
  have hMax : max (x^((6:ℝ)⁻¹)) (y^((6:ℝ)⁻¹))=R := by
    unfold R M
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (Real.rpow_le_rpow hx.le h (by norm_num))]
    · rw [max_eq_left h,max_eq_left (Real.rpow_le_rpow hy.le h (by norm_num))]
  have hMin : min (x^((6:ℝ)⁻¹)) (y^((6:ℝ)⁻¹))=a := by
    unfold a m
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left (Real.rpow_le_rpow hx.le h (by norm_num))]
    · rw [min_eq_right h,min_eq_right (Real.rpow_le_rpow hy.le h (by norm_num))]
  have hs (z : ℝ) :
      chordSq (x^((6:ℝ)⁻¹)) (y^((6:ℝ)⁻¹)) z = chordSq R a z := by
    rw [← hMax,← hMin]
    rcases le_total (x^((6:ℝ)⁻¹)) (y^((6:ℝ)⁻¹)) with h|h
    · rw [max_eq_right h,min_eq_left h]; unfold chordSq; ring
    · rw [max_eq_left h,min_eq_right h]
  have he (z : ℝ) :
      Real.sqrt (chordSq R a z) = R*Real.sqrt (1+q^2-2*q*z) := by
    rw [show chordSq R a z=R^2*(1+q^2-2*q*z) by
      unfold chordSq q; field_simp [hR.ne'],Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR.le]
  rw [angular_volume_kernel_eq hx hy]
  unfold symmetricAngularKernel
  simp_rw [hs,he,mul_left_comm _ R,intervalIntegral.integral_const_mul]
  rw [mul_left_comm _ R,angular_scalar_series_series hq,← tsum_mul_left]
  apply tsum_congr
  intro j
  have hp : q^(2*j) = (m/M)^(2*(j:ℝ)/6) := by
    unfold q a R
    rw [div_pow,← Real.rpow_mul_natCast hm.le,← Real.rpow_mul_natCast hM₀.le,
      Real.div_rpow hm.le hM₀.le]
    push_cast
    congr 2 <;> ring
  rw [hp]
  unfold pairPower R
  change _ = sixC j*(M^((1-2*(j:ℝ))/6)*m^(2*(j:ℝ)/6))
  rw [Real.div_rpow hm.le hM₀.le,div_eq_mul_inv]
  have Eg : M^((6:ℝ)⁻¹)*(M^(2*(j:ℝ)/6))⁻¹=M^((1-2*(j:ℝ))/6) := by
    rw [← Real.rpow_neg hM₀.le,← Real.rpow_add hM₀]
    congr 1
    ring
  rw [← Eg]
  ring

theorem shell_mean_six_series {u : ℝ} (hu : 0 < u) :
    let R := (u+1)^((6:ℝ)⁻¹)
    let a := u^((6:ℝ)⁻¹)
    innerSpaceMean (volumeShellMeasure Space u (u+1)) (volumeShellMeasure Space u (u+1)) =
      R^13*seriesW (a/R) := by
  intro R a
  let f (j : ℕ) (v w : ℝ) :=
    sixC j*pairPower ((1-2*(j:ℝ))/6) (2*(j:ℝ)/6) v w
  let B (j : ℕ) := |sixC j| * R
  have hB : Summable B := sixC_abs_summable.mul_right _
  have hab : u≤u+1 := by linarith
  have hnorm (j : ℕ) (v w : ℝ) (hv : v ∈ Icc u (u+1)) (hw : w ∈ Icc u (u+1)) :
      ‖f j v w‖ ≤ B j := by
    unfold f B
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (pairPower_six_bound hu hv hw j) (abs_nonneg _)
  have hcv (j : ℕ) {v : ℝ} (hv : v ∈ Icc u (u+1)) :
      ContinuousOn (f j v) (Icc u (u+1)) :=
    ((pairPowerTerm_inner_continuousOn _ _ (hu.trans_le hv.1)).mono (fun _ hw =>
      hu.trans_le hw.1)).const_mul _
  have hs (v : ℝ) (hv : v ∈ Icc u (u+1)) :
      (∫ w in u..u+1, angularVolumeKernel Space v w) =
        ∫ w in u..u+1, ∑' j : ℕ, f j v w := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ w : ℝ ∂volume, w ≠ v := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with w hw hmem
    rw [uIoc_of_le hab] at hmem
    exact angularVolumeKernel_six_series (hu.trans_le hv.1) (hu.trans hmem.1) hw.symm
  have hinner (v : ℝ) (hv : v ∈ Icc u (u+1)) :
      (∫ w in u..u+1, angularVolumeKernel Space v w) =
        ∑' j, ∫ w in u..u+1, f j v w := by
    rw [hs v hv,interval_tsum_uniform hab _ B hB (fun j => hcv j hv)
      (fun j w hw => hnorm j v w hv hw)]
  rw [shell_pair_mean_volume_coordinates Space hu.le]
  have hOut : (∫ v in u..u+1, ∫ w in u..u+1, angularVolumeKernel Space v w) =
    ∫ v in u..u+1, ∑' j, ∫ w in u..u+1, f j v w := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact hinner v (by simpa only [uIcc_of_le hab] using hv)
  rw [hOut]
  rw [interval_tsum_uniform hab _ B hB]
  · rw [seriesW,← tsum_mul_left]
    apply tsum_congr
    intro j
    simp_rw [show f j = (fun v w => sixC j*pairPower ((1-2*(j:ℝ))/6) (2*(j:ℝ)/6) v w) from rfl,
      intervalIntegral.integral_const_mul]
    rw [pairPower_volume_exact hu]
    ring
  · intro j
    -- Use the explicit positive-radius inner antiderivative, a continuous function of the first coordinate.
    have hα : (1-2*(j:ℝ))/6 ≠ -1 := by intro h; apply odd_denom_ne j; linarith
    have hβ : -1 < 2*(j:ℝ)/6 := by linarith [show 0 ≤ 2*(j:ℝ)/6 by positivity]
    let α := (1-2*(j:ℝ))/6
    let β := 2*(j:ℝ)/6
    let g (x : ℝ) := (1/(β+1)-1/(α+1))*x^(α+β+1)-
      (u^(β+1)/(β+1))*x^α+((u+1)^(α+1)/(α+1))*x^β
    have hcont (p : ℝ) : ContinuousOn (fun x : ℝ => x^p) (Icc u (u+1)) :=
      fun x hx => (Real.continuousAt_rpow_const x p (Or.inl (hu.trans_le hx.1).ne')).continuousWithinAt
    have hg : ContinuousOn g (Icc u (u+1)) := (((hcont _).const_mul _).sub
      ((hcont _).const_mul _)).add ((hcont _).const_mul _)
    apply (hg.const_mul (sixC j)).congr
    intro x hx
    change (∫ w in u..u+1, sixC j*pairPower α β x w) = (sixC j)*g x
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

#print axioms angular_scalar_series_series
#print axioms angularVolumeKernel_six_series
#print axioms shell_mean_six_series
end VarianceDSix

