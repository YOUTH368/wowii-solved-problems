import Dim6Fourier
import Dim6Coeffs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDSix

def baseTerm (q : ℝ) (n : ℕ) : ℂ := (binCoeff n:ℂ)*(q:ℂ)^n

theorem baseTerm_abs_summable {q : ℝ} (hq : |q| < 1) :
    Summable (fun n => ‖baseTerm q n‖) := by
  let p := binomialSeries ℂ (1/2:ℂ)
  have hp : 1 ≤ p.radius := binomialSeries_radius_ge_one
  have hm : -(q:ℂ) ∈ Metric.eball (0:ℂ) p.radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg,Complex.norm_real]
    exact (ENNReal.ofReal_lt_one.mpr hq).trans_le hp
  have h := p.summable_norm_apply hm
  have he (n : ℕ) : p n (fun _ => -(q:ℂ)) = baseTerm q n := by
    unfold p baseTerm
    rw [binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul,
      binCoeff_closed,show -(q:ℂ)=(-1:ℂ)*q by simp,mul_pow]
    ring
  simpa only [he] using h

def trigTerm (q θ : ℝ) (p : ℕ × ℕ) : ℂ :=
  baseTerm q p.1 * baseTerm q p.2 * phase ((p.1:ℤ)-p.2) θ

theorem norm_trigTerm (q θ : ℝ) (p : ℕ × ℕ) :
    ‖trigTerm q θ p‖=‖baseTerm q p.1‖*‖baseTerm q p.2‖ := by
  simp only [trigTerm, norm_mul,phase_abs,mul_one]

theorem norm_phase_sub (q θ : ℝ) (hq : |q| < 1) :
    HasSum (trigTerm q θ) (‖1-(q:ℂ)*phase 1 θ‖:ℂ) := by
  have h₁ : ‖(q:ℂ)*phase 1 θ‖ < 1 := by simpa [norm_mul,phase_abs,Complex.norm_real] using hq
  have h₂ : ‖(q:ℂ)*phase (-1) θ‖ < 1 := by simpa [norm_mul,phase_abs,Complex.norm_real] using hq
  have hs₁ := binomial_sqrt_hasSum h₁
  have hs₂ := binomial_sqrt_hasSum h₂
  have hnorm : Summable fun p : ℕ×ℕ => ‖trigTerm q θ p‖ := by
    simp only [norm_trigTerm]
    exact (baseTerm_abs_summable hq).mul_of_nonneg (baseTerm_abs_summable hq)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hF (p : ℕ×ℕ) :
      (binCoeff p.1:ℂ)*((q:ℂ)*phase 1 θ)^p.1 *
        ((binCoeff p.2:ℂ)*((q:ℂ)*phase (-1) θ)^p.2)=trigTerm q θ p := by
    unfold trigTerm baseTerm
    rw [mul_pow,mul_pow,phase_natpow,phase_natpow]
    have ee : (p.1:ℤ)*1+(p.2:ℤ)*(-1)=(p.1:ℤ)-p.2 := by ring
    rw [← ee,phase_add]
    ring
  have hsum := hs₁.mul hs₂ (by simpa only [hF] using hnorm.of_norm)
  have hconj : star ((q:ℂ)*phase 1 θ)=(q:ℂ)*phase (-1) θ := by
    change (starRingEnd ℂ) ((q:ℂ)*phase 1 θ)=_
    rw [map_mul,Complex.conj_ofReal,phase_conj]
  have ht := chord_sqrt_factor h₁
  rw [hconj] at ht
  rw [ht] at hsum
  simpa only [hF] using hsum

theorem norm_phase_chord (q θ : ℝ) :
    ‖1-(q:ℂ)*phase 1 θ‖ = Real.sqrt (1+q^2-2*q*Real.cos θ) := by
  unfold phase
  rw [Int.cast_one,one_mul,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos,
    Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [Real.sin_sq_add_cos_sq θ,
    congrArg (fun x : ℝ => q^2*x) (Real.sin_sq_add_cos_sq θ)]

theorem angular_series_double {q : ℝ} (hq : |q| < 1) :
    ((8/(3*Real.pi) * (∫ t in (-1:ℝ)..1,
      (1-t^2)^(3/2:ℝ)*Real.sqrt (1+q^2-2*q*t)) : ℝ):ℂ) =
        ∑' p : ℕ×ℕ, baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ) := by
  let f (θ : ℝ) := (Real.sin θ:ℂ)^4
  let Φ (p : ℕ×ℕ) (θ : ℝ) := f θ*trigTerm q θ p
  have hI (p : ℕ×ℕ) : Integrable (Φ p) (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    apply (Continuous.intervalIntegrable _ _ _).1
    unfold Φ f trigTerm
    exact ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 4).mul
      ((phase_continuous _).const_mul _)
  have hnorm (p : ℕ×ℕ) : (∫ θ, ‖Φ p θ‖ ∂(volume.restrict (Ioc (-Real.pi) Real.pi))) ≤
      (2*Real.pi)*(‖baseTerm q p.1‖*‖baseTerm q p.2‖) := by
    calc
      _ ≤ ∫ θ, (‖baseTerm q p.1‖*‖baseTerm q p.2‖) ∂(volume.restrict (Ioc (-Real.pi) Real.pi)) := by
        apply MeasureTheory.integral_mono (hI p).norm (integrable_const _)
        intro θ
        have hf : ‖f θ‖≤1 := by
          unfold f
          rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
          have H : |Real.sin θ|^4 ≤ (1:ℝ)^4 :=
            pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one θ) 4
          simpa only [one_pow] using H
        change ‖Φ p θ‖ ≤ _
        rw [show Φ p θ=f θ*trigTerm q θ p from rfl,norm_mul,norm_trigTerm]
        exact mul_le_of_le_one_left (by positivity) hf
      _ = _ := by
        rw [MeasureTheory.integral_const,Measure.real,Measure.restrict_apply_univ,
          Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),smul_eq_mul]
        ring
  have hAbs := (baseTerm_abs_summable hq).mul_of_nonneg (baseTerm_abs_summable hq)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hB : Summable (fun p : ℕ×ℕ => ∫ θ, ‖Φ p θ‖ ∂(volume.restrict (Ioc (-Real.pi) Real.pi))) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hnorm (hAbs.mul_left (2*Real.pi))
  have hSumIntegral := MeasureTheory.integral_tsum_of_summable_integral_norm hI hB
  have hE (θ : ℝ) : (∑' p : ℕ×ℕ, Φ p θ) = f θ*(‖1-(q:ℂ)*phase 1 θ‖:ℂ) :=
    ((norm_phase_sub q θ hq).mul_left (f θ)).tsum_eq
  have hW (p : ℕ×ℕ) :
      (4/(3*(Real.pi:ℂ)))*(∫ θ in -Real.pi..Real.pi, Φ p θ) =
        baseTerm q p.1*baseTerm q p.2*(phaseWeight ((p.1:ℤ)-p.2):ℂ) := by
    have he (θ : ℝ) : Φ p θ = (baseTerm q p.1*baseTerm q p.2)*(f θ*phase ((p.1:ℤ)-p.2) θ) := by
      unfold Φ trigTerm
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,mul_left_comm]
    unfold f
    rw [phase_weight_integral]
  have hi : (-Real.pi:ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  simp_rw [← hW,intervalIntegral.integral_of_le hi,tsum_mul_left,hSumIntegral,hE]
  have hf : Continuous (fun t : ℝ => Real.sqrt (1+q^2-2*q*t)) := by fun_prop
  rw [symmetric_height_density_cos _ hf,Complex.ofReal_mul,Complex.ofReal_mul]
  simp_rw [← norm_phase_chord]
  -- migrate the real interval integral to a complex interval integral.
  rw [intervalIntegral.integral_of_le hi, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul,Complex.ofReal_pow]
  unfold f
  push_cast
  ring

#print axioms baseTerm_abs_summable
#print axioms norm_phase_sub
#print axioms norm_phase_chord
#print axioms angular_series_double
end VarianceDSix

