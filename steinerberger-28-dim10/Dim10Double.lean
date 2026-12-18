import Dim10Fourier
import Dim6Double
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDTen
open VarianceDSix (phase baseTerm trigTerm norm_trigTerm norm_phase_sub norm_phase_chord baseTerm_abs_summable)

theorem angular_series_double {q : ℝ} (hq : |q| < 1) :
    ((128/(35*Real.pi) * (∫ t in (-1:ℝ)..1,
      (1-t^2)^(7/2:ℝ)*Real.sqrt (1+q^2-2*q*t)) : ℝ):ℂ) =
        ∑' p : ℕ×ℕ, baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ) := by
  let f (θ : ℝ) := (Real.sin θ:ℂ)^8
  let Φ (p : ℕ×ℕ) (θ : ℝ) := f θ*trigTerm q θ p
  have hI (p : ℕ×ℕ) : Integrable (Φ p) (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    apply (Continuous.intervalIntegrable _ _ _).1
    unfold Φ f trigTerm
    exact ((Complex.continuous_ofReal.comp Real.continuous_sin).pow 8).mul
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
          have H : |Real.sin θ|^8 ≤ (1:ℝ)^8 :=
            pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one θ) 8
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
      (64/(35*(Real.pi:ℂ)))*(∫ θ in -Real.pi..Real.pi, Φ p θ) =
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


#print axioms angular_series_double
end VarianceDTen
