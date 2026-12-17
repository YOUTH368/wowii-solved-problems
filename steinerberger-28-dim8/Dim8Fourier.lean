import Dim6Fourier
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDEight

theorem height_density_cos_substitution (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(5/2:ℝ)*f t) =
      ∫ θ in (0:ℝ)..Real.pi, Real.sin θ^6*f (Real.cos θ) := by
  let g (t : ℝ) := (1-t^2)^(5/2:ℝ)*f t
  have hg : Continuous g := (by fun_prop (disch := positivity) :
      Continuous (fun t : ℝ => (1-t^2)^(5/2:ℝ))).mul hf
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi)
    (f:=Real.cos) (f':=fun x => -Real.sin x) (g:=g)
    (fun x _ => Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn hg
  rw [Real.cos_zero,Real.cos_pi] at h
  have hrev : (∫ t in (1:ℝ)..(-1), g t) = -(∫ t in (-1:ℝ)..1, g t) := by rw [intervalIntegral.integral_symm]
  rw [hrev] at h
  have he : (∫ θ in (0:ℝ)..Real.pi, (g ∘ Real.cos) θ * -Real.sin θ) =
      -(∫ θ in (0:ℝ)..Real.pi, Real.sin θ^6*f (Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsq : 1-(Real.cos θ)^2=(Real.sin θ)^2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    change ((1-(Real.cos θ)^2)^(5/2:ℝ)*f (Real.cos θ))* -Real.sin θ = _
    rw [hsq, show ((Real.sin θ)^2)^(5/2:ℝ)=(Real.sin θ)^5 by
      rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs,
        show ((2:ℕ):ℝ)*(5/2)=(5:ℕ) by norm_num,Real.rpow_natCast] ]
    ring
  rw [he] at h
  exact (neg_inj.mp h).symm

theorem symmetric_height_density_cos (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(5/2:ℝ)*f t) =
      (1/2:ℝ)*(∫ θ in -Real.pi..Real.pi, Real.sin θ^6*f (Real.cos θ)) := by
  let g (θ : ℝ) := Real.sin θ^6*f (Real.cos θ)
  have hg : Continuous g := (Real.continuous_sin.pow 6).mul (hf.comp Real.continuous_cos)
  have he : Function.Even g := by intro x; dsimp only [g]; rw [Real.sin_neg,Real.cos_neg]; ring
  rw [height_density_cos_substitution f hf]
  have hneg : (∫ θ in -Real.pi..0, g θ) = (∫ θ in (0:ℝ)..Real.pi, g θ) := by
    have h := intervalIntegral.integral_comp_neg (f:=g) (a:=0) (b:=Real.pi)
    have h' : ∀ x, g (-x)=g x := he
    simpa only [h',neg_zero] using h.symm
  change (∫ θ in (0:ℝ)..Real.pi, g θ) = (1/2:ℝ)*(∫ θ in -Real.pi..Real.pi, g θ)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hg.intervalIntegrable (-Real.pi) (0:ℝ)) (hg.intervalIntegrable (0:ℝ) Real.pi)
  rw [← hsplit,hneg]
  ring


abbrev phase_add := VarianceDSix.phase_add
abbrev phase_abs := VarianceDSix.phase_abs
abbrev phase_natpow := VarianceDSix.phase_natpow
abbrev phase_conj := VarianceDSix.phase_conj

theorem phase_sin_six (θ : ℝ) :
    ((Real.sin θ:ℂ)^6) =
      ((-VarianceDSix.phase 6 θ + 6*VarianceDSix.phase 4 θ - 15*VarianceDSix.phase 2 θ + 20*VarianceDSix.phase 0 θ -
        15*VarianceDSix.phase (-2) θ + 6*VarianceDSix.phase (-4) θ - VarianceDSix.phase (-6) θ)/64) := by
  have h (m n : ℤ) : VarianceDSix.phase m θ * VarianceDSix.phase n θ = VarianceDSix.phase (m+n) θ := (phase_add m n θ).symm
  have H := congrArg (fun z : ℂ => z^6) (VarianceDSix.phase_neg_one_sub θ)
  have hI : Complex.I^(6:ℕ)=-1 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,Complex.I_sq]; norm_num
  rw [mul_pow,mul_pow,hI,mul_neg,mul_one] at H
  have e (z w : ℂ) : (z-w)^6=z*z*z*z*z*z-6*(z*z*z*z*z*w)+15*(z*z*z*z*w*w)-
      20*(z*z*z*w*w*w)+15*(z*z*w*w*w*w)-6*(z*w*w*w*w*w)+w*w*w*w*w*w := by ring
  rw [e] at H
  simp only [h] at H
  norm_num at H
  rw [Complex.ofReal_sin]
  linear_combination H/64

def phaseWeight (n : ℤ) : ℝ :=
  if n=0 then 1 else if n=2 ∨ n=-2 then -(3/4) else if n=4 ∨ n=-4 then 3/10
  else if n=6 ∨ n=-6 then -(1/20) else 0

abbrev phase_continuous := VarianceDSix.phase_continuous

theorem phase_weight_integral (n : ℤ) :
    (8/(5*(Real.pi:ℂ)))*(∫ θ in -Real.pi..Real.pi, (Real.sin θ:ℂ)^6 * VarianceDSix.phase n θ) =
      (phaseWeight n:ℂ) := by
  have he (θ : ℝ) :
      (Real.sin θ:ℂ)^6 * VarianceDSix.phase n θ =
        (1/64:ℂ)*(-VarianceDSix.phase (6+n) θ + 6*VarianceDSix.phase (4+n) θ - 15*VarianceDSix.phase (2+n) θ + 20*VarianceDSix.phase n θ -
          15*VarianceDSix.phase (-2+n) θ + 6*VarianceDSix.phase (-4+n) θ - VarianceDSix.phase (-6+n) θ) := by
    rw [phase_sin_six,phase_add,phase_add,phase_add,phase_add,phase_add,phase_add]
    have hz : VarianceDSix.phase 0 θ = 1 := by simp [VarianceDSix.phase]
    rw [hz]
    ring
  have h (i : ℤ) := (phase_continuous i).intervalIntegrable (μ:=volume) (-Real.pi) Real.pi
  have h6 : IntervalIntegrable (fun x => -VarianceDSix.phase (6+n) x) volume
      (-Real.pi) Real.pi := (h (6+n)).neg
  have h4 := (h (4+n)).const_mul (6:ℂ)
  have h2 := (h (2+n)).const_mul (15:ℂ)
  have h0 := (h n).const_mul (20:ℂ)
  have h₂ := (h (-2+n)).const_mul (15:ℂ)
  have h₄ := (h (-4+n)).const_mul (6:ℂ)
  have h₆ := h (-6+n)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (((((h6.add h4).sub h2).add h0).sub h₂).add h₄) h₆,
    intervalIntegral.integral_add ((((h6.add h4).sub h2).add h0).sub h₂) h₄,
    intervalIntegral.integral_sub (((h6.add h4).sub h2).add h0) h₂,
    intervalIntegral.integral_add ((h6.add h4).sub h2) h0,
    intervalIntegral.integral_sub (h6.add h4) h2,intervalIntegral.integral_add h6 h4]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,VarianceDSix.phase_integral]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hA : n=0
  · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
  · by_cases hB : n=2
    · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
    · by_cases hC : n=-2
      · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
      · by_cases hD : n=4
        · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
        · by_cases hE : n=-4
          · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
          · by_cases hF : n=6
            · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
            · by_cases hG : n=-6
              · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
              · have h1 : 6+n ≠ 0 := by omega
                have h2' : 4+n ≠ 0 := by omega
                have h3 : 2+n ≠ 0 := by omega
                have h4' : -2+n ≠ 0 := by omega
                have h5 : -4+n ≠ 0 := by omega
                have h6' : -6+n ≠ 0 := by omega
                simp [phaseWeight,hA,hB,hC,hD,hE,hF,hG,h1,h2',h3,h4',h5,h6']

#print axioms height_density_cos_substitution
#print axioms symmetric_height_density_cos
#print axioms phase_weight_integral
end VarianceDEight
