import Dim6Fourier
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDTen

theorem height_density_cos_substitution (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(7/2:ℝ)*f t) =
      ∫ θ in (0:ℝ)..Real.pi, Real.sin θ^8*f (Real.cos θ) := by
  let g (t : ℝ) := (1-t^2)^(7/2:ℝ)*f t
  have hg : Continuous g := (by fun_prop (disch := positivity) :
      Continuous (fun t : ℝ => (1-t^2)^(7/2:ℝ))).mul hf
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi)
    (f:=Real.cos) (f':=fun x => -Real.sin x) (g:=g)
    (fun x _ => Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn hg
  rw [Real.cos_zero,Real.cos_pi] at h
  have hrev : (∫ t in (1:ℝ)..(-1), g t) = -(∫ t in (-1:ℝ)..1, g t) := by rw [intervalIntegral.integral_symm]
  rw [hrev] at h
  have he : (∫ θ in (0:ℝ)..Real.pi, (g ∘ Real.cos) θ * -Real.sin θ) =
      -(∫ θ in (0:ℝ)..Real.pi, Real.sin θ^8*f (Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsq : 1-(Real.cos θ)^2=(Real.sin θ)^2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    change ((1-(Real.cos θ)^2)^(7/2:ℝ)*f (Real.cos θ))* -Real.sin θ = _
    rw [hsq, show ((Real.sin θ)^2)^(7/2:ℝ)=(Real.sin θ)^7 by
      rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs,
        show ((2:ℕ):ℝ)*(7/2)=(7:ℕ) by norm_num,Real.rpow_natCast] ]
    ring
  rw [he] at h
  exact (neg_inj.mp h).symm

theorem symmetric_height_density_cos (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(7/2:ℝ)*f t) =
      (1/2:ℝ)*(∫ θ in -Real.pi..Real.pi, Real.sin θ^8*f (Real.cos θ)) := by
  let g (θ : ℝ) := Real.sin θ^8*f (Real.cos θ)
  have hg : Continuous g := (Real.continuous_sin.pow 8).mul (hf.comp Real.continuous_cos)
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


theorem phase_sin_eight (θ : ℝ) :
    ((Real.sin θ:ℂ)^8) = (VarianceDSix.phase 8 θ - 8*VarianceDSix.phase 6 θ + 28*VarianceDSix.phase 4 θ - 56*VarianceDSix.phase 2 θ + 70*VarianceDSix.phase 0 θ - 56*VarianceDSix.phase (-2) θ + 28*VarianceDSix.phase (-4) θ - 8*VarianceDSix.phase (-6) θ + VarianceDSix.phase (-8) θ)/256 := by
  have h (m n : ℤ) : VarianceDSix.phase m θ * VarianceDSix.phase n θ =
      VarianceDSix.phase (m+n) θ := (phase_add m n θ).symm
  have H := congrArg (fun z : ℂ => z^8) (VarianceDSix.phase_neg_one_sub θ)
  have hI : Complex.I^(8:ℕ)=1 := by rw [show (8:ℕ)=2*4 by decide,pow_mul,Complex.I_sq]; norm_num
  rw [mul_pow,mul_pow,hI,mul_one] at H
  have e (z w : ℂ) : (z-w)^8 = z*z*z*z*z*z*z*z - 8*(z*z*z*z*z*z*z*w) + 28*(z*z*z*z*z*z*w*w) - 56*(z*z*z*z*z*w*w*w) + 70*(z*z*z*z*w*w*w*w) - 56*(z*z*z*w*w*w*w*w) + 28*(z*z*w*w*w*w*w*w) - 8*(z*w*w*w*w*w*w*w) + w*w*w*w*w*w*w*w := by ring
  rw [e] at H
  simp only [h] at H
  norm_num at H
  rw [Complex.ofReal_sin]
  linear_combination -H/256

def phaseWeight (n : ℤ) : ℝ :=
  if n=0 then 1 else if n=2 ∨ n=-2 then -(4/5) else if n=4 ∨ n=-4 then 2/5
  else if n=6 ∨ n=-6 then -(4/35) else if n=8 ∨ n=-8 then 1/70 else 0

abbrev phase_continuous := VarianceDSix.phase_continuous

theorem phase_weight_integral (n : ℤ) :
    (64/(35*(Real.pi:ℂ)))*(∫ θ in -Real.pi..Real.pi, (Real.sin θ:ℂ)^8 * VarianceDSix.phase n θ) =
      (phaseWeight n:ℂ) := by
  have he (θ : ℝ) :
      (Real.sin θ:ℂ)^8 * VarianceDSix.phase n θ =
        (1/256:ℂ)*(VarianceDSix.phase (8+n) θ - 8*VarianceDSix.phase (6+n) θ + 28*VarianceDSix.phase (4+n) θ - 56*VarianceDSix.phase (2+n) θ + 70*VarianceDSix.phase n θ - 56*VarianceDSix.phase (-2+n) θ + 28*VarianceDSix.phase (-4+n) θ - 8*VarianceDSix.phase (-6+n) θ + VarianceDSix.phase (-8+n) θ) := by
    rw [phase_sin_eight,phase_add,phase_add,phase_add,phase_add,phase_add,phase_add,phase_add,phase_add]
    have hz : VarianceDSix.phase 0 θ = 1 := by simp [VarianceDSix.phase]
    rw [hz]
    ring
  have h (i : ℤ) := (phase_continuous i).intervalIntegrable (μ:=volume) (-Real.pi) Real.pi
  have hi0 := h (8+n)
  have hi1 := (h (6+n)).const_mul (8:ℂ)
  have hi2 := (h (4+n)).const_mul (28:ℂ)
  have hi3 := (h (2+n)).const_mul (56:ℂ)
  have hi4 := (h n).const_mul (70:ℂ)
  have hi5 := (h (-2+n)).const_mul (56:ℂ)
  have hi6 := (h (-4+n)).const_mul (28:ℂ)
  have hi7 := (h (-6+n)).const_mul (8:ℂ)
  have hi8 := h (-8+n)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((((((hi0.sub hi1).add hi2).sub hi3).add hi4).sub hi5).add hi6).sub hi7) hi8,
    intervalIntegral.integral_sub ((((((hi0.sub hi1).add hi2).sub hi3).add hi4).sub hi5).add hi6) hi7,
    intervalIntegral.integral_add (((((hi0.sub hi1).add hi2).sub hi3).add hi4).sub hi5) hi6,
    intervalIntegral.integral_sub ((((hi0.sub hi1).add hi2).sub hi3).add hi4) hi5,
    intervalIntegral.integral_add (((hi0.sub hi1).add hi2).sub hi3) hi4,
    intervalIntegral.integral_sub ((hi0.sub hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.sub hi1) hi2,
    intervalIntegral.integral_sub hi0 hi1]
  simp only [intervalIntegral.integral_const_mul,VarianceDSix.phase_integral]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hN0 : n=0
  · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
  · by_cases hN1 : n=2
    · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
    · by_cases hN2 : n=-2
      · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
      · by_cases hN3 : n=4
        · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
        · by_cases hN4 : n=-4
          · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
          · by_cases hN5 : n=6
            · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
            · by_cases hN6 : n=-6
              · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
              · by_cases hN7 : n=8
                · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
                · by_cases hN8 : n=-8
                  · subst n; norm_num [phaseWeight]; field_simp [hp]; ring
                  · have hZ0 : 8+n ≠ 0 := by omega
                    have hZ1 : 6+n ≠ 0 := by omega
                    have hZ2 : 4+n ≠ 0 := by omega
                    have hZ3 : 2+n ≠ 0 := by omega
                    have hZ4 : -2+n ≠ 0 := by omega
                    have hZ5 : -4+n ≠ 0 := by omega
                    have hZ6 : -6+n ≠ 0 := by omega
                    have hZ7 : -8+n ≠ 0 := by omega
                    simp [phaseWeight,hN0,hN1,hN2,hN3,hN4,hN5,hN6,hN7,hN8,hZ0,hZ1,hZ2,hZ3,hZ4,hZ5,hZ6,hZ7]


#print axioms height_density_cos_substitution
#print axioms symmetric_height_density_cos
#print axioms phase_weight_integral
end VarianceDTen
