import Dim6SphereHeight
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDSix

theorem height_density_cos_substitution (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(3/2:ℝ)*f t) =
      ∫ θ in (0:ℝ)..Real.pi, Real.sin θ^4*f (Real.cos θ) := by
  let g (t : ℝ) := (1-t^2)^(3/2:ℝ)*f t
  have hg : Continuous g := (by fun_prop (disch := positivity) :
      Continuous (fun t : ℝ => (1-t^2)^(3/2:ℝ))).mul hf
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=Real.pi)
    (f:=Real.cos) (f':=fun x => -Real.sin x) (g:=g)
    (fun x _ => Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn hg
  rw [Real.cos_zero,Real.cos_pi] at h
  have hrev : (∫ t in (1:ℝ)..(-1), g t) = -(∫ t in (-1:ℝ)..1, g t) := by rw [intervalIntegral.integral_symm]
  rw [hrev] at h
  have he : (∫ θ in (0:ℝ)..Real.pi, (g ∘ Real.cos) θ * -Real.sin θ) =
      -(∫ θ in (0:ℝ)..Real.pi, Real.sin θ^4*f (Real.cos θ)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsq : 1-(Real.cos θ)^2=(Real.sin θ)^2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    change ((1-(Real.cos θ)^2)^(3/2:ℝ)*f (Real.cos θ))* -Real.sin θ = _
    rw [hsq, show ((Real.sin θ)^2)^(3/2:ℝ)=(Real.sin θ)^3 by
      rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs,
        show ((2:ℕ):ℝ)*(3/2)=(3:ℕ) by norm_num,Real.rpow_natCast] ]
    ring
  rw [he] at h
  exact (neg_inj.mp h).symm

theorem symmetric_height_density_cos (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(3/2:ℝ)*f t) =
      (1/2:ℝ)*(∫ θ in -Real.pi..Real.pi, Real.sin θ^4*f (Real.cos θ)) := by
  let g (θ : ℝ) := Real.sin θ^4*f (Real.cos θ)
  have hg : Continuous g := (Real.continuous_sin.pow 4).mul (hf.comp Real.continuous_cos)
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

def phase (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n:ℂ)*θ*Complex.I)

theorem phase_add (m n : ℤ) (θ : ℝ) : phase (m+n) θ = phase m θ*phase n θ := by
  unfold phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem phase_integral (n : ℤ) :
    (∫ θ in -Real.pi..Real.pi, phase n θ) = if n=0 then (2:ℂ)*Real.pi else 0 := by
  by_cases hn : n=0
  · subst n
    simp [phase,intervalIntegral.integral_const]
    ring
  · rw [if_neg hn]
    have hnZ : (n:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have he : (∫ θ in -Real.pi..Real.pi, phase n θ) =
        ∫ θ in -Real.pi..Real.pi, Complex.exp (((n:ℂ)*Complex.I)*θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      unfold phase
      ring_nf
    rw [he,integral_exp_mul_complex hnZ]
    have hp : Complex.exp ((n:ℂ)*Complex.I*(Real.pi:ℂ)) =
        Complex.exp ((n:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ)) := by
      rw [Complex.ofReal_neg]
      rw [show (n:ℂ)*Complex.I*(-(Real.pi:ℂ)) =
        (n:ℂ)*Complex.I*(Real.pi:ℂ)+ (-(n:ℤ):ℂ)*(2*Real.pi*Complex.I) by ring,
        Complex.exp_add, ← Int.cast_neg,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    rw [hp,sub_self,zero_div]


theorem phase_neg_one_sub (θ : ℝ) :
    phase 1 θ - phase (-1) θ = (2:ℂ)*Complex.I*(Real.sin θ:ℂ) := by
  unfold phase
  rw [show ((-1:ℤ):ℂ)*(θ:ℂ)*Complex.I = ((-θ:ℝ):ℂ)*Complex.I by push_cast; ring]
  simp only [Int.cast_one,one_mul,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,
    Complex.sin_neg,Complex.ofReal_sin]
  ring

theorem phase_sin_four (θ : ℝ) :
    ((Real.sin θ:ℂ)^4) =
      ((phase 4 θ - 4*phase 2 θ + 6*phase 0 θ - 4*phase (-2) θ + phase (-4) θ)/16) := by
  have h (m n : ℤ) : phase m θ * phase n θ = phase (m+n) θ := (phase_add m n θ).symm
  have H := congrArg (fun z : ℂ => z^4) (phase_neg_one_sub θ)
  have hI : Complex.I^(4:ℕ)=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  rw [mul_pow,mul_pow,hI,mul_one] at H
  have e (z w : ℂ) : (z-w)^4=z*z*z*z-4*(z*z*z*w)+6*(z*z*w*w)-4*(z*w*w*w)+w*w*w*w := by ring
  rw [e] at H
  simp only [h] at H
  norm_num at H
  rw [Complex.ofReal_sin]
  linear_combination -H/16

def phaseWeight (n : ℤ) : ℝ :=
  if n=0 then 1 else if n=2 ∨ n=-2 then -(2/3) else if n=4 ∨ n=-4 then 1/6 else 0


theorem phase_continuous (n : ℤ) : Continuous (phase n) := by unfold phase; fun_prop

theorem phase_weight_integral (n : ℤ) :
    (4/(3*(Real.pi:ℂ)))*(∫ θ in -Real.pi..Real.pi, (Real.sin θ:ℂ)^4 * phase n θ) =
      (phaseWeight n:ℂ) := by
  have he (θ : ℝ) :
      (Real.sin θ:ℂ)^4 * phase n θ =
        (1/16:ℂ)*(phase (4+n) θ - 4*phase (2+n) θ + 6*phase n θ -
          4*phase (-2+n) θ + phase (-4+n) θ) := by
    rw [phase_sin_four,phase_add,phase_add,phase_add,phase_add]
    simp only [show phase 0 θ = 1 by simp [phase] ]
    ring
  have h (i : ℤ) := (phase_continuous i).intervalIntegrable (μ:=volume) (-Real.pi) Real.pi
  have h4 := h (4+n)
  have h2 := (h (2+n)).const_mul (4:ℂ)
  have h0 := (h n).const_mul (6:ℂ)
  have h₂ := (h (-2+n)).const_mul (4:ℂ)
  have h₄ := h (-4+n)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((h4.sub h2).add h0).sub h₂) h₄,
    intervalIntegral.integral_sub ((h4.sub h2).add h0) h₂,
    intervalIntegral.integral_add (h4.sub h2) h0,intervalIntegral.integral_sub h4 h2]
  simp only [intervalIntegral.integral_const_mul,phase_integral]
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
          · have h1 : 4+n ≠ 0 := by omega
            have h2' : 2+n ≠ 0 := by omega
            have h3 : -2+n ≠ 0 := by omega
            have h4' : -4+n ≠ 0 := by omega
            simp [phaseWeight,hA,hB,hC,hD,hE,h1,h2',h3,h4']

theorem phase_abs (n : ℤ) (θ : ℝ) : ‖phase n θ‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem phase_natpow (n : ℤ) (θ : ℝ) (k : ℕ) :
    phase n θ ^ k = phase ((k:ℤ)*n) θ := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem phase_conj (n : ℤ) (θ : ℝ) :
    (starRingEnd ℂ) (phase n θ) = phase (-n) θ := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Int.cast_neg,map_intCast]
  congr 1
  ring

#print axioms phase_weight_integral
#print axioms phase_natpow
#print axioms phase_conj

#print axioms phase_sin_four

#print axioms height_density_cos_substitution
#print axioms symmetric_height_density_cos
#print axioms phase_integral
end VarianceDSix

