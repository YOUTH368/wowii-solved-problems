import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial
noncomputable section
namespace VarianceDSix

def binCoeff : ℕ → ℚ
  | 0 => 1
  | n+1 => binCoeff n * (((n:ℚ)-1/2)/((n:ℚ)+1))

def rawAngularCoeff (j : ℕ) : ℚ :=
  binCoeff j ^ 2 -
    (if 1 ≤ j then (4/3)*binCoeff (j-1)*binCoeff (j+1) else 0) +
    (if 2 ≤ j then (1/3)*binCoeff (j-2)*binCoeff (j+2) else 0)

def angularCoeffSix : ℕ → ℚ
  | 0 => 1
  | j+1 => angularCoeffSix j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-5)/((12+4*(j:ℚ))*((j:ℚ)+1)))

theorem binCoeff_closed (n : ℕ) :
    (binCoeff n : ℂ) = Ring.choose (1/2:ℂ) n * (-1:ℂ)^n := by
  have hChoose (n : ℕ) :
      Ring.choose (1/2:ℂ) (n+1) =
        Ring.choose (1/2:ℂ) n * ((1/2:ℂ)-n)/((n:ℂ)+1) := by
    have h₀ := Ring.descPochhammer_eq_factorial_smul_choose (1/2:ℂ) n
    have h₁ := Ring.descPochhammer_eq_factorial_smul_choose (1/2:ℂ) (n+1)
    simp only [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X,Polynomial.smeval_natCast,nsmul_eq_mul,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ] at h₁ h₀
    rw [h₀] at h₁
    have hn : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hfac : ((n.factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    apply (eq_div_iff hn).mpr
    apply (mul_right_cancel₀ hfac)
    norm_num only [pow_one,pow_zero,mul_one] at h₁
    convert h₁.symm using 1 <;> ring
  induction n with
  | zero => simp [binCoeff]
  | succ n ih =>
    rw [binCoeff,hChoose,pow_succ]
    push_cast
    rw [ih]
    ring

theorem rawAngularCoeff_factor (n : ℕ) :
    rawAngularCoeff (n+2) = binCoeff (n+2)^2 *
      (30/(((n:ℚ)+3)*((n:ℚ)+4)*(2*(n:ℚ)-1)*(2*(n:ℚ)+1))) := by
  unfold rawAngularCoeff
  rw [if_pos (by omega),if_pos (by omega)]
  rw [show n+2-1=n+1 by omega,show n+2-2=n by omega]
  simp only [binCoeff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hn : 0 ≤ (n:ℚ) := by positivity
  have hA : (n:ℚ)+1 ≠ 0 := by positivity
  have hB : (n:ℚ)+2 ≠ 0 := by positivity
  have hC : (n:ℚ)+3 ≠ 0 := by positivity
  have hD : (n:ℚ)+4 ≠ 0 := by positivity
  have hF : 2*(n:ℚ)+1 ≠ 0 := by positivity
  have hE : 2*(n:ℚ)-1 ≠ 0 := by
    rcases n with _|n
    · norm_num
    · push_cast
      have : (0:ℚ) ≤ n := by positivity
      linarith
  field_simp [hA,hB,hC,hD,hE,hF]
  ring

theorem rawAngularCoeff_eq (n : ℕ) : rawAngularCoeff n = angularCoeffSix n := by
  induction n with
  | zero => norm_num [rawAngularCoeff,binCoeff,angularCoeffSix]
  | succ n ih =>
    rcases n with _| ⟨_|n⟩
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffSix]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffSix]
    · rw [show n+1+1+1 = (n+1)+2 by omega,rawAngularCoeff_factor,
        show angularCoeffSix ((n+1)+2)=angularCoeffSix (n+2) *
          ((2*((n+2:ℕ):ℚ)-1)*(2*((n+2:ℕ):ℚ)-5)/
            ((12+4*((n+2:ℕ):ℚ))*(((n+2:ℕ):ℚ)+1))) from rfl,
        ← ih,show n+1+1=n+2 by omega,rawAngularCoeff_factor,
        show binCoeff ((n+1)+2)=binCoeff (n+2)*((((n+2:ℕ):ℚ)-1/2)/(((n+2:ℕ):ℚ)+1)) from rfl]
      push_cast
      have hn : 0 ≤ (n:ℚ) := by positivity
      have he : 2*(n:ℚ)-1 ≠ 0 := by
        rcases n with _|n
        · norm_num
        · push_cast
          have : (0:ℚ) ≤ n := by positivity
          linarith
      have hp₁ : 2*(n:ℚ)+1 ≠ 0 := by positivity
      have hp₂ : 2*((n:ℚ)+1)-1 ≠ 0 := by linarith
      have hp₃ : 2*((n:ℚ)+1)+1 ≠ 0 := by positivity
      have he' : -1+(n:ℚ)*2 ≠ 0 := by convert he using 1; ring
      field_simp [he,he',hp₁,hp₂,hp₃]
      ring_nf
      field_simp [he']
      ring


theorem binomial_sqrt_hasSum {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ => (binCoeff n : ℂ)*u^n) ((1-u)^(1/2:ℂ)) := by
  have hm : -u ∈ Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball,edist_dist]
    simpa only [dist_zero_right,norm_neg,ENNReal.ofReal_lt_one] using hu
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a:=(1/2:ℂ))).hasSum_sub hm
  rw [← sub_eq_add_neg] at hs
  have H (n : ℕ) : (binomialSeries ℂ (1/2:ℂ) n) (fun _ => -u-0) =
      (binCoeff n : ℂ)*u^n := by
    rw [sub_zero,binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul,
      binCoeff_closed,show -u=(-1:ℂ)*u by simp,mul_pow]
    ring
  simpa only [H] using hs

theorem chord_sqrt_factor {u : ℂ} (hu : ‖u‖ < 1) :
    ((1-u)^(1/2:ℂ))*((1-(star u))^(1/2:ℂ)) = (‖1-u‖:ℂ) := by
  let a := (1-u)^(1/2:ℂ)
  have hs := Complex.mem_slitPlane_of_norm_lt_one (by simpa using hu : ‖-u‖ < 1)
  have harg : (1-u).arg ≠ Real.pi := by apply Complex.slitPlane_arg_ne_pi; simpa [sub_eq_add_neg] using hs
  have hconj : (1-star u)^(1/2:ℂ)=star a := by
    unfold a
    change (1-(starRingEnd ℂ) u)^(1/2:ℂ)=(starRingEnd ℂ) ((1-u)^(1/2:ℂ))
    rw [show (1-(starRingEnd ℂ) u:ℂ)=(starRingEnd ℂ) (1-u) by simp,Complex.conj_cpow _ _ harg]
    rw [map_div₀,map_one,show (starRingEnd ℂ) (2:ℂ)=2 from map_ofNat (starRingEnd ℂ) 2]
  rw [hconj]
  change a*(starRingEnd ℂ) a = _
  rw [Complex.mul_conj]
  congr 1
  have hSq : a^2=1-u := by
    unfold a
    rw [← Complex.cpow_nat_mul, show ((2:ℕ):ℂ)*(1/2:ℂ)=1 by norm_num,Complex.cpow_one]
  rw [← hSq, norm_pow,Complex.sq_norm]

#print axioms binomial_sqrt_hasSum
#print axioms chord_sqrt_factor
#print axioms binCoeff_closed
#print axioms rawAngularCoeff_factor
#print axioms rawAngularCoeff_eq
end VarianceDSix

