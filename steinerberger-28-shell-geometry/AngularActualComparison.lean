import AngularActual
import AngularWronskian
import Mathlib.Analysis.Calculus.Deriv.Polynomial
open Set MeasureTheory Filter
open scoped Topology Interval
namespace GenericAngularODE
noncomputable section

theorem angular_integral_pos {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    0 < A p r := by
  have hq (z : ℝ) (hz : z ∈ Icc (-1) 1) : 0 < q r z := by
    have hm : r*z ≤ |r| := (le_abs_self (r*z)).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (abs_le.mpr hz))
    have hsq : 0 < (1-|r|)^2 := sq_pos_of_ne_zero (by linarith [abs_lt.mpr hr])
    unfold q
    nlinarith [sq_abs r]
  have hw : Continuous (w p) := (Real.continuous_rpow_const hp).comp (by fun_prop)
  have hqct : ContinuousOn (fun z => q r z ^ (1/2:ℝ)) (Icc (-1) 1) := by
    intro z hz
    exact (Real.continuousAt_rpow_const (q r z) _ (Or.inl (hq z hz).ne')).comp_continuousWithinAt
      (show ContinuousAt (q r) z by unfold q; fun_prop).continuousWithinAt
  apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ)<1) (hw.continuousOn.mul hqct)
  · intro z hz
    change 0 ≤ w p z * q r z ^ (1/2:ℝ)
    have hz' : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le,hz.2⟩
    have hs := mul_nonneg (show 0 ≤ 1 - |z| by linarith) (show 0 ≤ 1 + |z| by positivity)
    exact mul_nonneg (Real.rpow_nonneg (by nlinarith [sq_abs z]) _)
      (Real.rpow_nonneg (hq z ⟨hz.1.le,hz.2⟩).le _)
  · refine ⟨0, by constructor <;> norm_num, ?_⟩
    simpa [ka, w] using Real.rpow_pos_of_pos (hq 0 (by constructor <;> norm_num)) (1/2:ℝ)

theorem angular_integral_eq_of_ode {p : ℝ} (hp : 0 ≤ p) {g g₁ g₂ : ℝ → ℝ}
    (hg₀ : ContinuousAt g 0) (hg₁₀ : ContinuousAt g₁ 0) (hzero : g 0 = A p 0)
    (hg₁ : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt g (g₁ r) r)
    (hg₂ : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt g₁ (g₂ r) r)
    (hg : ∀ r ∈ Ioo (0:ℝ) 1,
      (1-r^2)*r*g₂ r+(2*p+2)*(1+r^2)*g₁ r-(2*p+2)*r*g r=0) :
    EqOn (A p) g (Ico (0:ℝ) 1) := by
  have h0 : (0:ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have inc {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : r ∈ Ioo (-1) 1 := ⟨by linarith [hr.1], hr.2⟩
  refine angular_ode_unique (by linarith) (angular_hasDerivAt_A hp h0).continuousAt
    (angular_hasDerivAt_A₁ hp h0).continuousAt hg₀ hg₁₀ (angular_integral_pos hp h0).ne'
    hzero (fun r hr => (angular_integral_pos hp (inc hr)).ne')
    (fun _ hr => angular_hasDerivAt_A hp (inc hr))
    (fun _ hr => angular_hasDerivAt_A₁ hp (inc hr)) hg₁ hg₂ ?_ hg
  intro r hr
  convert angular_ode_kernels hp (inc hr) using 1
  ring

#print axioms angular_integral_eq_of_ode
end
end GenericAngularODE
open Polynomial Set
namespace GenericAngularODE
noncomputable section

private theorem poly_coeff_XD₂ (P : ℝ[X]) (n : ℕ) :
    (X * P.derivative.derivative).coeff n = P.coeff (n + 1) * ((n : ℝ) + 1) * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul]; simp [coeff_derivative, Nat.cast_add, mul_comm]

private theorem poly_coeff_X₂D₂ (P : ℝ[X]) (n : ℕ) :
    (X ^ 2 * P.derivative.derivative).coeff n = P.coeff n * (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | _ | n
  · simp
  · simp [coeff_X_pow_mul']
  rw [coeff_X_pow_mul', if_pos (by omega)]
  have h : n + 1 + 1 - 2 = n := by omega
  simp [h, coeff_derivative, Nat.cast_add]

private theorem poly_coeff_XD₁ (P : ℝ[X]) (n : ℕ) :
    (X * P.derivative).coeff n = P.coeff n * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul]; simp [coeff_derivative, mul_comm]

theorem angular_poly_ode_of_recurrence (c : ℝ) (hc : 0 < c) (P : ℝ[X])
    (h : ∀ n : ℕ, P.coeff (n + 1) =
      P.coeff n * ((n : ℝ) - 1 / 2) * ((n : ℝ) - (c - 1 / 2))
        / (((n : ℝ) + 1) * ((n : ℝ) + c))) :
    X * P.derivative.derivative - X ^ 2 * P.derivative.derivative + C c * P.derivative
      + C (c - 1) * (X * P.derivative) - C ((2 * c - 1) / 4) * P = 0 := by
  ext n
  have hn := (eq_div_iff (by positivity : 0 < ((n:ℝ)+1)*((n:ℝ)+c)).ne').mp (h n)
  simp only [coeff_add, coeff_sub, coeff_zero, poly_coeff_X₂D₂, poly_coeff_XD₁,
    coeff_C_mul, coeff_derivative]
  linear_combination hn

/-- Any polynomial with the coefficient recurrence and matching constant
term agrees with the actual angular integral throughout the radial interval. -/
theorem angular_integral_eq_polynomial {p : ℝ} (hp : 0 ≤ p) (P : ℝ[X])
    (h0 : P.coeff 0 = A p 0)
    (h : ∀ n : ℕ, P.coeff (n + 1) =
      P.coeff n * ((n : ℝ) - 1 / 2) * ((n : ℝ) - (p + 1))
        / (((n : ℝ) + 1) * ((n : ℝ) + (p + 3/2)))) :
    EqOn (A p) (fun r => P.eval (r^2)) (Ico (0:ℝ) 1) := by
  let g := fun r : ℝ => P.eval (r^2)
  let g₁ := fun r : ℝ => 2*r*P.derivative.eval (r^2)
  let g₂ := fun r : ℝ => 2*P.derivative.eval (r^2)+4*r^2*P.derivative.derivative.eval (r^2)
  have hg₁ (x : ℝ) : HasDerivAt g (g₁ x) x := by
    have ht := (P.hasDerivAt (x^2)).comp x (hasDerivAt_pow 2 x)
    convert! ht using 1
    simp [g₁]
    ring
  have hg₂ (x : ℝ) : HasDerivAt g₁ (g₂ x) x := by
    have ht := ((hasDerivAt_id x).const_mul (2:ℝ)).mul
      ((P.derivative.hasDerivAt (x^2)).comp x (hasDerivAt_pow 2 x))
    convert! ht using 1
    simp [g₂]
    ring
  refine angular_integral_eq_of_ode hp (hg₁ 0).continuousAt (hg₂ 0).continuousAt
    (by rw [show (0:ℝ)^2 = 0 by norm_num, ← coeff_zero_eq_eval_zero]; exact h0) (fun x _ => hg₁ x) (fun x _ => hg₂ x) ?_
  intro x _
  let c : ℝ := p+3/2
  have he := angular_poly_ode_of_recurrence c (by dsimp [c]; linarith)
    P (by simpa only [c, show p+3/2-1/2=p+1 by ring] using h)
  have hh := congrArg (Polynomial.eval (x^2)) he
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at hh
  dsimp [g, g₁, g₂, c] at *
  linear_combination (4*x)*hh

#print axioms angular_integral_eq_polynomial
end
end GenericAngularODE
