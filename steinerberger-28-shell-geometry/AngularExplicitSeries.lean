import AngularSeriesBridge
import Mathlib.Analysis.PSeries
open Set
namespace GenericAngularODE
noncomputable section

def angularRatio (p j : ℝ) : ℝ := (j-1/2)*(j-(p+1))/((j+1)*(j+(p+3/2)))

def angularCoeff (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => angularCoeff p j * angularRatio p j

theorem angularRatio_bound {p j : ℝ} (hp : 0 ≤ p) (hj : p+1 ≤ j) :
    0 ≤ angularRatio p j ∧ angularRatio p j ≤ (j/(j+1))^4 := by
  have hj1 : 1 ≤ j := by linarith
  have hD : 0 < (j+1)*(j+(p+3/2)) := by positivity
  have hD0 : 0 < (j+1)*(j+3/2) := by positivity
  have hN : 0 ≤ (j-1/2)*(j-(p+1)) := by
    exact mul_nonneg (by linarith) (by linarith)
  have hNp : (j-1/2)*(j-(p+1)) ≤ (j-1/2)*(j-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hDp : (j+1)*(j+3/2) ≤ (j+1)*(j+(p+3/2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨div_nonneg hN hD.le, ?_⟩
  calc
    angularRatio p j ≤ (j-1/2)*(j-1)/((j+1)*(j+3/2)) :=
      div_le_div₀ (hN.trans hNp) hNp hD0 hDp
    _ ≤ (j/(j+1))^4 := by
      rw [div_pow, div_le_div_iff₀ hD0 (by positivity)]
      have hj0 : 0 ≤ j := by linarith
      have h3 : 0 ≤ j^3 := by positivity
      have h2 : 1 ≤ j^2 := by nlinarith [sq_nonneg (j-1)]
      have hmul : 0 ≤ (j+1)*(j^3+2*j^2-1/2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith only [show j^4*((j+1)*(j+3/2)) - (j-1/2)*(j-1)*(j+1)^4 =
          (j+1)*(j^3+2*j^2-1/2) by ring, hmul]

theorem angularCoeff_decay {p : ℝ} (hp : 0 ≤ p) {a : ℕ → ℝ}
    (ha : ∀ j, a (j+1) = a j * angularRatio p j)
    {N : ℕ} (hN : p+1 ≤ (N:ℝ)) {j : ℕ} (hj : N ≤ j) :
    |a j| ≤ |a N| *(N:ℝ)^4/(j:ℝ)^4 := by
  have hN0 : 0 < (N:ℝ) := by linarith
  induction j, hj using Nat.le_induction with
  | base => field_simp; exact le_rfl
  | succ j hj ih =>
    have hjN : (N:ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : 0 < (j:ℝ) := hN0.trans_le hjN
    obtain ⟨hq0,hq⟩ := angularRatio_bound hp (hN.trans hjN)
    rw [ha, abs_mul, abs_of_nonneg hq0]
    refine (mul_le_mul ih hq hq0 (by positivity)).trans_eq ?_
    push_cast
    field_simp

theorem angularRecurrence_summable {p : ℝ} (hp : 0 ≤ p) {a : ℕ → ℝ}
    (ha : ∀ j, a (j+1) = a j * angularRatio p j) :
    Summable fun j : ℕ => ((j:ℝ)+1)^2 * |a j| := by
  obtain ⟨N,hN⟩ := exists_nat_ge (p+1)
  have hN1 : 1 ≤ (N:ℝ) := by linarith
  have hS := (summable_nat_add_iff N).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  apply (summable_nat_add_iff N).mp
  refine (hS.mul_left (4*(|a N| *(N:ℝ)^4))).of_nonneg_of_le (fun _ => by positivity) ?_
  intro j
  let x : ℝ := ((j+N:ℕ):ℝ)
  have hNj : N ≤ j+N := by omega
  have hxN : (N:ℝ) ≤ x := by
    change (N:ℝ) ≤ ((j+N:ℕ):ℝ)
    exact_mod_cast hNj
  have hx1 : 1 ≤ x := hN1.trans hxN
  have hx0 : 0 < x := by linarith
  change (x+1)^2 * |a (j+N)| ≤ 4*(|a N| *(N:ℝ)^4)*(1/x^2)
  calc
    _ ≤ (2*x)^2 * |a (j+N)| := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (abs_nonneg _)
    _ ≤ (2*x)^2 * (|a N| *(N:ℝ)^4/x^4) :=
      mul_le_mul_of_nonneg_left (angularCoeff_decay hp ha hN hNj) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem angular_integral_eq_explicit_series {p r : ℝ} (hp : 0 ≤ p)
    (hr : r ∈ Ico (0:ℝ) 1) :
    A p r / A p 0 = ∑' n : ℕ, angularCoeff p n*(r^2)^n := by
  have h : ∀ j, angularCoeff p (j+1) = angularCoeff p j * angularRatio p j := fun _ => rfl
  obtain ⟨h0,h1,h2⟩ := angJets_summable_of_second_moment (angularRecurrence_summable hp h)
  refine normalized_angular_integral_eq_series hp (angularCoeff p) h0 h1 h2 rfl ?_ hr
  intro j
  rw [h, angularRatio]
  ring

#print axioms angular_integral_eq_explicit_series
end
end GenericAngularODE
