/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Positivity

namespace CompositeUniformIsoGrowth

/-- Elementary exponential domination, with an explicit finite start. -/
theorem linear_below_pow (t : ℕ) (ht : 16 ≤ t) : 96*t+93 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    omega

theorem order_below_pow (k : ℕ) (hk : 384 ≤ k) : 4*k+1 ≤ 2^(k/24) := by
  have ht : 16 ≤ k/24 := by omega
  exact (show 4*k+1 ≤ 96*(k/24)+93 by omega).trans (linear_below_pow _ ht)

/-- After division by the maximum multiplier-orbit bound n, the explicit
literal exponential family still has exponentially many representatives. -/
theorem uniform_iso_at_least (k g : ℕ) (hk : 384 ≤ k)
    (h : 2^(5*k/12-6) ≤ (4*k+1)*g) : 2^(k/3) ≤ g := by
  have he : k/24+k/3 ≤ 5*k/12-6 := by omega
  have hpow : 2^(k/24+k/3) ≤ 2^(5*k/12-6) := Nat.pow_le_pow_right (by decide) he
  have hall : 2^(k/24)*2^(k/3) ≤ 2^(k/24)*g := by
    rw [←pow_add]
    exact hpow.trans (h.trans (Nat.mul_le_mul_right _ (order_below_pow k hk)))
  have hp : 0 < (2:ℕ)^(k/24) := by positivity
  exact (Nat.le_of_mul_le_mul_left hall (by omega))

#print axioms linear_below_pow
#print axioms order_below_pow
#print axioms uniform_iso_at_least
end CompositeUniformIsoGrowth
