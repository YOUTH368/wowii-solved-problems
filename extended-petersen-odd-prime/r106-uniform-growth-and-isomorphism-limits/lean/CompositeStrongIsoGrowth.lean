/- SPDX-License-Identifier: MIT -/
import CompositeUniformIsoGrowth

namespace CompositeStrongIsoGrowth
open CompositeUniformIsoGrowth

theorem strong_uniform_iso_at_least (k g : ℕ) (hk : 384 ≤ k)
    (h : 2^(7*k/16-4) ≤ (4*k+1)*g) : 2^(3*k/8) ≤ g := by
  have he : k/24+3*k/8 ≤ 7*k/16-4 := by omega
  have hpow : 2^(k/24+3*k/8) ≤ 2^(7*k/16-4) := Nat.pow_le_pow_right (by decide) he
  have hall : 2^(k/24)*2^(3*k/8) ≤ 2^(k/24)*g := by
    rw [←pow_add]
    exact hpow.trans (h.trans (Nat.mul_le_mul_right _ (order_below_pow k hk)))
  exact (Nat.le_of_mul_le_mul_left hall (by positivity))

#print axioms strong_uniform_iso_at_least
end CompositeStrongIsoGrowth
