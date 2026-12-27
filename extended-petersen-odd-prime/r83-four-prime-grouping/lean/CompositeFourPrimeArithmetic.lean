import Mathlib

namespace CompositeFourPrime

/-- The ordinary incidence criterion leaves enough units for all multis
and one extra unit for a possible singleton. -/
theorem unit_surplus {k u l m i : ℤ}
    (hsize : k = u + l + m) (hi : l + 2*m ≤ i) (hlt : i < k) :
    m+1 ≤ u := by omega

/-- Exact exceptional-support counting formulas imply a weighted deficit identity. -/
theorem exceptional_deficit {t nAll mAll k eps dmax : ℤ}
    (hN : 2*nAll = 2125*t-1) (hM : 2*mAll = 397*t-1)
    (hk : 4*k = 5005*t-1) (hd : dmax = nAll + mAll - k + eps)
    (ht : 1 ≤ t) (he : 0 ≤ eps ∧ eps ≤ 1) :
    4*dmax = 39*t-3+4*eps ∧ dmax+1 ≤ 24*t ∧ nAll < k := by
  rcases he with ⟨he₀, he₁⟩
  have hEq : 4*dmax = 39*t-3+4*eps := by linarith
  exact ⟨hEq, by linarith, by linarith⟩

/-- If the exceptional weighted deficit is positive, each complementary
double-support pool has enough members for ceil(D/2) pairs. -/
theorem exceptional_capacity {t dmax d r a b : ℤ}
    (_ht : 1 ≤ t) (hcap : dmax+1 ≤ 24*t)
    (_hd : 1 ≤ d) (hr : 2*r-1 ≤ d ∧ d ≤ 2*r)
    (ha : 2*(12*t-a) ≤ dmax-d)
    (hb : 2*(12*t-b) ≤ dmax-d) :
    r ≤ a ∧ r ≤ b := by omega

/-- Chosen complementary pairs repair the deficit while reserving parity units,
and the remaining multitype + unit pair count is exact. -/
theorem repair_deficit {u m eps r d : ℤ}
    (hd : d = m-u+eps)
    (hr : d ≤ 2*r) (hrem : 2*r ≤ m)
    (_hreserve : eps ≤ u) :
    0 ≤ m-2*r ∧ m-2*r ≤ u-eps := by omega

/-- Integer rounding of strict singleton-class bound after multitype removes. -/
theorem residual_bound {k eps r m lp residual : ℤ}
    (he : 0 ≤ eps ∧ eps ≤ 1)
    (hparity : ∃ q : ℤ, k=2*q+eps)
    (hr : 0 ≤ r)
    (hres : residual=k-2*(m-r)-eps)
    (hsmall : 2*(lp+m)<k) :
    2*lp ≤ residual := by obtain ⟨q,hq⟩ := hparity; omega

/-- Distinct opposite-half positions cannot lie in a single contiguous block
of length at most half. -/
theorem opposite_half_not_same_block {start len x half : ℕ}
    (hlen : len ≤ half) (hx : start ≤ x)
    (hy : x+half < start+len) : False := by omega

/-- Rational inequalities used for the prime-support case distinction. -/
theorem reciprocal_checks :
    (1:ℚ)/5+1/7+1/11+1/17 < 1/2 ∧
    (1:ℚ)/5+1/7+1/11 < 1/2 ∧
    (1:ℚ)/5+1/(7*11)+1/(7*13)+1/(11*13)<1/4 ∧
    (1:ℚ)/7+1/(5*7)+1/(5*11)+1/(7*11)<1/4 := by norm_num

#print axioms unit_surplus
#print axioms exceptional_deficit
#print axioms exceptional_capacity
#print axioms repair_deficit
#print axioms residual_bound
#print axioms opposite_half_not_same_block
#print axioms reciprocal_checks

end CompositeFourPrime
