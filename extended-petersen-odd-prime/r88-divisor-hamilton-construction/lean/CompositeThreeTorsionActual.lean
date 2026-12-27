/- SPDX-License-Identifier: MIT -/
import CompositeThreeTorsion
import CompositeDivisorPair
import CompositeUnitNecessary

namespace CompositeThreeTorsionActual
open EPGOrbit EPGGeneral CompositeUnitNormalize CompositeThreeTorsion CompositeDivisorPair CompositeUnitNecessary
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Unconditional infinite class: every nonzero order-three direction and
every unit direction admit the two actual Hamilton cycles in modulus 3*A. -/
theorem actual_three_torsion_unit_pair {k A : ℕ} (hn : 4*k+1=A*3)
    (hA : 3≤A) (a b : V k) (ha : a≠0) (h3 : (3:V k)*a=0)
    (hb : IsUnit b) : PairDecomp k a b :=
  three_torsion_unit_pair hn (divisor_pair_decomposition_auto k A 3 hn hA (by decide))
    a b ha h3 hb

/-- All nonzero nonunit residues mod 9 have order three. -/
theorem normalized9 : NormalizedNonunitAt 2 := by
  intro a ha hu
  have hdiv : 3∣a.val := nonunit_prime_pow_dvd (n:=9) (p:=3) (r:=2)
      (by decide) (by decide) (by decide) a hu
  obtain ⟨j,hj⟩ := hdiv
  have hz : ((3*a.val:ℕ):V 2)=0 := by
    apply (ZMod.natCast_eq_zero_iff (3*a.val) 9).mpr
    refine ⟨j,?_⟩
    rw [hj]
    ring
  have h3 : (3:V 2)*a=0 := by
    push_cast at hz
    simpa only [ZMod.natCast_zmod_val] using hz
  exact actual_three_torsion_unit_pair (A:=3) (by decide) (by decide) a 1 ha h3 isUnit_one

theorem oneUnit9 : OneUnitAt 2 := one_unit_from_normalized normalized9
theorem bfm9 : CompositePairCycles.BFMAt 2 :=
  bfm_prime_pow_from_one_unit 2 3 2 (by decide) (by decide) (by decide) oneUnit9

#print axioms actual_three_torsion_unit_pair
#print axioms normalized9
#print axioms oneUnit9
#print axioms bfm9
end CompositeThreeTorsionActual
