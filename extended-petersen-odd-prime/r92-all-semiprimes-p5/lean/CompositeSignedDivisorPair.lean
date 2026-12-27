/- SPDX-License-Identifier: MIT -/
import CompositePowerPairBridge

namespace CompositeSignedDivisorPair
open CompositeUnitNormalize CompositePairCycles CompositeDivisorPair CompositePowerPairBridge

abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Unit scaling of a divisor snake also gives a decomposition if the
first direction is the negative of the desired direction. -/
theorem divisor_reverse_congruent_pair (k a b A M j : ℕ) (hn : 4*k+1=A*M)
    (hA : 3≤A) (hM : 3≤M) (hu : (4*k+1).Coprime b)
    (he : A*b+a=j*(4*k+1)) : PairDecomp k (a:V k) (b:V k) := by
  obtain ⟨u,hu'⟩ := (ZMod.isUnit_iff_coprime b (4*k+1)).mpr hu.symm
  have hpair := pair_mulUnit u (divisor_pair_decomposition_auto k A M hn hA hM)
  have hzero : ((A*b:ℕ):V k)+(a:V k)=0 := by
    rw [←Nat.cast_add,he,Nat.cast_mul]
    have hz : ((4*k+1:ℕ):V k)=0 := ZMod.natCast_self _
    rw [hz,mul_zero]
  have hcast : ((A*b:ℕ):V k)=-(a:V k) := eq_neg_of_add_eq_zero_left hzero
  rw [one_mul,hu',←Nat.cast_mul,hcast] at hpair
  exact pair_neg_left hpair

theorem divisor_signed_congruent_pair (k a b A M j : ℕ) (hn : 4*k+1=A*M)
    (hA : 3≤A) (hM : 3≤M) (hu : (4*k+1).Coprime b)
    (he : A*b=a+j*(4*k+1) ∨ A*b+a=j*(4*k+1)) :
    PairDecomp k (a:V k) (b:V k) := by
  rcases he with h|h
  · exact divisor_congruent_pair k a b A M j hn hA hM hu h
  · exact divisor_reverse_congruent_pair k a b A M j hn hA hM hu h

#print axioms divisor_reverse_congruent_pair
#print axioms divisor_signed_congruent_pair
end CompositeSignedDivisorPair
