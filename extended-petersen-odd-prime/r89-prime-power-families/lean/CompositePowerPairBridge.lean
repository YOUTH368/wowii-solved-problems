/- SPDX-License-Identifier: MIT -/
import CompositePrimeSquareEPG

namespace CompositePowerPairBridge
open EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral Finset
open CompositeDefaultEvenKey CompositePairCycles CompositeUnitNormalize CompositeDivisorPair
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Transfer a divisor-direction Hamilton decomposition to any congruent
pair obtained by scaling with a unit. The integer j records the exact
multiple of the modulus in the congruence; no BFM premise. -/
theorem divisor_congruent_pair (k a b A M j : ℕ) (hn : 4*k+1=A*M)
    (hA : 3≤A) (hM : 3≤M) (hu : (4*k+1).Coprime b)
    (he : A*b=a+j*(4*k+1)) : PairDecomp k (a:V k) (b:V k) := by
  obtain ⟨u,hu'⟩ := (ZMod.isUnit_iff_coprime b (4*k+1)).mpr hu.symm
  have hpair := pair_mulUnit u (divisor_pair_decomposition_auto k A M hn hA hM)
  have hcast : ((A*b:ℕ):V k)=(a:V k) := by
    rw [he,Nat.cast_add,Nat.cast_mul]
    have hz : ((4*k+1:ℕ):V k)=0 := ZMod.natCast_self _
    rw [hz,mul_zero,add_zero]
  rw [one_mul,hu',←Nat.cast_mul,hcast] at hpair
  exact hpair

/-- For the literal odd/even default layers every positive folded length
of the same parity as an existing slot occurs on that same side. -/
theorem defaultEven_same_parity_onto (h : ℕ) (hh : 1≤h) (b : Bool)
    (i : Fin (2*h)) (q : ℕ) (hq : q∈Icc 1 (2*(2*h)))
    (he : q%2=(defaultEvenDiff h b i).val%2) :
    ∃ j : Fin (2*h), (defaultEvenDiff h b j).val=q := by
  have hq1 := mem_Icc.mp hq
  have hcast : (q:W h)∈positiveLengths (4*(2*h)+1) := by
    apply (mem_positiveLengths_iff _).mpr
    rw [ZMod.val_natCast_of_lt (by omega)]
    constructor <;> omega
  obtain ⟨c,j,hj⟩ := defaultEvenDiff_surj h hh _ hcast
  have hjv : (defaultEvenDiff h c j).val=q := by
    rw [hj,ZMod.val_natCast_of_lt (by omega)]
  have hbpar := defaultEvenDiff_parity h hh b i
  have hcpar := defaultEvenDiff_parity h hh c j
  rw [hjv,he,hbpar] at hcpar
  have hbc : c=b := by cases b <;> cases c <;> simp_all
  subst c
  exact ⟨j,hjv⟩

#print axioms divisor_congruent_pair
#print axioms defaultEven_same_parity_onto
end CompositePowerPairBridge
