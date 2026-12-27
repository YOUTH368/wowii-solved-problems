/- SPDX-License-Identifier: MIT -/
import CompositeOddTwistActual
import CompositeBaseToFull
import CompositeOddDivisorPair
import CompositeGeneralTwistPair

namespace CompositeOddGeneralTwistPair
open EPGOrbit CompositeOddPairPrimitives CompositeTwistBase CompositeTwistBaseCover
open CompositeOddTwistActual CompositeBaseToFull CompositeFullRowExpansion CompositeOddTwistTransport
open CompositeOddDivisorPair Finset

/-- General explicit nonparallel twist construction for the normalized
direction a=(R+1)d, with R positive even and a positive folded.
The two inverses in the column modulus are nontrivial. -/
theorem general_twist_pair (k R m d t : ℕ) [NeZero m]
    (hn : k+1=(R+1)*m) (hR : R%2=0) (hR0 : 0 < R)
    (hm : 3 ≤ m) (hd : 2 ≤ d) (hdm : 2*d < m) (hcop : m.Coprime d)
    (ht : 2 ≤ t) (htm : t+1 < m) (hmod : d*t≡1 [MOD m]) :
    PairDecomp k (((R+1)*d:ℕ):CompositeOddPairPrimitives.V k) 1 := by
  have hcast : ((d*t:ℕ):ZMod m)=((1:ℕ):ZMod m) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hcast
  obtain ⟨ht1,htn1,htself,hno⟩ := CompositeGeneralTwistPair.base_noOpposite_of_inverse m t d hm ht htm hcast
  obtain ⟨C,D,hC,hD,hEC,hED⟩ := base_switched_cycles m t d ht htm hd (by omega) hcast
  obtain ⟨hOC,hOD⟩ := base_origin_index hm (t:ZMod m) hno ht1 C D hC hD hEC hED
  have hbig : 2*((R+1)*d) < k+1 := by
    rw [hn]
    calc
      _=(R+1)*(2*d) := by ring
      _ < (R+1)*m := Nat.mul_lt_mul_of_pos_left hdm (by omega)
  have hsmall : 0 < (R+1)*d := Nat.mul_pos (by omega) (by omega)
  have hval : ((((R+1)*d:ℕ):CompositeOddPairPrimitives.V k)).val=(R+1)*d := ZMod.val_natCast_of_lt (by omega)
  have hk : 2 ≤ k := by omega
  have hval1 : (1:CompositeOddPairPrimitives.V k).val=1 := ZMod.val_one'' (by omega)
  have hpos : ({(((R+1)*d:ℕ):CompositeOddPairPrimitives.V k),1}:Finset (CompositeOddPairPrimitives.V k))⊆positiveLengths (k+1) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · apply (mem_positiveLengths_iff _).mpr
      rw [hval]
      omega
    · have hx' := mem_singleton.mp hx
      subst x
      apply (mem_positiveLengths_iff _).mpr
      rw [hval1]
      omega
  have hne : (((R+1)*d:ℕ):CompositeOddPairPrimitives.V k) ≠ 1 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [hval,hval1] at hv
    have hb : 2 ≤ (R+1)*d := Nat.le_trans hd (by simpa using Nat.mul_le_mul_right d (by omega : 1 ≤ R+1))
    omega
  exact pair_from_full_lists k R m d t hk hn hcop (by omega) hmod hpos hne
    (base_to_full_lists m R hm hR hR0 (t:ZMod m) ht1 htn1 htself C D hC hD hEC hED hOC hOD)

#print axioms general_twist_pair
end CompositeOddGeneralTwistPair
