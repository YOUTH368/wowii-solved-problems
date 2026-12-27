/- SPDX-License-Identifier: MIT -/
import CompositeTwistActual
import CompositeBaseToFull
import CompositeDivisorPair

namespace CompositeGeneralTwistPair
open EPGOrbit CompositeUnitNormalize CompositeTwistBase CompositeTwistBaseCover
open CompositeTwistActual CompositeBaseToFull CompositeFullRowExpansion CompositeTwistTransport
open CompositeDivisorPair Finset

theorem twist_two_ne_zero (m : ℕ) [NeZero m] (hm : 3 ≤ m) : (2:ZMod m) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have hc : (2:ZMod m)=((2:ℕ):ZMod m) := by norm_num
  rw [hc,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
  omega

theorem base_noOpposite_of_inverse (m t d : ℕ) [NeZero m] (hm : 3 ≤ m)
    (ht : 2 ≤ t) (htm : t+1 < m) (hinv : (d:ZMod m)*(t:ZMod m)=1) :
    (t:ZMod m) ≠ 1  ∧  (t:ZMod m) ≠ -1  ∧  (t:ZMod m) ≠ -(t:ZMod m)  ∧ 
      NoOpposite ({(t:ZMod m),1}:Finset (ZMod m)) := by
  have ht1 : (t:ZMod m) ≠ 1 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_one'' (by omega)] at hv
    omega
  have htn1 : (t:ZMod m) ≠ -1 := by
    intro he
    have hh : ((t+1:ℕ):ZMod m)=0 := by rw [Nat.cast_add,Nat.cast_one,he,neg_add_cancel]
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt htm,ZMod.val_zero] at hv
    omega
  have htt : (t:ZMod m) ≠ -(t:ZMod m) := by
    intro he
    have hsum : (t:ZMod m)+(t:ZMod m)=0 := by linear_combination he
    have hz : (d:ZMod m)*((t:ZMod m)+(t:ZMod m))=0 := by rw [hsum,mul_zero]
    rw [mul_add,hinv,one_add_one_eq_two] at hz
    exact twist_two_ne_zero m hm hz
  have h1n : (1:ZMod m) ≠ -1 := by
    intro he
    have hz : (2:ZMod m)=0 := by linear_combination he
    exact twist_two_ne_zero m hm hz
  refine ⟨ht1,htn1,htt,?_⟩
  intro z hz hn'
  rcases mem_insert.mp hz with rfl|hz
  · rcases mem_insert.mp hn' with he|he
    · exact htt he.symm
    · have he' := mem_singleton.mp he
      exact htn1 (by linear_combination -he')
  · have he := mem_singleton.mp hz
    subst z
    rcases mem_insert.mp hn' with he|he
    · exact htn1 he.symm
    · exact h1n (mem_singleton.mp he).symm

/-- General explicit nonparallel twist construction for the normalized
direction a=(R+1)d, with R positive even and a positive folded.
The two inverses in the column modulus are nontrivial. -/
theorem general_twist_pair (k R m d t : ℕ) [NeZero m]
    (hn : 4*k+1=(R+1)*m) (hR : R%2=0) (hR0 : 0 < R)
    (hm : 3 ≤ m) (hd : 2 ≤ d) (hdm : 2*d < m) (hcop : m.Coprime d)
    (ht : 2 ≤ t) (htm : t+1 < m) (hmod : d*t≡1 [MOD m]) :
    PairDecomp k (((R+1)*d:ℕ):CompositeUnitNormalize.V k) 1 := by
  have hcast : ((d*t:ℕ):ZMod m)=((1:ℕ):ZMod m) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hcast
  obtain ⟨ht1,htn1,htself,hno⟩ := base_noOpposite_of_inverse m t d hm ht htm hcast
  obtain ⟨C,D,hC,hD,hEC,hED⟩ := base_switched_cycles m t d ht htm hd (by omega) hcast
  obtain ⟨hOC,hOD⟩ := base_origin_index hm (t:ZMod m) hno ht1 C D hC hD hEC hED
  have hbig : 2*((R+1)*d) < 4*k+1 := by
    rw [hn]
    calc
      _=(R+1)*(2*d) := by ring
      _ < (R+1)*m := Nat.mul_lt_mul_of_pos_left hdm (by omega)
  have hsmall : 0 < (R+1)*d := Nat.mul_pos (by omega) (by omega)
  have hval : ((((R+1)*d:ℕ):CompositeUnitNormalize.V k)).val=(R+1)*d := ZMod.val_natCast_of_lt (by omega)
  have hk : 0 < k := by omega
  have hval1 : (1:CompositeUnitNormalize.V k).val=1 := ZMod.val_one'' (by omega)
  have hpos : ({(((R+1)*d:ℕ):CompositeUnitNormalize.V k),1}:Finset (CompositeUnitNormalize.V k))⊆positiveLengths (4*k+1) := by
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
  have hne : (((R+1)*d:ℕ):CompositeUnitNormalize.V k) ≠ 1 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [hval,hval1] at hv
    have hb : 2 ≤ (R+1)*d := Nat.le_trans hd (by simpa using Nat.mul_le_mul_right d (by omega : 1 ≤ R+1))
    omega
  exact pair_from_full_lists k R m d t hk hn hcop (by omega) hmod hpos hne
    (base_to_full_lists m R hm hR hR0 (t:ZMod m) ht1 htn1 htself C D hC hD hEC hED hOC hOD)

#print axioms twist_two_ne_zero
#print axioms base_noOpposite_of_inverse
#print axioms general_twist_pair
end CompositeGeneralTwistPair
