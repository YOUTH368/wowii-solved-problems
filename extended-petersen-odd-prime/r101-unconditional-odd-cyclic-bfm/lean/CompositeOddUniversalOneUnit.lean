/- SPDX-License-Identifier: MIT -/
import CompositeOddGeneralTwistPair
import CompositeUniversalOneUnit

namespace CompositeOddUniversalOneUnit
open CompositeOddPairPrimitives CompositeOddGeneralTwistPair CompositeTwistedCoordinates
open CompositeOddDivisorPair

/-- A nonunit folded direction factors into an odd row count ≥3 and a
coprime column direction, still folded after dividing the row count. -/
theorem folded_gcd_parameters (k x : ℕ) (hodd : (k+1)%2=1) (hx : 0 < x) (hfold : 2*x < k+1)
    (hnu : ¬(k+1).Coprime x) :
    ∃ A m d : ℕ, 3 ≤ A  ∧  A%2=1  ∧  3 ≤ m  ∧  0 < d  ∧  2*d < m  ∧ 
      k+1=A*m  ∧  x=A*d  ∧  m.Coprime d := by
  let n := k+1
  let A := n.gcd x
  let m := n/A
  let d := x/A
  have hA0 : 0 < A := Nat.gcd_pos_of_pos_left x (by dsimp [n]; omega)
  have hA1 : A ≠ 1 := hnu
  have hn : k+1=A*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n x)).symm
  have he : x=A*d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n x)).symm
  have hmod := congrArg (fun z : ℕ => z%2) hn
  change (k+1)%2=(A*m)%2 at hmod
  rw [Nat.mul_mod,hodd] at hmod
  have hAo : A%2=1 := by
    by_contra h
    have hz : A%2=0 := by omega
    rw [hz,zero_mul,Nat.zero_mod] at hmod
    omega
  have hd0 : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at he
    omega
  have hdm : 2*d < m := (Nat.mul_lt_mul_left hA0).mp (by
    calc
      A*(2*d)=2*(A*d) := by ring
      _=2*x := by rw [←he]
      _ < k+1 := by omega
      _=A*m := hn)
  exact ⟨A,m,d,by omega,hAo,by omega,hd0,hdm,hn,he,Nat.coprime_div_gcd_div_gcd hA0⟩

/-- Actual normalized one-unit pair for every positive folded nonunit
direction, in all moduli n=4k+1. -/
theorem folded_nonunit_pair (k x : ℕ) (hodd : (k+1)%2=1) (hx : 0 < x) (hfold : 2*x < k+1)
    (hnu : ¬(k+1).Coprime x) : PairDecomp k (x:CompositeOddPairPrimitives.V k) 1 := by
  obtain ⟨A,m,d,hA,hAo,hm,hd,hdm,hn,he,hcop⟩ := folded_gcd_parameters k x hodd hx hfold hnu
  by_cases h1 : d=1
  · rw [h1,mul_one] at he
    rw [he]
    exact divisor_pair_decomposition k A m hn hA hm hAo
  · let R := A-1
    have hR : R%2=0 := by dsimp [R]; omega
    have hR0 : 0 < R := by dsimp [R]; omega
    have hRA : R+1=A := by dsimp [R]; omega
    have hn' : k+1=(R+1)*m := by rw [hRA,hn]
    let : NeZero m := ⟨by omega⟩
    obtain ⟨t,ht,htm,hmod⟩ := CompositeUniversalOneUnit.folded_inverse_nonparallel m d hm (by omega) hdm hcop
    have hp := general_twist_pair k R m d t hn' hR hR0 hm (by omega) hdm hcop ht htm hmod
    rw [hRA,←he] at hp
    exact hp

/-- Normalization by sign covers every nonzero nonunit residue. -/
theorem universal_normalized_nonunit (k : ℕ) (hodd : (k+1)%2=1) : NormalizedNonunitAt k := by
  intro a ha hnu
  have hv0 : 0 < a.val := by
    by_contra! h
    exact ha ((ZMod.val_eq_zero _).mp (by omega))
  have hv := a.val_lt
  have hnc : ¬(k+1).Coprime a.val := by
    intro hc
    exact hnu (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime a.val (k+1)).mpr hc.symm)
  by_cases hfold : 2*a.val < k+1
  · simpa only [ZMod.natCast_zmod_val] using folded_nonunit_pair k a.val hodd hv0 hfold hnc
  · let : NeZero a := ⟨ha⟩
    have hnval : (-a).val=k+1-a.val := ZMod.val_neg_of_ne_zero a
    have hneg : ¬IsUnit (-a) := by simpa only [IsUnit.neg_iff] using hnu
    have hnc' : ¬(k+1).Coprime (-a).val := by
      intro hc
      exact hneg (by simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime (-a).val (k+1)).mpr hc.symm)
    apply pair_neg_left
    simpa only [ZMod.natCast_zmod_val] using
      folded_nonunit_pair k (-a).val hodd (by omega) (by omega) hnc'

/-- The classical one-unit Hamilton pair property, fully constructive
and formally verified in this cyclic representation. No external BFM
assumption remains. -/
theorem odd_one_unit (k : ℕ) (_hk : 2 ≤ k) (hodd : (k+1)%2=1) : OneUnitAt k :=
  one_unit_from_normalized (universal_normalized_nonunit k hodd)

#print axioms folded_gcd_parameters
#print axioms folded_nonunit_pair
#print axioms universal_normalized_nonunit
#print axioms odd_one_unit
end CompositeOddUniversalOneUnit
