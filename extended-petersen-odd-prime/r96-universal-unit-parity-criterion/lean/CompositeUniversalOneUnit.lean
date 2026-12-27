/- SPDX-License-Identifier: MIT -/
import CompositeGeneralTwistPair
import CompositeTwistedCoordinates
import CompositeDivisorPair

namespace CompositeUniversalOneUnit
open CompositeUnitNormalize CompositeGeneralTwistPair CompositeTwistedCoordinates
open CompositeDivisorPair

/-- A nonunit folded direction factors into an odd row count ≥3 and a
coprime column direction, still folded after dividing the row count. -/
theorem folded_gcd_parameters (k x : ℕ) (hx : 0 < x) (hfold : x ≤ 2*k)
    (hnu : ¬(4*k+1).Coprime x) :
    ∃ A m d : ℕ, 3 ≤ A  ∧  A%2=1  ∧  3 ≤ m  ∧  0 < d  ∧  2*d < m  ∧ 
      4*k+1=A*m  ∧  x=A*d  ∧  m.Coprime d := by
  let n := 4*k+1
  let A := n.gcd x
  let m := n/A
  let d := x/A
  have hA0 : 0 < A := Nat.gcd_pos_of_pos_left x (by dsimp [n]; omega)
  have hA1 : A ≠ 1 := hnu
  have hn : 4*k+1=A*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n x)).symm
  have he : x=A*d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n x)).symm
  have hmod := congrArg (fun z : ℕ => z%2) hn
  change (4*k+1)%2=(A*m)%2 at hmod
  rw [Nat.mul_mod,show (4*k+1)%2=1 by omega] at hmod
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
      _ < 4*k+1 := by omega
      _=A*m := hn)
  exact ⟨A,m,d,by omega,hAo,by omega,hd0,hdm,hn,he,Nat.coprime_div_gcd_div_gcd hA0⟩

/-- A nontrivial folded coprime column direction has nonparallel
inverse: its canonical inverse is neither 0, 1 nor m−1. -/
theorem folded_inverse_nonparallel (m d : ℕ) (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hfold : 2*d < m) (hcop : m.Coprime d) :
    ∃ t : ℕ, 2 ≤ t  ∧  t+1 < m  ∧  d*t≡1 [MOD m] := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨u,hmod,_⟩ := twist_inverse m d (by omega) hcop
  let t := u.val
  have ht : t < m := u.isLt
  have hdlt : d < m := by omega
  have hcast : (d:ZMod m)*(t:ZMod m)=1 := by
    have h : ((d*t:ℕ):ZMod m)=((1:ℕ):ZMod m) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa only [Nat.cast_mul,Nat.cast_one] using h
  have h1 : (1:ZMod m).val=1 := ZMod.val_one'' (by omega)
  have ht0 : t ≠ 0 := by
    intro he
    rw [he,Nat.cast_zero,mul_zero] at hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_zero,h1] at hv
    omega
  have ht1 : t ≠ 1 := by
    intro he
    rw [he,Nat.cast_one,mul_one] at hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hdlt,h1] at hv
    omega
  have htn : t+1 < m := by
    by_contra! h
    have he : t+1=m := by omega
    have hzero : (t:ZMod m)+1=0 := by
      rw [←Nat.cast_one,←Nat.cast_add,he,ZMod.natCast_self]
    have hh := congrArg (fun z : ZMod m => (d:ZMod m)*z) hzero
    change (d:ZMod m)*((t:ZMod m)+1)=(d:ZMod m)*0 at hh
    rw [mul_add,hcast,mul_one,mul_zero,add_comm] at hh
    have hh' : ((d+1:ℕ):ZMod m)=0 := by simpa only [Nat.cast_add,Nat.cast_one] using hh
    have hv := congrArg ZMod.val hh'
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
    omega
  exact ⟨t,by omega,htn,hmod⟩

/-- Actual normalized one-unit pair for every positive folded nonunit
direction, in all moduli n=4k+1. -/
theorem folded_nonunit_pair (k x : ℕ) (hx : 0 < x) (hfold : x ≤ 2*k)
    (hnu : ¬(4*k+1).Coprime x) : PairDecomp k (x:V k) 1 := by
  obtain ⟨A,m,d,hA,hAo,hm,hd,hdm,hn,he,hcop⟩ := folded_gcd_parameters k x hx hfold hnu
  by_cases h1 : d=1
  · rw [h1,mul_one] at he
    rw [he]
    exact divisor_pair_decomposition_auto k A m hn hA hm
  · let R := A-1
    have hR : R%2=0 := by dsimp [R]; omega
    have hR0 : 0 < R := by dsimp [R]; omega
    have hRA : R+1=A := by dsimp [R]; omega
    have hn' : 4*k+1=(R+1)*m := by rw [hRA,hn]
    let : NeZero m := ⟨by omega⟩
    obtain ⟨t,ht,htm,hmod⟩ := folded_inverse_nonparallel m d hm (by omega) hdm hcop
    have hp := general_twist_pair k R m d t hn' hR hR0 hm (by omega) hdm hcop ht htm hmod
    rw [hRA,←he] at hp
    exact hp

/-- Normalization by sign covers every nonzero nonunit residue. -/
theorem universal_normalized_nonunit (k : ℕ) : NormalizedNonunitAt k := by
  intro a ha hnu
  have hv0 : 0 < a.val := by
    by_contra! h
    exact ha ((ZMod.val_eq_zero _).mp (by omega))
  have hv := a.val_lt
  have hnc : ¬(4*k+1).Coprime a.val := by
    intro hc
    exact hnu (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_iff_coprime a.val (4*k+1)).mpr hc.symm)
  by_cases hfold : a.val ≤ 2*k
  · simpa only [ZMod.natCast_zmod_val] using folded_nonunit_pair k a.val hv0 hfold hnc
  · let : NeZero a := ⟨ha⟩
    have hnval : (-a).val=4*k+1-a.val := ZMod.val_neg_of_ne_zero a
    have hneg : ¬IsUnit (-a) := by simpa only [IsUnit.neg_iff] using hnu
    have hnc' : ¬(4*k+1).Coprime (-a).val := by
      intro hc
      exact hneg (by simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime (-a).val (4*k+1)).mpr hc.symm)
    apply pair_neg_left
    simpa only [ZMod.natCast_zmod_val] using
      folded_nonunit_pair k (-a).val (by omega) (by omega) hnc'

/-- The classical one-unit Hamilton pair property, fully constructive
and formally verified in this cyclic representation. No external BFM
assumption remains. -/
theorem universal_one_unit (k : ℕ) (_hk : 0 < k) : OneUnitAt k :=
  one_unit_from_normalized (universal_normalized_nonunit k)

#print axioms folded_gcd_parameters
#print axioms folded_inverse_nonparallel
#print axioms folded_nonunit_pair
#print axioms universal_normalized_nonunit
#print axioms universal_one_unit
end CompositeUniversalOneUnit
