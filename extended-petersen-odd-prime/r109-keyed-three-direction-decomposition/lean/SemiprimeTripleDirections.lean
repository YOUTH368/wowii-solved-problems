/- SPDX-License-Identifier: MIT -/
import SemiprimeTripleBuckets

namespace SemiprimeTripleDirections
open Finset SemiprimeTripleBuckets

theorem gcd_three (k q a : ℕ) (hq : q.Prime) (hn : 4*k+1=3*q)
    (ha : a∈Icc 1 (2*k)) (h3 : 3∣a) :
    Nat.gcd (4*k+1) a=3 := by
  obtain ⟨d,hd⟩ := h3
  have ha' := mem_Icc.mp ha
  have hdpos : 0<d := by omega
  have hdl : d<q := by omega
  have hnd : ¬q∣d := fun h => (not_le_of_gt hdl) (Nat.le_of_dvd hdpos h)
  rw [hn,hd,Nat.gcd_mul_left,(hq.coprime_iff_not_dvd.mpr hnd).gcd_eq_one,Nat.mul_one]

theorem true_unit (k q a : ℕ) (hq : q.Prime) (hn : 4*k+1=3*q)
    (h3 : ¬3∣a) (hq' : ¬q∣a) : (4*k+1).Coprime a := by
  rw [hn]
  exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).mul_left
    (hq.coprime_iff_not_dvd.mpr hq')

theorem threes_others_coprime (k q a b : ℕ) (hq : q.Prime) (hn : 4*k+1=3*q)
    (ha : a∈Icc 1 (2*k)) (h3 : 3∣a) (hb : ¬3∣b) :
    (4*k+1).Coprime (Nat.gcd a b) := by
  rw [Nat.coprime_iff_gcd_eq_one,←Nat.gcd_assoc,gcd_three k q a hq hn ha h3]
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hb |>.gcd_eq_one

#print axioms gcd_three
#print axioms true_unit
#print axioms threes_others_coprime
end SemiprimeTripleDirections
