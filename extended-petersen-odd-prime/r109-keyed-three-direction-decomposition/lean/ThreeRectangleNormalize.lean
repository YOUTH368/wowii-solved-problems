/- SPDX-License-Identifier: MIT -/
import ThreeRectangleCoordinate
import Mathlib.Data.Nat.GCD.Basic

namespace ThreeRectangleNormalize
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem gcd_scale_unit (k : ℕ) (x : V k) (u : (V k)ˣ) :
    (4*k+1).gcd (x*(u:V k)).val=(4*k+1).gcd x.val := by
  have hu : (u:V k).val.Coprime (4*k+1) := (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact Units.isUnit u)
  rw [ZMod.val_mul,show (4*k+1).gcd (x.val*(u:V k).val%(4*k+1))=
    (4*k+1).gcd (x.val*(u:V k).val) by rw [Nat.gcd_rec (4*k+1) (x.val*(u:V k).val),Nat.gcd_comm]]
  exact Nat.Coprime.gcd_mul_right_cancel_right _ hu

theorem gcd_neg (k : ℕ) (x : V k) (hx : x≠0) :
    (4*k+1).gcd (-x).val=(4*k+1).gcd x.val := by
  let : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero x,Nat.gcd_self_sub_right (Nat.le_of_lt x.val_lt)]

theorem folded_gcd_three (k : ℕ) (_hk : 1≤k) (x : V k)
    (hg : (4*k+1).gcd x.val=3) :
    ∃ d : ℕ, 0<d ∧ 2*d<4*k+1 ∧ (4*k+1).gcd d=3 ∧
      ((d:V k)=x ∨ (d:V k)= -x) := by
  have hx : x≠0 := by
    intro h
    rw [h,ZMod.val_zero,Nat.gcd_zero_right] at hg
    omega
  have hval : 0<x.val := by
    by_contra! h
    exact hx ((ZMod.val_eq_zero _).mp (by omega))
  by_cases hfold : 2*x.val<4*k+1
  · exact ⟨x.val,hval,hfold,hg,Or.inl (ZMod.natCast_zmod_val x)⟩
  · let : NeZero x := ⟨hx⟩
    have hneg := ZMod.val_neg_of_ne_zero x
    have hlt := x.val_lt
    refine ⟨(-x).val,by omega,by omega,?_,Or.inr (ZMod.natCast_zmod_val (-x))⟩
    rwa [gcd_neg k x hx]

theorem split_three (n x : ℕ) (hg : n.gcd x=3) :
    ∃ q d : ℕ, n=3*q ∧ x=3*d ∧ q.Coprime d := by
  have hn := Nat.gcd_dvd_left n x
  have hx := Nat.gcd_dvd_right n x
  rw [hg] at hn hx
  obtain ⟨q,hq⟩:=hn
  obtain ⟨d,hd⟩:=hx
  refine ⟨q,d,hq,hd,?_⟩
  rw [hq,hd,Nat.gcd_mul_left] at hg
  exact (show q.gcd d=1 by omega)

#print axioms gcd_scale_unit
#print axioms gcd_neg
#print axioms folded_gcd_three
#print axioms split_three
end ThreeRectangleNormalize
