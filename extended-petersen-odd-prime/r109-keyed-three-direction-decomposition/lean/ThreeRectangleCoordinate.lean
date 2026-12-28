/- SPDX-License-Identifier: MIT -/
import ThreeRectangleTranslation
import Mathlib.Tactic.Ring

namespace ThreeRectangleCoordinate
/-- Find the column of the larger folded direction in the smaller direction's
three-row coordinate system; it cannot be a boundary column (0 or -1). -/
theorem column_exists (q b c : ℕ) (hq : 0<q) (hb : 0<b) (hc : 0<c)
    (hbc : c<b) (hfold : 2*b<q) (hcop : q.Coprime c) :
    ∃ j : ℕ, 0<j ∧ j+1<q ∧ c*j≡b [MOD q] := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime c q).mpr hcop.symm
  let v : ZMod q := (b:ZMod q)*(↑u⁻¹:ZMod q)
  let j := v.val
  have hj : j<q := v.val_lt
  have hcast : (c:ZMod q)*(j:ZMod q)=b := by
    rw [ZMod.natCast_zmod_val]
    change (c:ZMod q)*((b:ZMod q)*(↑u⁻¹:ZMod q))=(b:ZMod q)
    rw [←hu]
    calc
      (↑u:ZMod q)*((b:ZMod q)*(↑u⁻¹:ZMod q))=(b:ZMod q)*((↑u:ZMod q)*(↑u⁻¹:ZMod q)) := by ring
      _=b := by rw [Units.mul_inv,mul_one]
  have hj0 : 0<j := by
    by_contra! hh
    have he : j=0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hcast
    have h := congrArg ZMod.val hcast
    rw [ZMod.val_zero,ZMod.val_natCast_of_lt (show b<q by omega)] at h
    omega
  have hj1 : j+1<q := by
    by_contra! hh
    have he : j+1=q := by omega
    have hz : (j:ZMod q)+1=0 := by
      rw [←Nat.cast_one,←Nat.cast_add,he,ZMod.natCast_self]
    have he' : ((b+c:ℕ):ZMod q)=0 := by
      calc
        ((b+c:ℕ):ZMod q)=(c:ZMod q)*(j:ZMod q)+c := by rw [Nat.cast_add,hcast]
        _=(c:ZMod q)*((j:ZMod q)+1) := by ring
        _=0 := by rw [hz,mul_zero]
    have hv := congrArg ZMod.val he'
    rw [ZMod.val_natCast_of_lt (show b+c<q by omega),ZMod.val_zero] at hv
    omega
  exact ⟨j,hj0,hj1,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul] using hcast)⟩

theorem column_actual (k q b c : ℕ) (hn : 4*k+1=3*q) (hb : 0<b) (hc : 0<c)
    (hbc : c<b) (hfold : 2*b<q) (hcop : q.Coprime c) :
    ∃ j : ℕ, 0<j ∧ j+1<q ∧
      ((3*c:ℕ):ZMod (4*k+1))*(j:ZMod (4*k+1))=((3*b:ℕ):ZMod (4*k+1)) := by
  obtain ⟨j,hj,hjq,hm⟩:=column_exists q b c (by omega) hb hc hbc hfold hcop
  refine ⟨j,hj,hjq,?_⟩
  have hh := hm.mul_left' 3
  rw [←hn] at hh
  have h : (((3*(c*j)):ℕ):ZMod (4*k+1))=((3*b:ℕ):ZMod (4*k+1)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  simpa only [Nat.cast_mul,mul_assoc] using h

#print axioms column_exists
#print axioms column_actual
end ThreeRectangleCoordinate
