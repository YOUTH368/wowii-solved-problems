/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
namespace CommonGridCoordinates
abbrev V (d L:ℕ) := Fin d × ZMod L

def point (d L a:ℕ) (z:ZMod (d*L)) (v:V d L) : ZMod (d*L) :=
  z+(a:ZMod (d*L))*v.1.val+(d:ZMod (d*L))*v.2.val

theorem point_injective (d L a:ℕ) (hd:0<d) (hL:0<L) (ha:d.Coprime a)
    (z:ZMod (d*L)) : Function.Injective (point d L a z) := by
  let : NeZero d := ⟨by omega⟩
  let : NeZero L := ⟨by omega⟩
  let : NeZero (d*L) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  intro x y he
  have he' : ((a*x.1.val+d*x.2.val:ℕ):ZMod (d*L))=((a*y.1.val+d*y.2.val:ℕ):ZMod (d*L)) := by
    simp only [point,add_assoc] at he
    have hh:=add_left_cancel he
    simpa only [Nat.cast_add,Nat.cast_mul] using hh
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he'
  have hdvd : d∣d*L := dvd_mul_right _ _
  have hm' := hm.of_dvd hdvd
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm'
  have hc : (a:ZMod d)*(x.1.val:ZMod d)=(a:ZMod d)*(y.1.val:ZMod d) := by
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using hcast
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha.symm
  have hi : (x.1.val:ZMod d)=(y.1.val:ZMod d) := by
    rw [←hu] at hc
    exact u.mul_right_inj.mp hc
  have hxy : x.1=y.1 := by
    apply Fin.ext
    have hh:=congrArg ZMod.val hi
    simpa [ZMod.val_natCast_of_lt x.1.isLt,ZMod.val_natCast_of_lt y.1.isLt] using hh
  have hrow : x.2=y.2 := by
    rw [hxy] at hm
    have hm'' : d*x.2.val ≡ d*y.2.val [MOD d*L] := Nat.ModEq.add_left_cancel' (a*y.1.val) hm
    have hh:=Nat.ModEq.mul_left_cancel' (by omega : d≠0) hm''
    exact ZMod.val_injective L (by
      have hc: x.2.val%L=y.2.val%L:=hh
      simpa [Nat.mod_eq_of_lt x.2.val_lt,Nat.mod_eq_of_lt y.2.val_lt] using hc)
  exact Prod.ext hxy hrow

theorem point_bijective (d L a:ℕ) (hd:0<d) (hL:0<L) (ha:d.Coprime a) (z:ZMod (d*L)) :
    Function.Bijective (point d L a z) := by
  let : NeZero L := ⟨by omega⟩
  let : NeZero (d*L) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨point_injective d L a hd hL ha z,?_⟩
  simp [Fintype.card_prod,ZMod.card]

theorem row_cast (d L:ℕ) (hL:0<L) (r:ZMod L) (b:ℕ) :
    (d:ZMod (d*L))*((r+(b:ZMod L)).val:ZMod (d*L))=
       (d:ZMod (d*L))*(r.val:ZMod (d*L))+(d*b:ℕ) := by
  let : NeZero L := ⟨by omega⟩
  have h : (r+(b:ZMod L)).val ≡ r.val+b [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp
  have hh := h.mul_left' d
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  simpa only [Nat.cast_add,Nat.cast_mul,mul_add] using hc

theorem point_vertical (d L a b:ℕ) (hL:0<L) (z:ZMod (d*L)) (i:Fin d) (r:ZMod L) :
    point d L a z (i,r+(b:ZMod L))=point d L a z (i,r)+(d*b:ℕ) := by
  unfold point
  rw [row_cast d L hL]
  ring

theorem point_horizontal (d L a:ℕ) (z:ZMod (d*L)) (i j:Fin d) (h:j.val=i.val+1) (r:ZMod L) :
    point d L a z (j,r)=point d L a z (i,r)+(a:ZMod (d*L)) := by
  simp [point,h]
  ring

theorem point_wrap (d L a:ℕ) (hL:0<L) (z:ZMod (d*L)) (i j:Fin d)
    (hi:i.val+1=d) (hj:j.val=0) (r:ZMod L) :
    point d L a z (j,r+(a:ZMod L))=point d L a z (i,r)+(a:ZMod (d*L)) := by
  rw [point_vertical d L a a hL]
  simp only [point,hj,Nat.cast_zero,mul_zero,add_zero,Nat.cast_mul]
  have he : (i.val:ZMod (d*L))+1=(d:ZMod (d*L)) := by simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun x:ℕ=>(x:ZMod (d*L))) hi
  rw [←he]
  ring

#print axioms point_bijective
#print axioms point_vertical
#print axioms point_horizontal
#print axioms point_wrap
end CommonGridCoordinates
