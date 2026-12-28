/- SPDX-License-Identifier: MIT -/
import VerticalActualLift
import ZeroShiftCutSystem
import TwoCutOrder
namespace ZeroShiftVerticals
open Finset Relation GridLabelRect GridFactorMembership GridThreeExchange
open VerticalActualLift VerticalGrid
variable {d L l t:ℕ} [NeZero L] [NeZero l]

omit [NeZero L] in
theorem bCuts_exact (h:L=2*l+3) (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (p:Bool) :
    ZeroShiftCutSystem.cuts L t p false=
      (pCuts (ZeroShiftBCuts.cuts (t:=t) h) p).image (Equiv.refl (ZMod L)) := by
  ext x
  rw [show (pCuts (ZeroShiftBCuts.cuts (t:=t) h) p).image (Equiv.refl (ZMod L))=pCuts (ZeroShiftBCuts.cuts (t:=t) h) p by exact image_id]
  constructor
  · intro hx
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hx
    have hh:r∈ZeroShiftRowPath.BCut L t∧ZeroShiftRowPath.label t r=(if p then 1 else 0):=by
      simpa [ZeroShiftCutSystem.natCuts] using hr
    obtain ⟨i,hi⟩:=ZeroShiftBCuts.bList_surj h ht hL hh.1
    have hpi:=ZeroShiftBCuts.bList_label h ht ho i
    rw [hi,hh.2] at hpi
    have hj:i.val/2<l:=by have:=i.isLt;omega
    let j:ZMod l:= (i.val/2:ℕ)
    have hjval:j.val=i.val/2:=ZMod.val_natCast_of_lt hj
    cases p
    · have hidx:SortedCutOrder.evenIndex j=i:=Fin.ext (by change 2*j.val=i.val;rw [hjval];simp at hpi;omega)
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      change ((ZeroShiftBCuts.bList L l t h (SortedCutOrder.evenIndex j)).val:ZMod L)=r
      rw [hidx,hi]
    · have hidx:SortedCutOrder.oddIndex j=i:=Fin.ext (by change 2*j.val+1=i.val;rw [hjval];simp at hpi;omega)
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      change ((ZeroShiftBCuts.bList L l t h (SortedCutOrder.oddIndex j)).val:ZMod L)=r
      rw [hidx,hi]
  · intro hx
    cases p
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hx
      let r:ℕ:=(ZeroShiftBCuts.bList L l t h (SortedCutOrder.evenIndex j)).val
      refine mem_image.mpr ⟨r,?_,rfl⟩
      have hmem:=ZeroShiftBCuts.bList_mem h ht hL (SortedCutOrder.evenIndex j)
      have hpar:=ZeroShiftBCuts.bList_label h ht ho (SortedCutOrder.evenIndex j)
      change ZeroShiftRowPath.label t r=(2*j.val)%2 at hpar
      simp [ZeroShiftCutSystem.natCuts,r,hmem,hpar]
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hx
      let r:ℕ:=(ZeroShiftBCuts.bList L l t h (SortedCutOrder.oddIndex j)).val
      refine mem_image.mpr ⟨r,?_,rfl⟩
      have hmem:=ZeroShiftBCuts.bList_mem h ht hL (SortedCutOrder.oddIndex j)
      have hpar:=ZeroShiftBCuts.bList_label h ht ho (SortedCutOrder.oddIndex j)
      change ZeroShiftRowPath.label t r=(2*j.val+1)%2 at hpar
      simp [ZeroShiftCutSystem.natCuts,r,hmem,hpar]

theorem B_connected (h:L=2*l+3) (ht:3≤t) (hL:t+1<L) (ho:t%2=1)
    (hd:3≤d) (hdo:d%2=1) (x y:GridLabelRect.V d L) :
    EqvGen (Rel (0:ZMod L) 1 (t:ZMod L) (BF 1 (t:ZMod L) (ZeroShiftCutSystem.cuts L t))) x y :=
  vertical_actual_connected 0 1 t _ false (ZeroShiftBCuts.cuts (t:=t) h) (Equiv.refl _)
    (by intro r; rfl) (bCuts_exact h ht hL ho) hd hdo x y

def scale (u:(ZMod L)ˣ) : Equiv.Perm (ZMod L) where
  toFun r := (u:ZMod L)*r
  invFun r := (↑u⁻¹:ZMod L)*r
  left_inv r := by dsimp; rw [←mul_assoc,Units.inv_mul,one_mul]
  right_inv r := by dsimp; rw [←mul_assoc,Units.mul_inv,one_mul]

omit [NeZero L] in
theorem cCuts_exact (u:(ZMod L)ˣ) (_hu:(u:ZMod L)=t) (r:ℕ) (hr:0<r) (hrL:r<L)
    (hinv:(u:ZMod L)*(r:ZMod L)=1) (p:Bool) :
    ZeroShiftCutSystem.cuts L t p true=(pCuts (TwoCutOrder.cuts L r hr hrL) p).image (scale u) := by
  ext x
  cases p
  · simp [ZeroShiftCutSystem.cuts,ZeroShiftCutSystem.natCuts,pCuts,C0,TwoCutOrder.cuts,scale]
  · simp [ZeroShiftCutSystem.cuts,ZeroShiftCutSystem.natCuts,pCuts,C1,TwoCutOrder.cuts,scale,hinv]

theorem C_connected (u:(ZMod L)ˣ) (hu:(u:ZMod L)=t) (hL:1<L)
    (hd:3≤d) (hdo:d%2=1) (x y:GridLabelRect.V d L) :
    EqvGen (Rel (0:ZMod L) 1 (t:ZMod L) (CF 1 (t:ZMod L) (ZeroShiftCutSystem.cuts L t))) x y := by
  let r:=((↑u⁻¹:ZMod L)).val
  have hrL:r<L:=ZMod.val_lt _
  have hmul:(u:ZMod L)*(r:ZMod L)=1:=by simp [r]
  have hr:0<r:=by
    by_contra! hn
    have he:r=0:=by omega
    rw [he,Nat.cast_zero,mul_zero] at hmul
    have hh:=congrArg ZMod.val hmul
    rw [ZMod.val_zero,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hL] at hh
    omega
  apply vertical_actual_connected 0 1 t _ true (TwoCutOrder.cuts L r hr hrL) (scale u) _ _
    hd hdo x y
  · intro x
    simp [scale,mul_add,hu,step]
  · exact cCuts_exact u hu r hr hrL hmul

#print axioms bCuts_exact
#print axioms B_connected
#print axioms cCuts_exact
#print axioms C_connected
end ZeroShiftVerticals
