/- SPDX-License-Identifier: MIT -/
import GridFactorMembership
import Mathlib.Tactic.Abel
import CommonGridCoordinates
namespace GridKeyPreservation
open Finset GridLabelRect GridLabelLegality GridFactorMembership GridThreeExchange CommonGridCoordinates
variable {d L:ℕ} [NeZero L]
abbrev W (d L:ℕ) := ZMod (d*L)

def allB (K:CutSystem L) := K false false∪K true false
def allC (K:CutSystem L) := K false true∪K true true

theorem avoid_shift (A B:Finset (ZMod L)) (h:A.card+B.card<L) (x y:ZMod L) :
    ∃u:ZMod L,x-u∉A ∧ y-u∉B := by
  let U:=A.image (fun a=>x-a) ∪ B.image (fun b=>y-b)
  have hcard : U.card<L := by
    have h1:=card_image_le (s:=A) (f:=fun a=>x-a)
    have h2:=card_image_le (s:=B) (f:=fun b=>y-b)
    have h3:=card_union_le (A.image fun a=>x-a) (B.image fun b=>y-b)
    dsimp [U];omega
  have hne:U≠univ:=by intro he;rw [he,card_univ,ZMod.card] at hcard;omega
  have hu:∃u,u∉U:=by
    by_contra! h
    exact hne (eq_univ_iff_forall.mpr h)
  obtain ⟨u,hu⟩:=hu
  refine ⟨u,?_,?_⟩
  · intro he
    exact hu (mem_union_left _ (mem_image.mpr ⟨x-u,he,by abel⟩))
  · intro he
    exact hu (mem_union_right _ (mem_image.mpr ⟨y-u,he,by abel⟩))

theorem point_shift (a:ℕ) (hL:0<L) (z:W d L) (i:Fin d) (r u:ZMod L) :
    point d L a (z+(d:W d L)*u.val) (i,r)=point d L a z (i,r+u) := by
  have h:=point_vertical d L a u.val hL z i r
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  simp [point,Nat.cast_mul]
  ring

omit [NeZero L] in
theorem wrap_origin (a:ℕ) (hd:0<d) (hL:0<L) (x:W d L) :
    point d L a (x+a) (⟨d-1,by omega⟩,-(a:ZMod L))=x := by
  have h:=point_wrap d L a hL (x+a) (⟨d-1,by omega⟩:Fin d) ⟨0,hd⟩
    (by change d-1+1=d;omega) rfl (-(a:ZMod L))
  simp only [neg_add_cancel] at h
  have he:point d L a (x+a) (⟨0,hd⟩,0)=x+a:=by simp [point]
  rw [he] at h
  exact add_right_cancel h.symm

theorem wrap_retained (B C:ZMod L) (K:CutSystem L) (hd:0<d) (r:ZMod L) :
    hEdge (⟨d-1,by omega⟩:Fin d) r∈HF B C K := by
  apply HF_retained
  intro q he
  have hh:=congrArg Fin.val he
  change d-1=q.val at hh
  have := q.isLt
  omega

theorem vertical_avoid (B C:ZMod L) (K:CutSystem L) (b:Bool) (i:Fin d) (r:ZMod L)
    (hr:r∉(if b then allC K else allB K)) : vEdge b i r∈VF B C K b := by
  apply VF_retained
  intro q _ hm
  apply hr
  cases b <;> cases hp:parity q <;> simp [hp,allB,allC] at hm ⊢ <;> tauto

/-- Arbitrary horizontal mark chooses the wrap boundary; a common row
translation avoids all switched vertical origins. -/
theorem key_labels (a b c:ℕ) (hd:3≤d) (hL:0<L) (ha:d.Coprime a) (K:CutSystem L)
    (hbudget:(allB K).card+(allC K).card<L) (x y w:W d L) :
    ∃ z:W d L,∃ e0 e1 e2:E d L,
      e0.1=0∧e1.1=1∧e2.1=2 ∧
      e0∈HF (b:ZMod L) (c:ZMod L) K∧e1∈BF (b:ZMod L) (c:ZMod L) K∧e2∈CF (b:ZMod L) (c:ZMod L) K∧
      point d L a z e0.2=x∧point d L a z e1.2=y∧point d L a z e2.2=w := by
  let z0:W d L:=x+a
  obtain ⟨y0,hy⟩:=(point_bijective d L a (by omega) hL ha z0).2 y
  obtain ⟨w0,hw⟩:=(point_bijective d L a (by omega) hL ha z0).2 w
  obtain ⟨u,huB,huC⟩:=avoid_shift (allB K) (allC K) hbudget y0.2 w0.2
  let z:=z0+(d:W d L)*u.val
  let e0:E d L:=hEdge ⟨d-1,by omega⟩ (-(a:ZMod L)-u)
  let e1:E d L:=vEdge false y0.1 (y0.2-u)
  let e2:E d L:=vEdge true w0.1 (w0.2-u)
  refine ⟨z,e0,e1,e2,rfl,by rfl,by rfl,wrap_retained _ _ K (by omega) _,?_,?_,?_,?_,?_⟩
  · exact vertical_avoid _ _ K false y0.1 (y0.2-u) huB
  · exact vertical_avoid _ _ K true w0.1 (w0.2-u) huC
  · change point d L a z (⟨d-1,by omega⟩,-(a:ZMod L)-u)=x
    rw [point_shift a hL z0,sub_add_cancel]
    exact wrap_origin a (by omega) hL x
  · change point d L a z (y0.1,y0.2-u)=y
    rw [point_shift a hL z0,sub_add_cancel]
    exact hy
  · change point d L a z (w0.1,w0.2-u)=w
    rw [point_shift a hL z0,sub_add_cancel]
    exact hw

#print axioms avoid_shift
#print axioms point_shift
#print axioms key_labels
end GridKeyPreservation
