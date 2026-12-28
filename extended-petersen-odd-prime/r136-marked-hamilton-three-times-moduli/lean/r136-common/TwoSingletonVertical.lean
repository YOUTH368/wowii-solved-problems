/- SPDX-License-Identifier: MIT -/
import VerticalActualLift
import TwoCutOrder
namespace TwoSingletonVertical
open Finset Relation GridLabelRect GridFactorMembership GridLabelLegality VerticalActualLift VerticalGrid
variable {L d:ℕ} [NeZero L]

def affine (x:ZMod L) (u:(ZMod L)ˣ) : Equiv.Perm (ZMod L) where
  toFun r:=x+(u:ZMod L)*r
  invFun r:=(↑u⁻¹:ZMod L)*(r-x)
  left_inv r:=by dsimp;rw [add_sub_cancel_left,←mul_assoc,Units.inv_mul,one_mul]
  right_inv r:=by dsimp;rw [←mul_assoc,Units.mul_inv,one_mul,add_sub_cancel]

theorem connected (h B C:ZMod L) (K:CutSystem L) (b:Bool) (u:(ZMod L)ˣ)
    (hu:(u:ZMod L)=step B C b) (s0 s1:ZMod L) (hne:s0≠s1)
    (hK:∀p,K p b={if p then s1 else s0}) (hd:3≤d) (ho:d%2=1) :
    ∀x y:GridLabelRect.V d L,EqvGen (Rel h B C (VF B C K b)) x y := by
  let f:=affine s0 u
  let r:ℕ:=(f.symm s1).val
  have hrL:r<L:=ZMod.val_lt _
  have hr:0<r:=by
    by_contra! hh
    have he:r=0:=by omega
    have hrz:(r:ZMod L)=f.symm s1:=ZMod.natCast_zmod_val _
    rw [he,Nat.cast_zero] at hrz
    have hh:=congrArg f hrz
    apply hne
    simpa [f,affine] using hh
  let D:=TwoCutOrder.cuts L r hr hrL
  apply vertical_actual_connected h B C K b D f _ _ hd ho
  · intro x
    change s0+(u:ZMod L)*(x+1)=s0+(u:ZMod L)*x+step B C b
    rw [←hu]
    ring
  · intro p
    rw [hK]
    cases p
    · simp [pCuts,D,TwoCutOrder.cuts,C0,f,affine]
    · have hrz:(r:ZMod L)=f.symm s1:=ZMod.natCast_zmod_val _
      have he:f (r:ZMod L)=s1:=by rw [hrz,f.apply_symm_apply]
      simp [pCuts,D,TwoCutOrder.cuts,C1,he]

#print axioms connected
end TwoSingletonVertical
