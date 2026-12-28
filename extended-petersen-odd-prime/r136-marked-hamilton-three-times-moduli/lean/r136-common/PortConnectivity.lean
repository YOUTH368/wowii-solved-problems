/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
namespace PortConnectivity
open Relation

variable {V P : Type*}

/-- A connectivity certificate on contracted ports lifts when every original
vertex is joined to a selected port and every abstract edge lifts to a path. -/
theorem lift_connected (R:V→V→Prop) (S:P→P→Prop) (anchor:P→V)
    (hS:∀p q,EqvGen S p q)
    (hedge:∀p q,S p q→EqvGen R (anchor p) (anchor q))
    (hcover:∀v,∃ p,EqvGen R v (anchor p)) : ∀v w,EqvGen R v w := by
  have hlift : ∀p q,EqvGen S p q→EqvGen R (anchor p) (anchor q) := by
    intro p q h
    induction h with
    | rel a b h => exact hedge a b h
    | refl a => exact EqvGen.refl _
    | symm a b _ ih => exact EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  intro v w
  obtain ⟨p,hp⟩:=hcover v
  obtain ⟨q,hq⟩:=hcover w
  exact EqvGen.trans _ _ _ hp (EqvGen.trans _ _ _ (hlift p q (hS p q)) (EqvGen.symm _ _ hq))

/-- The first-column and transported last-column port pairings. Every index
has an end-to-end segment, including the singleton segment case. -/
def PortAdj (l:ℕ) (x y:ZMod l × Bool) : Prop :=
  (x.1=y.1 ∧ x.2=false ∧ y.2=true) ∨
  (y.1=x.1+1 ∧ x.2=true ∧ y.2=false)

theorem port_link_step (l:ℕ) (x:ZMod l) :
    EqvGen (PortAdj l) (x,true) (x+1,true) := by
  exact EqvGen.trans _ (x+1,false) _ (EqvGen.rel _ _ (Or.inr ⟨rfl,rfl,rfl⟩))
    (EqvGen.rel _ _ (Or.inl ⟨rfl,rfl,rfl⟩))

theorem port_link_nat (l:ℕ) (x:ZMod l) (t:ℕ) :
    EqvGen (PortAdj l) (x,true) (x+(t:ZMod l),true) := by
  induction t with
  | zero => simpa using EqvGen.refl (r:=PortAdj l) (x,true)
  | succ t ih =>
    rw [Nat.cast_succ,←add_assoc]
    exact EqvGen.trans _ _ _ ih (port_link_step l _)

theorem port_link (l:ℕ) (hl:0<l) (x y:ZMod l × Bool) :
    EqvGen (PortAdj l) x y := by
  let : NeZero l := ⟨by omega⟩
  have h : ∀x:ZMod l × Bool, EqvGen (PortAdj l) x (x.1,true) := by
    rintro ⟨a,b⟩
    cases b
    · exact EqvGen.rel _ _ (Or.inl ⟨rfl,rfl,rfl⟩)
    · exact EqvGen.refl _
  have hxy:=port_link_nat l x.1 (y.1-x.1).val
  rw [ZMod.natCast_zmod_val] at hxy
  have he : x.1+(y.1-x.1)=y.1:=by ring
  rw [he] at hxy
  exact EqvGen.trans _ _ _ (h x) (EqvGen.trans _ _ _ hxy (EqvGen.symm _ _ (h y)))

/-- Contraction connectivity of a vertical factor follows from the exact two
alternating port pairings and path coverage. -/
theorem vertical_connected (l:ℕ) (hl:0<l) (R:V→V→Prop)
    (anchor:ZMod l × Bool→V)
    (h0:∀ j,EqvGen R (anchor (j,false)) (anchor (j,true)))
    (h1:∀ j,EqvGen R (anchor (j,true)) (anchor (j+1,false)))
    (hcover:∀v,∃p,EqvGen R v (anchor p)) : ∀v w,EqvGen R v w := by
  apply lift_connected R (PortAdj l) anchor (port_link l hl) _ hcover
  rintro ⟨j,b⟩ ⟨j',b'⟩ (h|h)
  · obtain ⟨rfl,rfl,rfl⟩:=h
    exact h0 _
  · obtain ⟨rfl,rfl,rfl⟩:=h
    exact h1 _

#print axioms lift_connected
#print axioms port_link
#print axioms vertical_connected
end PortConnectivity
