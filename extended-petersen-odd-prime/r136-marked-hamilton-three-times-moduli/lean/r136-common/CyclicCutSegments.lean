/- SPDX-License-Identifier: MIT -/
import PortConnectivity
import Mathlib.Data.Finset.Card
namespace CyclicCutSegments
open Relation Finset

/-- The original directed cyclic successor edge is retained exactly when
its start is not in the cut set. EqvGen permits traversing it in either direction. -/
def Retained (L:ℕ) (cut:Finset (ZMod L)) (a b:ZMod L) : Prop :=
  a∉cut ∧ b=a+1

theorem retained_walk (L:ℕ) (cut:Finset (ZMod L)) (x:ZMod L) (t:ℕ)
    (h:∀ j < t,x+(j:ZMod L)∉cut) :
    EqvGen (Retained L cut) x (x+(t:ZMod L)) := by
  induction t with
  | zero => simpa using EqvGen.refl (r:=Retained L cut) x
  | succ t ih =>
    have hprev:=ih (fun j hj=>h j (by omega))
    rw [Nat.cast_succ,←add_assoc]
    exact EqvGen.trans _ _ _ hprev (EqvGen.rel _ _ ⟨h t (by omega),rfl⟩)

theorem first_cut_exists (L:ℕ) (hL:0<L) (cut:Finset (ZMod L)) (hc:cut.Nonempty) (x:ZMod L) :
    ∃ t:ℕ,t<L ∧ x+(t:ZMod L)∈cut ∧ ∀ j < t,x+(j:ZMod L)∉cut := by
  classical
  let : NeZero L := ⟨by omega⟩
  obtain ⟨y,hy⟩:=hc
  let P := fun t:ℕ=>x+(t:ZMod L)∈cut
  have hx : P (y-x).val := by
    dsimp [P]
    rw [ZMod.natCast_zmod_val,show x+(y-x)=y by ring]
    exact hy
  have hP : ∃ t,P t:=⟨_,hx⟩
  refine ⟨Nat.find hP,lt_of_le_of_lt (Nat.find_min' hP hx) (ZMod.val_lt _),Nat.find_spec hP,?_⟩
  intro j hj
  exact Nat.find_min hP hj

/-- Every row vertex belongs to a segment ending at a cut port, even if the
segment is a singleton (the row itself is a cut start). -/
theorem reaches_cut (L:ℕ) (hL:0<L) (cut:Finset (ZMod L)) (hc:cut.Nonempty) (x:ZMod L) :
    ∃ y∈cut,EqvGen (Retained L cut) x y := by
  obtain ⟨t,_,ht,hm⟩:=first_cut_exists L hL cut hc x
  exact ⟨_,ht,retained_walk L cut x t hm⟩

/-- Consecutive cuts at distance t+1 leave an actual path between successor
of the first cut and start of the second. Length zero is allowed. -/
theorem between_cuts (L:ℕ) (cut:Finset (ZMod L)) (x:ZMod L) (t:ℕ)
    (h:∀j < t,x+1+(j:ZMod L)∉cut) :
    EqvGen (Retained L cut) (x+1) (x+((t+1:ℕ):ZMod L)) := by
  have h' := retained_walk L cut (x+1) t h
  rw [Nat.cast_add,Nat.cast_one,show x+((t:ZMod L)+1)=x+1+t by ring]
  exact h'

#print axioms retained_walk
#print axioms first_cut_exists
#print axioms reaches_cut
#print axioms between_cuts
end CyclicCutSegments
