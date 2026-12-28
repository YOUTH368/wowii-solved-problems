/- SPDX-License-Identifier: MIT -/
import PortConnectivity
namespace ZeroShiftHorizontal
open Relation

abbrev V (d L:ℕ) := Fin d × Fin L

/-- Horizontal factor in row-path coordinates. Odd path order L gives
one uncovered row in each matching. Wrap edges retain row index. -/
def Adj {d L:ℕ} (x y:V d L) : Prop :=
  (x.1=y.1 ∧ y.2.val=x.2.val+1 ∧
    (x.1.val=0 → x.2.val%2=0) ∧ (x.1.val+1=d → x.2.val%2=1)) ∨
  (y.1.val=x.1.val+1 ∧ x.2=y.2 ∧
    (if x.1.val%2=0 then x.2.val+1=L else x.2.val=0)) ∨
  (x.1.val+1=d ∧ y.1.val=0 ∧ x.2=y.2)

variable {d L:ℕ}
def base (hd:0<d) (hL:0<L) : V d L := (⟨0,hd⟩,⟨0,hL⟩)

theorem wrap (hd:0<d) (r:Fin L) :
    EqvGen (Adj (d:=d) (L:=L)) (⟨d-1,by omega⟩,r) (⟨0,hd⟩,r) :=
  EqvGen.rel _ _ (Or.inr (Or.inr ⟨by change d-1+1=d; omega,rfl,rfl⟩))

theorem first_step (hd:2≤d) (r s:Fin L) (hs:s.val=r.val+1) :
    EqvGen (Adj (d:=d)) (⟨0,by omega⟩,r) (⟨0,by omega⟩,s) := by
  by_cases h:r.val%2=0
  · exact EqvGen.rel _ _ (Or.inl ⟨rfl,hs,fun _=>h,by change 0+1=d → _; omega⟩)
  · let i:Fin d:=⟨d-1,by omega⟩
    have hlink : EqvGen (Adj (d:=d)) (i,r) (i,s) :=
      EqvGen.rel _ _ (Or.inl ⟨rfl,hs,by change i.val=0 → _; dsimp [i]; omega,fun _=>by change r.val%2=1; omega⟩)
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (wrap (by omega :0<d) r))
      (EqvGen.trans _ _ _ hlink (wrap (by omega :0<d) s))

theorem first_cover (hd:2≤d) (hL:0<L) (r:ℕ) (hr:r<L) :
    EqvGen (Adj (d:=d) (L:=L)) (base (by omega) hL) (⟨0,by omega⟩,⟨r,hr⟩) := by
  induction r with
  | zero => exact EqvGen.refl _
  | succ r ih =>
    exact EqvGen.trans _ _ _ (ih (by omega)) (first_step hd _ _ rfl)

theorem inner_step (i:Fin d) (hi:0 < i.val) (hj:i.val+1<d) (r s:Fin L) (hs:s.val=r.val+1) :
    EqvGen (Adj (d:=d)) (i,r) (i,s) :=
  EqvGen.rel _ _ (Or.inl ⟨rfl,hs,by change i.val=0 → _; omega,by change i.val+1=d → _; omega⟩)

theorem inner_cover (i:Fin d) (hi:0 < i.val) (hj:i.val+1<d) (hL:0<L) (r:ℕ) (hr:r<L) :
    EqvGen (Adj (d:=d) (L:=L)) (i,⟨0,hL⟩) (i,⟨r,hr⟩) := by
  induction r with
  | zero => exact EqvGen.refl _
  | succ r ih => exact EqvGen.trans _ _ _ (ih (by omega)) (inner_step i hi hj _ _ rfl)

theorem inner_rows (i:Fin d) (hi:0 < i.val) (hj:i.val+1<d) (hL:0<L) (r s:Fin L) :
    EqvGen (Adj (d:=d)) (i,r) (i,s) :=
  EqvGen.trans _ _ _ (EqvGen.symm _ _ (inner_cover i hi hj hL r.val r.isLt))
    (inner_cover i hi hj hL s.val s.isLt)

def freeRow (L i:ℕ) (hL:0<L) : Fin L := ⟨if i%2=0 then L-1 else 0,by split <;> omega⟩

theorem boundary (i j:Fin d) (hij:j.val=i.val+1) (hL:0<L) :
    EqvGen (Adj (d:=d) (L:=L)) (i,freeRow L i.val hL) (j,freeRow L i.val hL) := by
  apply EqvGen.rel
  right; left
  refine ⟨hij,rfl,?_⟩
  change (if i.val%2=0 then (freeRow L i.val hL).val+1=L else (freeRow L i.val hL).val=0)
  unfold freeRow
  split <;> simp_all; omega

theorem cover (hd:2≤d) (hL:0<L) (i:ℕ) (hi:i<d) (r:Fin L) :
    EqvGen (Adj (d:=d) (L:=L)) (base (by omega) hL) (⟨i,hi⟩,r) := by
  induction i generalizing r with
  | zero => exact first_cover hd hL r.val r.isLt
  | succ i ih =>
    by_cases hlast:i+2=d
    · have h:=first_cover hd hL r.val r.isLt
      have hw:=wrap (by omega : 0<d) r
      have he : (⟨d-1,by omega⟩:Fin d)=⟨i+1,hi⟩:=Fin.ext (by change d-1=i+1; omega)
      rw [he] at hw
      exact EqvGen.trans _ _ _ h (EqvGen.symm _ _ hw)
    · have hprev:i<d:=by omega
      let f:=freeRow L i hL
      have hp:=ih hprev f
      have hb:=boundary (⟨i,hprev⟩:Fin d) ⟨i+1,hi⟩ rfl hL
      have hinner:=inner_rows (⟨i+1,hi⟩:Fin d) (by change 0 < i+1; omega) (by change i+1+1<d; omega) hL f r
      exact EqvGen.trans _ _ _ hp (EqvGen.trans _ _ _ hb hinner)

theorem connected (hd:2≤d) (hL:0<L) (v w:V d L) :
    EqvGen Adj v w :=
  EqvGen.trans _ _ _ (EqvGen.symm _ _ (cover hd hL v.1.val v.1.isLt v.2))
    (cover hd hL w.1.val w.1.isLt w.2)

#print axioms first_cover
#print axioms inner_cover
#print axioms connected
end ZeroShiftHorizontal
