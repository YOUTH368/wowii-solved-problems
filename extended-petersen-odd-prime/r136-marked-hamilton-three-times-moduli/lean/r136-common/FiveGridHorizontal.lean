/- SPDX-License-Identifier: MIT -/
import FiveRowConnectivity
namespace FiveGridHorizontal
open Relation Finset FiveRowConnectivity
variable {R:Type*} [DecidableEq R]
abbrev V (d:ℕ) (R:Type*) := Fin d × R
def cutRows (T:Path R) (p:Bool) : Finset R :=
  if p then {T 1,T 2,T 3,T 4} else {T 0,T 1,T 2,T 3}
def oddCol (i:ℕ) : Bool := decide (i%2=1)
def Adj (sigma:R → R) (T:Path R) {d:ℕ} (x y:V d R) : Prop :=
  (x.1=y.1 ∧
    ((((x.2=T 0∧y.2=T 1)∨(x.2=T 2∧y.2=T 3)) ∧ x.1.val+1≠d) ∨
     (((x.2=T 1∧y.2=T 2)∨(x.2=T 3∧y.2=T 4)) ∧ x.1.val≠0))) ∨
  (y.1.val=x.1.val+1 ∧ x.2=y.2 ∧ x.2∉cutRows T (oddCol x.1.val)) ∨
  (x.1.val+1=d ∧ y.1.val=0 ∧ y.2=sigma x.2)
def outRow (T:Path R) (i:ℕ) : R := if oddCol i then T 0 else T 4
def base (d:ℕ) (hd:0 < d) (r:R) : V d R := (⟨0,hd⟩,r)
theorem cutRows_sub (T:Path R) (p:Bool) : cutRows T p⊆starts T := by
  intro x hx
  cases p <;> simp [cutRows] at hx <;>
    rcases hx with rfl|rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem out_free (T:Path R) (hT:Function.Injective T) (i:ℕ) :
    outRow T i∉cutRows T (oddCol i) := by
  intro h
  cases hpar:oddCol i <;> simp [cutRows,outRow,hpar] at h
  · rcases h with h|h|h|h
    · exact (by decide : (4:Fin 5)≠0) (hT h)
    · exact (by decide : (4:Fin 5)≠1) (hT h)
    · exact (by decide : (4:Fin 5)≠2) (hT h)
    · exact (by decide : (4:Fin 5)≠3) (hT h)
  · rcases h with h|h|h|h
    · exact (by decide : (0:Fin 5)≠1) (hT h)
    · exact (by decide : (0:Fin 5)≠2) (hT h)
    · exact (by decide : (0:Fin 5)≠3) (hT h)
    · exact (by decide : (0:Fin 5)≠4) (hT h)

theorem path01 (sigma:R → R) (T:Path R) {d:ℕ} (i:Fin d) (hi:i.val+1≠d) :
    EqvGen (Adj sigma T (d:=d)) (i,T 0) (i,T 1) :=
  EqvGen.rel _ _ (Or.inl ⟨rfl,Or.inl ⟨Or.inl ⟨rfl,rfl⟩,hi⟩⟩)
theorem path23 (sigma:R → R) (T:Path R) {d:ℕ} (i:Fin d) (hi:i.val+1≠d) :
    EqvGen (Adj sigma T (d:=d)) (i,T 2) (i,T 3) :=
  EqvGen.rel _ _ (Or.inl ⟨rfl,Or.inl ⟨Or.inr ⟨rfl,rfl⟩,hi⟩⟩)
theorem path12 (sigma:R → R) (T:Path R) {d:ℕ} (i:Fin d) (hi:i.val≠0) :
    EqvGen (Adj sigma T (d:=d)) (i,T 1) (i,T 2) :=
  EqvGen.rel _ _ (Or.inl ⟨rfl,Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hi⟩⟩)
theorem path34 (sigma:R → R) (T:Path R) {d:ℕ} (i:Fin d) (hi:i.val≠0) :
    EqvGen (Adj sigma T (d:=d)) (i,T 3) (i,T 4) :=
  EqvGen.rel _ _ (Or.inl ⟨rfl,Or.inr ⟨Or.inr ⟨rfl,rfl⟩,hi⟩⟩)

theorem inner_path (sigma:R → R) (T:Path R) {d:ℕ} (i:Fin d)
    (h0:i.val≠0) (hl:i.val+1≠d) :
    ∀j k:Fin 5,EqvGen (Adj sigma T (d:=d)) (i,T j) (i,T k) := by
  intro j k
  have h1:=path01 sigma T i hl
  have h2:=EqvGen.trans _ _ _ h1 (path12 sigma T i h0)
  have h3:=EqvGen.trans _ _ _ h2 (path23 sigma T i hl)
  have h4:=EqvGen.trans _ _ _ h3 (path34 sigma T i h0)
  have h : ∀j:Fin 5,EqvGen (Adj sigma T (d:=d)) (i,T 0) (i,T j) := by
    intro j
    fin_cases j
    · exact EqvGen.refl _
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (h j)) (h k)

theorem wrap (sigma:R → R) (T:Path R) {d:ℕ} (hd:0 < d) (r:R) :
    EqvGen (Adj sigma T (d:=d)) (⟨d-1,by omega⟩,r) (base d hd (sigma r)) :=
  EqvGen.rel _ _ (Or.inr (Or.inr ⟨by change d-1+1=d;omega,rfl,rfl⟩))
theorem out_boundary (sigma:R → R) (T:Path R) (hT:Function.Injective T)
    {d:ℕ} (i j:Fin d) (hj:j.val=i.val+1) :
    EqvGen (Adj sigma T (d:=d)) (i,outRow T i.val) (j,outRow T i.val) :=
  EqvGen.rel _ _ (Or.inr (Or.inl ⟨hj,rfl,out_free T hT i.val⟩))

theorem gadget_to_exit (sigma:R → R) (T:Path R) (hT:Function.Injective T)
    {d:ℕ} (hd:3 ≤ d) (i:ℕ) (hi:i+1 < d) :
    EqvGen (Adj sigma T (d:=d)) (base d (by omega) (T 4)) (⟨i,by omega⟩,outRow T i) := by
  induction i with
  | zero => simpa [base,outRow,oddCol] using EqvGen.refl (r:=Adj sigma T (d:=d)) (base d (by omega) (T 4))
  | succ i ih =>
    have hprev:i+1 < d:=by omega
    have hB:=out_boundary sigma T hT (⟨i,by omega⟩:Fin d) ⟨i+1,by omega⟩ rfl
    have hP:=inner_path sigma T (⟨i+1,by omega⟩:Fin d) (by change i+1≠0;omega) (by change i+1+1≠d;omega)
    have hQ:EqvGen (Adj sigma T (d:=d)) (⟨i+1,by omega⟩,outRow T i) (⟨i+1,by omega⟩,outRow T (i+1)) := by
      cases h0:oddCol i <;> cases h1:oddCol (i+1) <;> simp [outRow,h0,h1]
      all_goals exact hP _ _
    exact EqvGen.trans _ _ _ (ih hprev) (EqvGen.trans _ _ _ hB hQ)

theorem gadget_through (sigma:R → R) (T:Path R) (hT:Function.Injective T)
    {d:ℕ} (hd:3 ≤ d) (ho:d%2=1) :
    EqvGen (Adj sigma T (d:=d)) (base d (by omega) (T 4)) (base d (by omega) (sigma (T 0))) := by
  have h:=gadget_to_exit sigma T hT hd (d-2) (by omega)
  have hB:=out_boundary sigma T hT (⟨d-2,by omega⟩:Fin d) ⟨d-1,by omega⟩ (by change d-1=d-2+1;omega)
  have ho':oddCol (d-2)=true:=by simp [oddCol];omega
  simp [outRow,ho'] at h hB
  exact EqvGen.trans _ _ _ h (EqvGen.trans _ _ _ hB (wrap sigma T (by omega) (T 0)))

theorem outside_column (sigma:R → R) (T:Path R) {d:ℕ} (hd:0 < d)
    (r:R) (hr:r∉starts T) (i:ℕ) (hi:i<d) :
    EqvGen (Adj sigma T (d:=d)) (base d hd r) (⟨i,hi⟩,r) := by
  induction i with
  | zero => exact EqvGen.refl _
  | succ i ih =>
    have h : EqvGen (Adj sigma T (d:=d)) (⟨i,by omega⟩,r) (⟨i+1,hi⟩,r) :=
      EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl,rfl,fun hm=>hr (cutRows_sub _ _ hm)⟩))
    exact EqvGen.trans _ _ _ (ih (by omega)) h

theorem contracted_lift (sigma:R → R) (T:Path R) (hT:Function.Injective T)
    {d:ℕ} (hd:3 ≤ d) (ho:d%2=1) (x y:R) (h:FiveRowConnectivity.Adj sigma T x y) :
    EqvGen (Adj sigma T (d:=d)) (base d (by omega) x) (base d (by omega) y) := by
  rcases h with h|h|h|h|h|h
  · obtain ⟨hx,rfl⟩:=h
    exact EqvGen.trans _ _ _ (outside_column sigma T (by omega) x hx (d-1) (by omega))
      (wrap sigma T (by omega) x)
  · obtain ⟨rfl,rfl⟩:=h
    exact path01 sigma T ⟨0,by omega⟩ (by change 0+1≠d;omega)
  · obtain ⟨rfl,rfl⟩:=h
    exact path23 sigma T ⟨0,by omega⟩ (by change 0+1≠d;omega)
  · obtain ⟨rfl,rfl⟩:=h
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (wrap sigma T (by omega) (T 1)))
      (EqvGen.trans _ _ _ (path12 sigma T ⟨d-1,by omega⟩ (by change d-1≠0;omega))
        (wrap sigma T (by omega) (T 2)))
  · obtain ⟨rfl,rfl⟩:=h
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (wrap sigma T (by omega) (T 3)))
      (EqvGen.trans _ _ _ (path34 sigma T ⟨d-1,by omega⟩ (by change d-1≠0;omega))
        (wrap sigma T (by omega) (T 4)))
  · obtain ⟨rfl,rfl⟩:=h
    exact gadget_through sigma T hT hd ho

theorem every_vertex_to_anchor (sigma:R → R) (T:Path R) (hT:Function.Injective T)
    {d:ℕ} (hd:3 ≤ d) (v:V d R) :
    ∃r,EqvGen (Adj sigma T (d:=d)) v (base d (by omega) r) := by
  by_cases h0:v.1.val=0
  · exact ⟨v.2,by have he:v.1=⟨0,by omega⟩:=Fin.ext h0;rw [show v=(⟨0,by omega⟩,v.2) from Prod.ext he rfl];exact EqvGen.refl _⟩
  by_cases hl:v.1.val+1=d
  · have he:v.1=⟨d-1,by omega⟩:=Fin.ext (by change v.1.val=d-1;omega)
    exact ⟨sigma v.2,by rw [show v=(⟨d-1,by omega⟩,v.2) from Prod.ext he rfl];exact wrap sigma T (by omega) _⟩
  by_cases hu:v.2∈starts T
  · obtain ⟨j,_,he⟩:=mem_image.mp hu
    have h:=gadget_to_exit sigma T hT hd v.1.val (by have:=v.1.isLt;omega)
    have hP:=inner_path sigma T v.1 h0 hl
    have hthere : EqvGen (Adj sigma T (d:=d)) (v.1,outRow T v.1.val) v := by
      rw [show v=(v.1,T j) from Prod.ext rfl he.symm]
      cases hpar:oddCol v.1.val <;> simp [outRow,hpar]
      · exact hP _ _
      · exact hP _ _
    exact ⟨T 4,EqvGen.symm _ _ (EqvGen.trans _ _ _ h hthere)⟩
  · exact ⟨v.2,EqvGen.symm _ _ (outside_column sigma T (by omega) v.2 hu v.1.val v.1.isLt)⟩

theorem connected (sigma:R → R) (T:Path R) (hT:Function.Injective T)
    {d:ℕ} (hd:3 ≤ d) (ho:d%2=1)
    (hconn:∀x y:R,EqvGen (FiveRowConnectivity.Adj sigma T) x y) :
    ∀v w:V d R,EqvGen (Adj sigma T) v w :=
  PortConnectivity.lift_connected (Adj sigma T) (FiveRowConnectivity.Adj sigma T) (base d (by omega))
    hconn (contracted_lift sigma T hT hd ho) (every_vertex_to_anchor sigma T hT hd)

#print axioms gadget_through
#print axioms connected
end FiveGridHorizontal
