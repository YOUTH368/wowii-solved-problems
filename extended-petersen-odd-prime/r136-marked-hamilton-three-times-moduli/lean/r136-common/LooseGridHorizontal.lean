/- SPDX-License-Identifier: MIT -/
import LooseTreeConnectivity
import Mathlib.Tactic.FinCases
namespace LooseGridHorizontal
open Relation Finset LooseTreeConnectivity
variable {R Q:Type*} [DecidableEq R] [DecidableEq Q]
abbrev V (d:ℕ) (R:Type*) := Fin d × R

def cutRows (G:List (Gadget R)) (p:Bool) : Finset R :=
  G.toFinset.biUnion fun T=>if p then {T 1,T 2} else {T 0,T 1}

def oddCol (i:ℕ) : Bool := decide (i%2=1)

def Adj (sigma:R → R) (G:List (Gadget R)) {d:ℕ} (x y:V d R) : Prop :=
  (x.1=y.1 ∧ ∃T∈G,
    ((x.2=T 0 ∧ y.2=T 1 ∧ x.1.val+1≠d) ∨
     (x.2=T 1 ∧ y.2=T 2 ∧ x.1.val≠0))) ∨
  (y.1.val=x.1.val+1 ∧ x.2=y.2 ∧ x.2∉cutRows G (oddCol x.1.val)) ∨
  (x.1.val+1=d ∧ y.1.val=0 ∧ y.2=sigma x.2)

def outRow (T:Gadget R) (i:ℕ) : R := if oddCol i then T 0 else T 2

def base (d:ℕ) (hd:0<d) (r:R) : V d R := (⟨0,hd⟩,r)

def Good (G:List (Gadget R)) : Prop :=
  (∀T∈G,Function.Injective T) ∧ ∀T∈G,∀U∈G,T≠U → Disjoint (starts T) (starts U)

theorem cutRows_sub (G:List (Gadget R)) (p:Bool) : cutRows G p⊆used G := by
  intro x hx
  obtain ⟨T,hT,hx⟩:=mem_biUnion.mp hx
  apply mem_biUnion.mpr
  refine ⟨T,hT,?_⟩
  cases p <;> simp at hx <;>
    rcases hx with rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem out_free (G:List (Gadget R)) (hG:Good G) (T:Gadget R) (hT:T∈G) (i:ℕ) :
    outRow T i∉cutRows G (oddCol i) := by
  intro he
  obtain ⟨U,hU,he⟩:=mem_biUnion.mp he
  have hU':U∈G:=by simpa using hU
  have ht:outRow T i∈starts T := by
    by_cases h:oddCol i
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [outRow,h]⟩
    · exact mem_image.mpr ⟨2,mem_univ _,by simp [outRow,h]⟩
  by_cases h:U=T
  · subst U
    cases hpar:oddCol i
    · simp [outRow,hpar] at he
      rcases he with he|he
      · exact (by decide : (2:Fin 3)≠0) (hG.1 T hT he)
      · exact (by decide : (2:Fin 3)≠1) (hG.1 T hT he)
    · simp [outRow,hpar] at he
      rcases he with he|he
      · exact (by decide : (0:Fin 3)≠1) (hG.1 T hT he)
      · exact (by decide : (0:Fin 3)≠2) (hG.1 T hT he)
  · have hu:outRow T i∈starts U := by
      cases hpar:oddCol i <;> simp [hpar] at he <;>
        rcases he with he|he <;> exact mem_image.mpr ⟨_,mem_univ _,he.symm⟩
    exact disjoint_left.mp (hG.2 T hT U hU' (Ne.symm h)) ht hu

theorem path01 (sigma:R → R) (G:List (Gadget R)) {d:ℕ} (i:Fin d) (hi:i.val+1≠d)
    (T:Gadget R) (hT:T∈G) :
    EqvGen (Adj sigma G (d:=d)) (i,T 0) (i,T 1) :=
  EqvGen.rel _ _ (Or.inl ⟨rfl,T,hT,Or.inl ⟨rfl,rfl,hi⟩⟩)

theorem path12 (sigma:R → R) (G:List (Gadget R)) {d:ℕ} (i:Fin d) (hi:i.val≠0)
    (T:Gadget R) (hT:T∈G) :
    EqvGen (Adj sigma G (d:=d)) (i,T 1) (i,T 2) :=
  EqvGen.rel _ _ (Or.inl ⟨rfl,T,hT,Or.inr ⟨rfl,rfl,hi⟩⟩)

theorem inner_path (sigma:R → R) (G:List (Gadget R)) {d:ℕ} (i:Fin d)
    (h0:i.val≠0) (hl:i.val+1≠d) (T:Gadget R) (hT:T∈G) :
    ∀j k:Fin 3,EqvGen (Adj sigma G (d:=d)) (i,T j) (i,T k) := by
  intro j k
  have h01:=path01 sigma G i hl T hT
  have h12:=path12 sigma G i h0 T hT
  have h : ∀j:Fin 3,EqvGen (Adj sigma G (d:=d)) (i,T 0) (i,T j) := by
    intro j
    fin_cases j
    · exact EqvGen.refl _
    · exact h01
    · exact EqvGen.trans _ _ _ h01 h12
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (h j)) (h k)

theorem wrap (sigma:R → R) (G:List (Gadget R)) {d:ℕ} (hd:0<d) (r:R) :
    EqvGen (Adj sigma G (d:=d)) (⟨d-1,by omega⟩,r) (base d hd (sigma r)) :=
  EqvGen.rel _ _ (Or.inr (Or.inr ⟨by change d-1+1=d;omega,rfl,rfl⟩))

theorem out_boundary (sigma:R → R) (G:List (Gadget R)) (hG:Good G)
    (T:Gadget R) (hT:T∈G) {d:ℕ} (i j:Fin d) (hj:j.val=i.val+1) :
    EqvGen (Adj sigma G (d:=d)) (i,outRow T i.val) (j,outRow T i.val) :=
  EqvGen.rel _ _ (Or.inr (Or.inl ⟨hj,rfl,out_free G hG T hT i.val⟩))

theorem gadget_to_exit (sigma:R → R) (G:List (Gadget R)) (hG:Good G)
    (T:Gadget R) (hT:T∈G) {d:ℕ} (hd:3≤d) (i:ℕ) (hi:i+1<d) :
    EqvGen (Adj sigma G (d:=d)) (base d (by omega) (T 2)) (⟨i,by omega⟩,outRow T i) := by
  induction i with
  | zero => simpa [base,outRow,oddCol] using EqvGen.refl (r:=Adj sigma G (d:=d)) (base d (by omega) (T 2))
  | succ i ih =>
    have hprev:i+1<d:=by omega
    have hB:=out_boundary sigma G hG T hT (⟨i,by omega⟩:Fin d) ⟨i+1,by omega⟩ rfl
    have hP:=inner_path sigma G (⟨i+1,by omega⟩:Fin d) (by change i+1≠0;omega) (by change i+1+1≠d;omega) T hT
    have hQ:EqvGen (Adj sigma G (d:=d)) (⟨i+1,by omega⟩,outRow T i) (⟨i+1,by omega⟩,outRow T (i+1)) := by
      cases h0:oddCol i <;> cases h1:oddCol (i+1) <;> simp [outRow,h0,h1]
      all_goals exact hP _ _
    exact EqvGen.trans _ _ _ (ih hprev) (EqvGen.trans _ _ _ hB hQ)

theorem gadget_through (sigma:R → R) (G:List (Gadget R)) (hG:Good G)
    (T:Gadget R) (hT:T∈G) {d:ℕ} (hd:3≤d) (ho:d%2=1) :
    EqvGen (Adj sigma G (d:=d)) (base d (by omega) (T 2)) (base d (by omega) (sigma (T 0))) := by
  have h:=gadget_to_exit sigma G hG T hT hd (d-2) (by omega)
  have hB:=out_boundary sigma G hG T hT (⟨d-2,by omega⟩:Fin d) ⟨d-1,by omega⟩ (by change d-1=d-2+1;omega)
  have ho':oddCol (d-2)=true:=by simp [oddCol];omega
  simp [outRow,ho'] at h hB
  exact EqvGen.trans _ _ _ h (EqvGen.trans _ _ _ hB (wrap sigma G (by omega) (T 0)))

theorem outside_column (sigma:R → R) (G:List (Gadget R)) {d:ℕ} (hd:0<d)
    (r:R) (hr:r∉used G) (i:ℕ) (hi:i<d) :
    EqvGen (Adj sigma G (d:=d)) (base d hd r) (⟨i,hi⟩,r) := by
  induction i with
  | zero => exact EqvGen.refl _
  | succ i ih =>
    have h : EqvGen (Adj sigma G (d:=d)) (⟨i,by omega⟩,r) (⟨i+1,hi⟩,r) :=
      EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl,rfl,fun hm=>hr (cutRows_sub _ _ hm)⟩))
    exact EqvGen.trans _ _ _ (ih (by omega)) h

omit [DecidableEq Q] in
/-- Lift every contracted row relation to actual edge paths. -/
theorem contracted_lift (sigma:R → R) (rho:R → Q) (P:Finset Q) (G:List (Gadget R))
    (hG:Good G) {d:ℕ} (hd:3≤d) (ho:d%2=1) (x y:R)
    (h:activeAdj sigma rho P G x y) :
    EqvGen (Adj sigma G (d:=d)) (base d (by omega) x) (base d (by omega) y) := by
  rcases h.2.2 with h|h
  · obtain ⟨hx,rfl⟩:=h
    exact EqvGen.trans _ _ _ (outside_column sigma G (by omega) x hx (d-1) (by omega))
      (wrap sigma G (by omega) x)
  · obtain ⟨T,hT,h⟩:=h
    rcases h with h|h|h
    · obtain ⟨rfl,rfl⟩:=h
      exact path01 sigma G ⟨0,by omega⟩ (by change 0+1≠d;omega) T hT
    · obtain ⟨rfl,rfl⟩:=h
      exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (wrap sigma G (by omega) (T 1)))
        (EqvGen.trans _ _ _ (path12 sigma G ⟨d-1,by omega⟩ (by change d-1≠0;omega) T hT)
          (wrap sigma G (by omega) (T 2)))
    · obtain ⟨rfl,rfl⟩:=h
      exact gadget_through sigma G hG T hT hd ho

theorem every_vertex_to_anchor (sigma:R → R) (G:List (Gadget R)) (hG:Good G)
    {d:ℕ} (hd:3≤d) (v:V d R) :
    ∃r,EqvGen (Adj sigma G (d:=d)) v (base d (by omega) r) := by
  by_cases h0:v.1.val=0
  · exact ⟨v.2,by have he:v.1=⟨0,by omega⟩:=Fin.ext h0; rw [show v=(⟨0,by omega⟩,v.2) from Prod.ext he rfl];exact EqvGen.refl _⟩
  by_cases hl:v.1.val+1=d
  · have he:v.1=⟨d-1,by omega⟩:=Fin.ext (by change v.1.val=d-1;omega)
    exact ⟨sigma v.2,by rw [show v=(⟨d-1,by omega⟩,v.2) from Prod.ext he rfl];exact wrap sigma G (by omega) _⟩
  by_cases hu:v.2∈used G
  · obtain ⟨T,hT,hr⟩:=mem_biUnion.mp hu
    obtain ⟨j,_,he⟩:=mem_image.mp hr
    have hT':T∈G:=by simpa using hT
    have h:=gadget_to_exit sigma G hG T hT' hd v.1.val (by have:=v.1.isLt;omega)
    have hP:=inner_path sigma G v.1 h0 hl T hT'
    have hthere : EqvGen (Adj sigma G (d:=d)) (v.1,outRow T v.1.val) v := by
      rw [show v=(v.1,T j) from Prod.ext rfl he.symm]
      cases hpar:oddCol v.1.val <;> simp [outRow,hpar]
      · exact hP _ _
      · exact hP _ _
    exact ⟨T 2,EqvGen.symm _ _ (EqvGen.trans _ _ _ h hthere)⟩
  · exact ⟨v.2,EqvGen.symm _ _ (outside_column sigma G (by omega) v.2 hu v.1.val v.1.isLt)⟩

omit [DecidableEq Q] in
theorem connected (sigma:R → R) (rho:R → Q) (P:Finset Q) (G:List (Gadget R))
    (hG:Good G) {d:ℕ} (hd:3≤d) (ho:d%2=1)
    (hconn:∀x y:R,EqvGen (activeAdj sigma rho P G) x y) :
    ∀v w:V d R,EqvGen (Adj sigma G) v w :=
  PortConnectivity.lift_connected (Adj sigma G) (activeAdj sigma rho P G) (base d (by omega))
    hconn (contracted_lift sigma rho P G hG hd ho) (every_vertex_to_anchor sigma G hG hd)

#print axioms gadget_through
#print axioms connected
end LooseGridHorizontal
