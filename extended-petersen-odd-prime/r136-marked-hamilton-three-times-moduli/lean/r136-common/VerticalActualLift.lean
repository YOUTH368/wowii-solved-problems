/- SPDX-License-Identifier: MIT -/
import GridFactorMembership
import VerticalGrid
namespace VerticalActualLift
open Finset Relation GridLabelRect GridLabelLegality GridFactorMembership
open VerticalGrid
variable {d L l:ℕ} [NeZero L] [NeZero l]

def Rel (h B C:ZMod L) (F:Finset (E d L)) (x y:GridLabelRect.V d L) : Prop :=
  ∃e∈F,endpoint h B C e=s(x,y)

def pCuts (C:Cuts L l) (p:Bool) := if p then C1 C else C0 C

omit [NeZero L] in
theorem col_contains (C:Cuts L l) (hd:3≤d) (ho:d%2=1) (i:Fin d)
    (q:Fin (d-1)) (hi:i=leftCol q∨i=rightCol q) :
    pCuts C (parity q) ⊆ colCut C d i.val := by
  by_cases h0:i.val=0
  · have hq:q.val=0:=by
      rcases hi with h|h
      · have hh:=congrArg Fin.val h
        change i.val=q.val at hh;omega
      · have hh:=congrArg Fin.val h
        change i.val=q.val+1 at hh;omega
    simp [colCut,h0,pCuts,parity,hq]
  · by_cases hl:i.val+1=d
    · have hq:q.val+2=d:=by
        have hh:=q.isLt
        rcases hi with h|h
        · have he:=congrArg Fin.val h
          change i.val=q.val at he;omega
        · have he:=congrArg Fin.val h
          change i.val=q.val+1 at he;omega
      have hpar:q.val%2=1:=by omega
      simp [colCut,h0,hl,pCuts,parity,hpar]
    · simp only [colCut,h0,if_false,hl,allCut,pCuts]
      split
      · exact subset_union_right
      · exact subset_union_left

theorem vertical_lift_edge (h B C:ZMod L) (K:CutSystem L) (b:Bool) (D:Cuts L l)
    (f:Equiv.Perm (ZMod L)) (hstep:∀r,f (r+1)=f r+step B C b)
    (hK:∀p,K p b=(pCuts D p).image f)
    (hd:3≤d) (ho:d%2=1) (x y:VerticalGrid.V d L)
    (he:VerticalGrid.Adj D x y) :
    EqvGen (Rel h B C (VF B C K b)) (x.1,f x.2) (y.1,f y.2) := by
  rcases he with ⟨hcol,hrow,hsucc⟩|⟨hcol,hrow,p,hport⟩
  · have hn:∀q:Fin (d-1),x.1=leftCol q∨x.1=rightCol q→f x.2∉K (parity q) b := by
      intro q hq hm
      rw [hK] at hm
      obtain ⟨r,hr,he⟩:=mem_image.mp hm
      exact hrow (col_contains D hd ho x.1 q hq ((f.injective he) ▸ hr))
    have he:=VF_retained B C K b x.1 (f x.2) hn
    apply EqvGen.rel
    refine ⟨vEdge b x.1 (f x.2),he,?_⟩
    rw [endpoint_v,←hstep,←hsucc,hcol]
  · let q:Fin (d-1):=⟨x.1.val,by have:=y.1.isLt;omega⟩
    have hq:x.1=leftCol q:=Fin.ext rfl
    have hq':y.1=rightCol q:=Fin.ext hcol
    have hpar:parity q=(if x.1.val%2=0 then false else true):=by
      unfold parity q
      by_cases hp:x.1.val%2=0
      · simp [hp]
      · have h1:x.1.val%2=1:=by omega
        simp [h1]
    have hmem : ∃s∈K (parity q) b,f x.2∈rowPair B C b s := by
      rw [hK,hpar,hport]
      rcases p with ⟨j,p⟩
      by_cases hp:x.1.val%2=0
      · cases p
        · refine ⟨f (D.s0 j),mem_image.mpr ⟨_,by simp only [hp,if_true,pCuts, C0,C1];exact mem_image.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩,?_⟩
          simp [outgoing,hp,P0,rowPair]
        · refine ⟨f (D.s0 j),mem_image.mpr ⟨_,by simp only [hp,if_true,pCuts, C0,C1];exact mem_image.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩,?_⟩
          simp [outgoing,hp,P0,rowPair,hstep]
      · cases p
        · refine ⟨f (D.s1 (j-1)),mem_image.mpr ⟨_,by simp only [hp,if_true,if_false,pCuts,C0,C1];exact mem_image.mpr ⟨j-1,mem_univ _,rfl⟩,rfl⟩,?_⟩
          simp [outgoing,hp,P1,rowPair,hstep]
        · refine ⟨f (D.s1 j),mem_image.mpr ⟨_,by simp only [hp,if_true,if_false,pCuts, C0,C1];exact mem_image.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩,?_⟩
          simp [outgoing,hp,P1,rowPair]
    obtain ⟨s,hs,hr⟩:=hmem
    have he:=VF_insert B C K b q (f x.2) s hs hr
    apply EqvGen.rel
    refine ⟨hEdge (leftCol q) (f x.2),he,?_⟩
    rw [endpoint_h,←hq,←hq',hrow]

theorem vertical_actual_connected (h B C:ZMod L) (K:CutSystem L) (b:Bool) (D:Cuts L l)
    (f:Equiv.Perm (ZMod L)) (hstep:∀r,f (r+1)=f r+step B C b)
    (hK:∀p,K p b=(pCuts D p).image f)
    (hd:3≤d) (ho:d%2=1) (x y:GridLabelRect.V d L) :
    EqvGen (Rel h B C (VF B C K b)) x y := by
  let u:VerticalGrid.V d L:=(x.1,f.symm x.2)
  let v:VerticalGrid.V d L:=(y.1,f.symm y.2)
  have hh:=VerticalGrid.connected D (by omega :2≤d) (NeZero.pos L) (NeZero.pos l) u v
  have hlift : ∀s t:VerticalGrid.V d L,EqvGen (VerticalGrid.Adj D) s t→
      EqvGen (Rel h B C (VF B C K b)) (s.1,f s.2) (t.1,f t.2) := by
    intro s t hp
    induction hp with
    | rel s t hst => exact vertical_lift_edge h B C K b D f hstep hK hd ho s t hst
    | refl s => exact EqvGen.refl _
    | symm s t _ ih => exact EqvGen.symm _ _ ih
    | trans s t w _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  simpa [u,v] using hlift u v hh

#print axioms col_contains
#print axioms vertical_lift_edge
#print axioms vertical_actual_connected
end VerticalActualLift
