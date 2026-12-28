/- SPDX-License-Identifier: MIT -/
import FiveCutSystem
import PureGadgetHorizontalLift
namespace FiveHorizontalActual
open Finset Relation GridLabelRect GridLabelLegality GridFactorMembership GridThreeExchange VerticalActualLift
open GridOriginalDegree FiveCutSystem
variable {d L:ℕ} [NeZero L]

omit [NeZero L] in
theorem edge_endpoint (h B C:ZMod L) (T:Fin 5→ZMod L) (hs:Steps B C T) (p b:Bool) (i:Fin d) :
    endpoint h B C (vEdge b i (start B C T p b))=s((i,T (i0 p b)),(i,T (i1 p b))) := by
  rw [endpoint_v]
  rcases hs p b with hh|hh
  · simp [start,hh]
  · by_cases he:T (i1 p b)=T (i0 p b)+step B C b
    · simp [start,he]
    · rw [start,if_neg he,←hh,Sym2.eq_swap]

theorem edge_lift (h B C:ZMod L) (T:Fin 5→ZMod L) (hs:Steps B C T) (hd:3≤d) (ho:d%2=1)
    (i:Fin d) (p b:Bool) (h0:p=false→i.val+1≠d) (h1:p=true→i.val≠0) :
    EqvGen (Rel h B C (HF B C (cuts B C T))) (i,T (i0 p b)) (i,T (i1 p b)) := by
  obtain ⟨q,hq,hi⟩:=PureGadgetHorizontalLift.boundary_with_parity d hd ho i p h0 h1
  have hm : start B C T p b∈cuts B C T (parity q) b:=by rw [hq];exact mem_singleton_self _
  exact EqvGen.rel _ _ ⟨_,HF_insert B C (cuts B C T) b q _ hm i hi,edge_endpoint h B C T hs p b i⟩

omit [NeZero L] in
theorem cut_row_mem (B C:ZMod L) (T:Fin 5→ZMod L) (hs:Steps B C T) (p b:Bool)
    (s r:ZMod L) (hmem:s∈cuts B C T p b) (hr:r∈rowPair B C b s) :
    r∈FiveGridHorizontal.cutRows T p := by
  have he:s=start B C T p b:=mem_singleton.mp hmem
  rw [he,pair_eq B C T hs p b] at hr
  cases p <;> cases b <;> simp [i0,i1] at hr <;> simp [FiveGridHorizontal.cutRows] <;> tauto

theorem lift_edge (h B C:ZMod L) (T:Fin 5→ZMod L) (hs:Steps B C T)
    (hd:3≤d) (ho:d%2=1) (x y:FiveGridHorizontal.V d (ZMod L))
    (he:FiveGridHorizontal.Adj (fun r=>r+h) T x y) :
    EqvGen (Rel h B C (HF B C (cuts B C T))) x y := by
  rcases he with ⟨hcol,hpat⟩|⟨hcol,hrow,hfree⟩|⟨hcol,hzero,hrow⟩
  · rcases hpat with ⟨hpat,hn⟩|⟨hpat,hn⟩
    · rcases hpat with ⟨hx,hy⟩|⟨hx,hy⟩
      · have he:=edge_lift h B C T hs hd ho x.1 false false (fun _=>hn) (fun hh=>False.elim (by contradiction))
        change EqvGen _ (x.1,T 0) (x.1,T 1) at he
        rw [←hx,←hy] at he
        have hy':(x.1,y.2)=y:=Prod.ext hcol rfl
        rw [hy'] at he
        exact he
      · have he:=edge_lift h B C T hs hd ho x.1 false true (fun _=>hn) (fun hh=>False.elim (by contradiction))
        change EqvGen _ (x.1,T 2) (x.1,T 3) at he
        rw [←hx,←hy] at he
        have hy':(x.1,y.2)=y:=Prod.ext hcol rfl
        rw [hy'] at he
        exact he
    · rcases hpat with ⟨hx,hy⟩|⟨hx,hy⟩
      · have he:=edge_lift h B C T hs hd ho x.1 true true (fun hh=>False.elim (by contradiction)) (fun _=>hn)
        change EqvGen _ (x.1,T 1) (x.1,T 2) at he
        rw [←hx,←hy] at he
        have hy':(x.1,y.2)=y:=Prod.ext hcol rfl
        rw [hy'] at he
        exact he
      · have he:=edge_lift h B C T hs hd ho x.1 true false (fun hh=>False.elim (by contradiction)) (fun _=>hn)
        change EqvGen _ (x.1,T 3) (x.1,T 4) at he
        rw [←hx,←hy] at he
        have hy':(x.1,y.2)=y:=Prod.ext hcol rfl
        rw [hy'] at he
        exact he
  · let q:Fin (d-1):=⟨x.1.val,by have:=y.1.isLt;omega⟩
    have hq:x.1=leftCol q:=Fin.ext rfl
    have hq':y.1=rightCol q:=Fin.ext hcol
    have hn:∀q':Fin (d-1),x.1=leftCol q'→∀b s,s∈cuts B C T (parity q') b→ x.2 ∉rowPair B C b s := by
      intro q' hq' b s hs' hr
      have he:q'=q:=left_inj (hq'.symm.trans hq)
      subst q'
      exact hfree (cut_row_mem B C T hs (parity q) b s x.2 hs' hr)
    have hm:=HF_retained B C (cuts B C T) x.1 x.2 hn
    exact EqvGen.rel _ _ ⟨hEdge x.1 x.2,hm,by rw [hq,endpoint_h,←hq,←hq'];exact congrArg₂ (fun a b=>s(a,b)) (Prod.ext rfl rfl) (Prod.ext rfl hrow)⟩
  · have hn:∀q:Fin (d-1),x.1=leftCol q→∀b s,s∈cuts B C T (parity q) b→ x.2 ∉rowPair B C b s := by
      intro q hh
      have hv:=congrArg Fin.val hh
      change x.1.val=q.val at hv
      have:=q.isLt;omega
    have hm:=HF_retained B C (cuts B C T) x.1 x.2 hn
    have he':y.1=⟨0,by have:=y.1.isLt;omega⟩:=Fin.ext hzero
    exact EqvGen.rel _ _ ⟨hEdge x.1 x.2,hm,by rw [endpoint_h_wrap h B C x.1 x.2 (by omega),←he'];exact congrArg₂ (fun a b=>s(a,b)) (Prod.ext rfl rfl) (Prod.ext rfl hrow.symm)⟩

theorem connected (h B C:ZMod L) (T:Fin 5→ZMod L) (hs:Steps B C T)
    (hd:3≤d) (ho:d%2=1)
    (hconn:∀x y:FiveGridHorizontal.V d (ZMod L),EqvGen (FiveGridHorizontal.Adj (fun r=>r+h) T) x y) :
    ∀x y:GridLabelRect.V d L,EqvGen (Rel h B C (HF B C (cuts B C T))) x y :=
  fun x y=>LooseTreeConnectivity.eqv_lift (lift_edge h B C T hs hd ho) (hconn x y)

#print axioms lift_edge
#print axioms connected
end FiveHorizontalActual
