/- SPDX-License-Identifier: MIT -/
import PureGadgetCuts
import VerticalActualLift
import GridOriginalDegree
namespace PureGadgetHorizontalLift
open Finset Relation GridLabelRect GridFactorMembership GridLabelLegality GridThreeExchange
open PureGadgetCuts VerticalActualLift GridOriginalDegree
variable {d L:ℕ} [NeZero L]

omit [NeZero L] in
theorem find_tag (T:List (Tag L)) (f:Fin 3→ZMod L) (hf:f∈gadgets T) :
    ∃b,(b,f)∈T := by
  obtain ⟨⟨b,g⟩,hg,he⟩:=List.mem_map.mp hf
  change g=f at he
  exact ⟨b,he ▸ hg⟩

omit [NeZero L] in
theorem cut_row_mem (B C:ZMod L) (T:List (Tag L)) (hp:Pure B C T) (p b:Bool)
    (r s:ZMod L) (hs:s∈cuts T p b) (hr:r∈rowPair B C b s) :
    r∈LooseGridHorizontal.cutRows (gadgets T) p := by
  obtain ⟨f,hf,rfl⟩:=(mem_cuts T p b s).mp hs
  have hh:=hp b f hf
  apply mem_biUnion.mpr
  refine ⟨f,by simpa using mem_gadget T b f hf,?_⟩
  cases p
  · simp [rowPair] at hr
    simp [hh.1,hr]
  · simp [rowPair] at hr
    simp [hh.2,hr]

theorem boundary_with_parity (d:ℕ) (hd:3≤d) (ho:d%2=1) (i:Fin d) (p:Bool)
    (h0:p=false→i.val+1≠d) (h1:p=true→i.val≠0) :
    ∃q:Fin (d-1),parity q=p ∧ (i=leftCol q∨i=rightCol q) := by
  cases p
  · by_cases he:i.val%2=0
    · have hi:i.val<d-1:=by have:=i.isLt;have:=h0 rfl;omega
      exact ⟨⟨i.val,hi⟩,by simp [parity,he],Or.inl (Fin.ext rfl)⟩
    · have hn:i.val≠0:=by omega
      let q:Fin (d-1):=⟨i.val-1,by have:=i.isLt;omega⟩
      exact ⟨q,by simp [parity,q];omega,Or.inr (Fin.ext (by change i.val=i.val-1+1;omega))⟩
  · by_cases he:i.val%2=1
    · have hi:i.val<d-1:=by have:=i.isLt;omega
      exact ⟨⟨i.val,hi⟩,by simp [parity,he],Or.inl (Fin.ext rfl)⟩
    · have hn:i.val≠0:=h1 rfl
      let q:Fin (d-1):=⟨i.val-1,by have:=i.isLt;omega⟩
      exact ⟨q,by simp [parity,q];omega,Or.inr (Fin.ext (by change i.val=i.val-1+1;omega))⟩

theorem loose_h_lift (h B C:ZMod L) (T:List (Tag L)) (hp:Pure B C T)
    (hd:3≤d) (ho:d%2=1) (x y:LooseGridHorizontal.V d (ZMod L))
    (he:LooseGridHorizontal.Adj (fun r=>r+h) (gadgets T) x y) :
    EqvGen (Rel h B C (HF B C (cuts T))) x y := by
  rcases he with ⟨hcol,f,hf,h⟩|⟨hcol,hrow,hfree⟩|⟨hcol,hzero,hrow⟩
  · obtain ⟨b,hb⟩:=find_tag T f hf
    have hstep:=hp b f hb
    rcases h with ⟨hx,hy,hend⟩|⟨hx,hy,hstart⟩
    · obtain ⟨q,hq,hqi⟩:=boundary_with_parity d hd ho x.1 false (fun _=>hend) (fun hh=>False.elim (by contradiction))
      have hmem:f 0∈cuts T (parity q) b:=by rw [hq];exact (mem_cuts T false b _).mpr ⟨f,hb,rfl⟩
      have hm:=HF_insert B C (cuts T) b q (f 0) hmem x.1 hqi
      have he1 : (x.1,f 0)=x:=Prod.ext rfl hx.symm
      have he2 : (x.1,f 0+step B C b)=y:=Prod.ext hcol (hstep.1.symm.trans hy.symm)
      exact EqvGen.rel _ _ ⟨vEdge b x.1 (f 0),hm,by rw [endpoint_v,he1,he2]⟩
    · obtain ⟨q,hq,hqi⟩:=boundary_with_parity d hd ho x.1 true (fun hh=>False.elim (by contradiction)) (fun _=>hstart)
      have hmem:f 1∈cuts T (parity q) b:=by rw [hq];exact (mem_cuts T true b _).mpr ⟨f,hb,rfl⟩
      have hm:=HF_insert B C (cuts T) b q (f 1) hmem x.1 hqi
      have he1 : (x.1,f 1)=x:=Prod.ext rfl hx.symm
      have he2 : (x.1,f 1+step B C b)=y:=Prod.ext hcol (hstep.2.symm.trans hy.symm)
      exact EqvGen.rel _ _ ⟨vEdge b x.1 (f 1),hm,by rw [endpoint_v,he1,he2]⟩
  · let q:Fin (d-1):=⟨x.1.val,by have:=y.1.isLt;omega⟩
    have hq:x.1=leftCol q:=Fin.ext rfl
    have hq':y.1=rightCol q:=Fin.ext hcol
    have hn:∀q':Fin (d-1),x.1=leftCol q'→∀b s,s∈cuts T (parity q') b→ x.2 ∉rowPair B C b s := by
      intro q' hq' b s hs hr
      have he:q'=q:=left_inj (hq'.symm.trans hq)
      subst q'
      exact hfree (cut_row_mem B C T hp (parity q) b x.2 s hs hr)
    have hm:=HF_retained B C (cuts T) x.1 x.2 hn
    exact EqvGen.rel _ _ ⟨hEdge x.1 x.2,hm,by rw [hq,endpoint_h];rw [←hq,←hq'] ; exact congrArg₂ (fun a b=>s(a,b)) (Prod.ext rfl rfl) (Prod.ext rfl hrow)⟩
  · have hn:∀q:Fin (d-1),x.1=leftCol q→∀b s,s∈cuts T (parity q) b→ x.2 ∉rowPair B C b s := by
      intro q hh
      have hv:=congrArg Fin.val hh
      change x.1.val=q.val at hv
      have:=q.isLt;omega
    have hm:=HF_retained B C (cuts T) x.1 x.2 hn
    have he':y.1=⟨0,by have:=y.1.isLt;omega⟩:=Fin.ext hzero
    exact EqvGen.rel _ _ ⟨hEdge x.1 x.2,hm,by rw [endpoint_h_wrap h B C x.1 x.2 (by omega),←he']; exact congrArg₂ (fun a b=>s(a,b)) (Prod.ext rfl rfl) (Prod.ext rfl hrow.symm)⟩

theorem loose_horizontal_actual (h B C:ZMod L) (T:List (Tag L)) (hp:Pure B C T)
    (hd:3≤d) (ho:d%2=1)
    (hconn:∀x y:LooseGridHorizontal.V d (ZMod L),EqvGen (LooseGridHorizontal.Adj (fun r=>r+h) (gadgets T)) x y) :
    ∀x y:GridLabelRect.V d L,EqvGen (Rel h B C (HF B C (cuts T))) x y := by
  intro x y
  exact LooseTreeConnectivity.eqv_lift (loose_h_lift h B C T hp hd ho) (hconn x y)

#print axioms loose_h_lift
#print axioms loose_horizontal_actual
end PureGadgetHorizontalLift
