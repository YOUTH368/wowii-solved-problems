/- SPDX-License-Identifier: MIT -/
import ZeroShiftCutSystem
import ZeroShiftHorizontal
import VerticalActualLift
import GridOriginalDegree
namespace ZeroShiftHorizontalLift
open Finset Relation GridLabelRect GridFactorMembership GridThreeExchange GridLabelLegality
open ZeroShiftRowPath ZeroShiftCutSystem VerticalActualLift GridOriginalDegree
variable {d L t:ℕ} [NeZero L]

def rowMap (i:Fin L) : ZMod L := (row t i.val:ℕ)

theorem rowMap_surj (ht:t<L) : Function.Surjective (rowMap (L:=L) (t:=t)) := by
  intro r
  let i:Fin L:=⟨r.val,r.val_lt⟩
  refine ⟨perm L t ht i,?_⟩
  change (row t (row t r.val):ZMod L)=r
  rw [row_invol,ZMod.natCast_zmod_val]

omit [NeZero L] in
theorem rowMap_val (ht:t<L) (i:Fin L) : (rowMap (t:=t) i).val=row t i.val :=
  ZMod.val_natCast_of_lt (row_bound L t i.val ht i.isLt)

theorem path_selected (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (i:Fin L) (hi:i.val+1<L)
    (p:Bool) (hp:i.val%2=(if p then 1 else 0)) :
    ∃b r,r∈cuts L t p b ∧
      s(rowMap (t:=t) i,rowMap (t:=t) (⟨i.val+1,hi⟩:Fin L))=s(r,r+step (1:ZMod L) (t:ZMod L) b) := by
  have hcases:=row_edge L t i.val ht hL hi
  rcases hcases with ⟨h0,hr,hs⟩|⟨h0,hr,hs⟩|⟨h1,h2,he⟩|⟨h1,he⟩
  · have hpar:p=false:=by cases p <;> simp [h0] at hp ⊢
    refine ⟨true,0,?_,?_⟩
    · rw [cuts,hpar]; exact mem_image.mpr ⟨0,by simp [natCuts],by simp⟩
    · simp [rowMap,hr,hs,step]
  · have hpar:p=true:=by cases p <;> simp [h0,ho] at hp ⊢
    refine ⟨true,1,?_,?_⟩
    · rw [cuts,hpar];exact mem_image.mpr ⟨1,by simp [natCuts],by simp⟩
    · simp [rowMap,hr,hs,step,Nat.cast_add,add_comm]
  · let r:=t-i.val
    have hr:row t (i.val+1)=r:=by
      simp [row,show i.val+1≤t by omega,r]
    have hs:row t i.val=r+1:=by omega
    have hc:r∈BCut L t:=by
      apply mem_union_left
      exact mem_Icc.mpr ⟨by dsimp [r];omega,by dsimp [r];omega⟩
    have hcpar:label t r=(if p then 1 else 0):=by
      simp [label,show r<t by dsimp [r];omega]
      have hh:t-r=i.val:=by dsimp [r];omega
      rw [hh,hp]
    refine ⟨false,r,mem_image.mpr ⟨r,by simp [natCuts,hc,hcpar],rfl⟩,?_⟩
    simp [rowMap,hr,hs,Nat.cast_add,step,Sym2.eq_swap]
  · let r:=i.val
    have hr:row t i.val=r:=by simp [row,show i.val≠0 by omega,show ¬i.val≤t by omega,r]
    have hs:row t (i.val+1)=r+1:=by omega
    have hc:r∈BCut L t:=by
      apply mem_union_right
      exact mem_Icc.mpr ⟨by dsimp [r];omega,by dsimp [r];omega⟩
    have hcpar:label t r=(if p then 1 else 0):=by simp [label,show ¬r<t by dsimp [r];omega,r,hp]
    refine ⟨false,r,mem_image.mpr ⟨r,by simp [natCuts,hc,hcpar],rfl⟩,?_⟩
    simp [rowMap,hr,hs,step,Nat.cast_add]

omit [NeZero L] in
theorem free_row (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (hodd:L%2=1)
    (p b:Bool) (r:ZMod L) (hr:r∈cuts L t p b) (i:Fin L)
    (hi:if p then i.val=0 else i.val+1=L) :
    rowMap (t:=t) i∉rowPair (1:ZMod L) (t:ZMod L) b r := by
  obtain ⟨s,hs,rfl⟩:=mem_image.mp hr
  obtain ⟨j,hj,hjp,he⟩:=cut_path L t ht hL ho p b s hs
  have hb:=natCut_bounds L t ht hL p b s hs
  intro hm
  simp only [rowPair,mem_insert,mem_singleton] at hm
  have hstep:step (1:ZMod L) (t:ZMod L) b=(natStep t b:ℕ):=by cases b <;> simp [step,natStep]
  rw [hstep,←Nat.cast_add] at hm
  have hv:row t i.val=s∨row t i.val=s+natStep t b:=by
    rcases hm with hh|hh
    · exact Or.inl (by rw [←rowMap_val (t:=t) (by omega) i,hh,ZMod.val_natCast_of_lt hb.1])
    · exact Or.inr (by rw [←rowMap_val (t:=t) (by omega) i,hh,ZMod.val_natCast_of_lt hb.2])
  have hmem:row t i.val∈ZeroShiftMatching.edge t j:=he.symm ▸ Sym2.mem_iff.mpr hv
  change row t i.val∈s(row t j,row t (j+1)) at hmem
  have hpos:i.val=j∨i.val=j+1:=by
    rcases Sym2.mem_iff.mp hmem with hh|hh
    · exact Or.inl (ZeroShiftMatching.row_injective t hh)
    · exact Or.inr (ZeroShiftMatching.row_injective t hh)
  cases p
  · change i.val+1=L at hi
    change j%2=0 at hjp
    rcases hpos with he|he <;> omega
  · change i.val=0 at hi
    change j%2=1 at hjp
    rcases hpos with he|he <;> omega

theorem HF_path_edge (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (hodd:L%2=1)
    (hd:3≤d) (hdo:d%2=1) (x y:ZeroShiftHorizontal.V d L) (he:ZeroShiftHorizontal.Adj x y) :
    EqvGen (Rel (0:ZMod L) 1 (t:ZMod L) (HF 1 (t:ZMod L) (cuts L t))) (x.1,rowMap (t:=t) x.2) (y.1,rowMap (t:=t) y.2) := by
  rcases he with ⟨hcol,hrow,h0,hl⟩|⟨hcol,hrow,hfree⟩|⟨hcol,h0,hrow⟩
  · have hi:x.2.val+1<L:=by have:=y.2.isLt;omega
    have hy:y.2=⟨x.2.val+1,hi⟩:=Fin.ext hrow
    let p:Bool:=decide (x.2.val%2=1)
    have hp:x.2.val%2=(if p then 1 else 0):=by by_cases hh:x.2.val%2=1 <;> simp [p,hh]; omega
    obtain ⟨b,r,hr,hpair⟩:=path_selected ht hL ho x.2 hi p hp
    have hex : ∃q:Fin (d-1),q.val%2=x.2.val%2∧(x.1=leftCol q∨x.1=rightCol q) := by
      by_cases hpar:x.1.val%2=x.2.val%2
      · have hn:x.1.val+1<d:=by
          by_contra! hh
          have hlast:x.1.val+1=d:=by have:=x.1.isLt;omega
          have hh':x.2.val%2=1:=hl hlast
          omega
        exact ⟨⟨x.1.val,by omega⟩,hpar,Or.inl (Fin.ext rfl)⟩
      · have hn:x.1.val≠0:=by intro hh;have hh':=h0 hh;omega
        let q:Fin (d-1):=⟨x.1.val-1,by have:=x.1.isLt;omega⟩
        refine ⟨q,?_,Or.inr (Fin.ext (by change x.1.val=x.1.val-1+1;omega))⟩
        change (x.1.val-1)%2=x.2.val%2
        omega
    obtain ⟨q,hqval,hqi⟩:=hex
    have hq:parity q=p:=by simp only [parity,p,hqval]
    have he:=HF_insert (1:ZMod L) (t:ZMod L) (cuts L t) b q r (hq.symm ▸ hr) x.1 hqi
    apply EqvGen.rel
    refine ⟨vEdge b x.1 r,he,?_⟩
    rw [endpoint_v,←hcol,hy]
    -- map the row-pair equality to the common column.
    have hm:=congrArg (Sym2.map (fun r:ZMod L=>(x.1,r))) hpair.symm
    simpa only [Sym2.map_mk] using hm
  · let q:Fin (d-1):=⟨x.1.val,by have:=y.1.isLt;omega⟩
    have hq:x.1=leftCol q:=Fin.ext rfl
    have hq':y.1=rightCol q:=Fin.ext hcol
    have hn:∀u:Fin (d-1),x.1=leftCol u→∀b s,s∈cuts L t (parity u) b→
        rowMap (t:=t) x.2∉rowPair (1:ZMod L) (t:ZMod L) b s := by
      intro u hu b s hs
      have he:u=q:=left_inj (hu.symm.trans hq)
      subst u
      apply free_row ht hL ho hodd (parity q) b s hs x.2
      by_cases h:x.1.val%2=0
      · simp [parity,q,h] at hfree ⊢;exact hfree
      · have hp:x.1.val%2=1:=by omega
        simp [parity,q,hp] at hfree ⊢;exact hfree
    have he:=HF_retained (1:ZMod L) (t:ZMod L) (cuts L t) x.1 (rowMap (t:=t) x.2) hn
    apply EqvGen.rel
    refine ⟨hEdge x.1 _,he,?_⟩
    rw [hq,endpoint_h,←hq,←hq',hrow]
  · have hn:∀u:Fin (d-1),x.1=leftCol u→∀b s,s∈cuts L t (parity u) b→
        rowMap (t:=t) x.2∉rowPair (1:ZMod L) (t:ZMod L) b s := by
      intro u hu
      have hv:=congrArg Fin.val hu
      change x.1.val=u.val at hv
      have hh:=u.isLt
      omega
    have he:=HF_retained (1:ZMod L) (t:ZMod L) (cuts L t) x.1 (rowMap (t:=t) x.2) hn
    apply EqvGen.rel
    refine ⟨hEdge x.1 _,he,?_⟩
    rw [endpoint_h_wrap 0 1 t x.1 _ (by omega),add_zero]
    have hc:y.1=⟨0,by have:=y.1.isLt;omega⟩:=Fin.ext h0
    rw [←hc,hrow]

theorem zero_horizontal_connected (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (hodd:L%2=1)
    (hd:3≤d) (hdo:d%2=1) (x y:GridLabelRect.V d L) :
    EqvGen (Rel (0:ZMod L) 1 (t:ZMod L) (HF 1 (t:ZMod L) (cuts L t))) x y := by
  obtain ⟨i,hi⟩:=rowMap_surj (t:=t) (L:=L) (by omega) x.2
  obtain ⟨j,hj⟩:=rowMap_surj (t:=t) (L:=L) (by omega) y.2
  have hp:=ZeroShiftHorizontal.connected (by omega :2≤d) (NeZero.pos L) (x.1,i) (y.1,j)
  have hlift : ∀u v:ZeroShiftHorizontal.V d L,EqvGen ZeroShiftHorizontal.Adj u v→
      EqvGen (Rel (0:ZMod L) 1 (t:ZMod L) (HF 1 (t:ZMod L) (cuts L t)))
        (u.1,rowMap (t:=t) u.2) (v.1,rowMap (t:=t) v.2) := by
    intro u v h
    induction h with
    | rel u v h => exact HF_path_edge ht hL ho hodd hd hdo u v h
    | refl u => exact EqvGen.refl _
    | symm u v _ ih => exact EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  have hh:=hlift (x.1,i) (y.1,j) hp
  simpa [hi,hj] using hh

#print axioms path_selected
#print axioms free_row
#print axioms HF_path_edge
#print axioms zero_horizontal_connected
end ZeroShiftHorizontalLift
