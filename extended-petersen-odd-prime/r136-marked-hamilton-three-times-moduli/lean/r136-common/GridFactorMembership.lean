/- SPDX-License-Identifier: MIT -/
import GridThreeExchange
namespace GridFactorMembership
open Finset GridLabelRect GridLabelLegality GridOriginalDegree GridThreeExchange LabelledSwitch
variable {d L:ℕ} [NeZero L]

def VF (B C:ZMod L) (K:CutSystem L) (b:Bool) : Finset (E d L) :=
  exchange (original (vDir b)) (VX K b) (HX B C K b)

theorem VX_mem (K:CutSystem L) (b:Bool) (i:Fin d) (r:ZMod L) :
    vEdge b i r∈VX K b ↔ ∃q:Fin (d-1),r∈K (parity q) b ∧ (i=leftCol q∨i=rightCol q) := by
  constructor
  · intro he
    obtain ⟨p,hp,he⟩:=mem_biUnion.mp he
    obtain ⟨j,hj,he⟩:=(vlabels_mem p _).mp he
    have hc:=sel_color K b hp
    have hcv:i=j:=congrArg (fun e:E d L=>e.2.1) he
    have hrv:r=p.2.2:=congrArg (fun e:E d L=>e.2.2) he
    refine ⟨p.1,?_,hcv ▸ hj⟩
    rw [hrv,←hc]
    exact (selected_mem K p).mp (sel_sub K b hp)
  · rintro ⟨q,hq,hi⟩
    let p:R d L:=(q,b,r)
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨(selected_mem K p).mpr hq,rfl⟩,?_⟩
    exact (vlabels_mem p _).mpr ⟨i,hi,rfl⟩

theorem HX_mem (B C:ZMod L) (K:CutSystem L) (b:Bool) (i:Fin d) (r:ZMod L) :
    hEdge i r∈HX B C K b ↔ ∃q:Fin (d-1),∃s∈K (parity q) b,
      i=leftCol q∧r∈rowPair B C b s := by
  constructor
  · intro he
    obtain ⟨p,hp,he⟩:=mem_biUnion.mp he
    obtain ⟨s,hs,he⟩:=(hlabels_mem B C p _).mp he
    have hc:=sel_color K b hp
    have hcv:i=leftCol p.1:=congrArg (fun e:E d L=>e.2.1) he
    have hrv:r=s:=congrArg (fun e:E d L=>e.2.2) he
    refine ⟨p.1,p.2.2,?_,hcv,?_⟩
    · rw [←hc];exact (selected_mem K p).mp (sel_sub K b hp)
    · rw [←hc,hrv];exact hs
  · rintro ⟨q,s,hs,hi,hr⟩
    let p:R d L:=(q,b,s)
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨(selected_mem K p).mpr hs,rfl⟩,?_⟩
    exact (hlabels_mem B C p _).mpr ⟨r,hr,by rw [hi]⟩

theorem VF_retained (B C:ZMod L) (K:CutSystem L) (b:Bool) (i:Fin d) (r:ZMod L)
    (hn:∀q:Fin (d-1),i=leftCol q∨i=rightCol q→ r ∉K (parity q) b) :
    vEdge b i r∈VF B C K b := by
  apply mem_union_left
  apply mem_sdiff.mpr
  refine ⟨(original_mem _ _).mpr rfl,?_⟩
  intro he
  obtain ⟨q,hq,hi⟩:=(VX_mem K b i r).mp he
  exact hn q hi hq

theorem VF_insert (B C:ZMod L) (K:CutSystem L) (b:Bool) (q:Fin (d-1)) (r s:ZMod L)
    (hs:s∈K (parity q) b) (hr:r∈rowPair B C b s) :
    hEdge (leftCol q) r∈VF B C K b :=
  mem_union_right _ ((HX_mem B C K b _ _).mpr ⟨q,s,hs,rfl,hr⟩)

theorem HF_retained (B C:ZMod L) (K:CutSystem L) (i:Fin d) (r:ZMod L)
    (hn:∀q:Fin (d-1),i=leftCol q→∀b s,s∈K (parity q) b→ r ∉rowPair B C b s) :
    hEdge i r∈HF B C K := by
  apply mem_union_left
  apply mem_sdiff.mpr
  constructor
  · apply mem_union_left
    refine mem_sdiff.mpr ⟨(original_mem _ _).mpr rfl,?_⟩
    intro he
    obtain ⟨q,s,hs,hi,hr⟩:=(HX_mem B C K false i r).mp he
    exact hn q hi false s hs hr
  · intro he
    obtain ⟨q,s,hs,hi,hr⟩:=(HX_mem B C K true i r).mp he
    exact hn q hi true s hs hr

theorem HF_insert (B C:ZMod L) (K:CutSystem L) (b:Bool) (q:Fin (d-1)) (r:ZMod L)
    (hr:r∈K (parity q) b) (i:Fin d) (hi:i=leftCol q∨i=rightCol q) :
    vEdge b i r∈HF B C K := by
  have hmem : vEdge b i r∈VX K b:=(VX_mem K b i r).mpr ⟨q,hr,hi⟩
  cases b
  · apply mem_union_left
    apply mem_sdiff.mpr
    refine ⟨mem_union_right _ hmem,?_⟩
    intro he
    have h0: (vEdge false i r).1=0:=(original_mem _ _).mp (HX_sub B C K true he)
    simp [vEdge,vDir] at h0
  · exact mem_union_right _ hmem

#print axioms VX_mem
#print axioms HX_mem
#print axioms VF_retained
#print axioms VF_insert
#print axioms HF_retained
#print axioms HF_insert
end GridFactorMembership
