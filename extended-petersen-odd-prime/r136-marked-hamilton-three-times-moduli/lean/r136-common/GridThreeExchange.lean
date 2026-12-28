/- SPDX-License-Identifier: MIT -/
import GridLabelLegality
import GridOriginalDegree
import ParallelSwitches
namespace GridThreeExchange
open Finset LabelledSwitch ParallelSwitches GridLabelRect GridLabelLegality GridOriginalDegree
variable {d L:ℕ} [NeZero L]

def sel (K:CutSystem L) (b:Bool) : Finset (R d L) := (selected K).filter fun q=>q.2.1=b
def HX (B C:ZMod L) (K:CutSystem L) (b:Bool) : Finset (E d L) := (sel K b).biUnion (hLabels B C)
def VX (K:CutSystem L) (b:Bool) : Finset (E d L) := (sel K b).biUnion vLabels

theorem sel_sub (K:CutSystem L) (b:Bool) : sel (d:=d) K b⊆selected K := filter_subset _ _
theorem sel_color (K:CutSystem L) (b:Bool) {q:R d L} (hq:q∈sel K b) : q.2.1=b := (mem_filter.mp hq).2

theorem HX_sub (B C:ZMod L) (K:CutSystem L) (b:Bool) : HX (d:=d) B C K b⊆original 0 := by
  intro e he
  obtain ⟨q,_,he⟩:=mem_biUnion.mp he
  obtain ⟨r,_,rfl⟩:=(hlabels_mem B C q e).mp he
  exact (original_mem _ _).mpr rfl

theorem VX_sub (K:CutSystem L) (b:Bool) : VX (d:=d) K b⊆original (vDir b) := by
  intro e he
  obtain ⟨q,hq,he⟩:=mem_biUnion.mp he
  obtain ⟨i,_,rfl⟩:=(vlabels_mem q e).mp he
  exact (original_mem _ _).mpr (congrArg vDir (sel_color K b hq))

theorem HX_disjoint (B C:ZMod L) (K:CutSystem L) (hm:Matching B C K) :
    Disjoint (HX (d:=d) B C K false) (HX B C K true) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨q,hq,he⟩:=mem_biUnion.mp he
  obtain ⟨q',hq',hf⟩:=mem_biUnion.mp hf
  have hn:q≠q':=by
    intro h
    have h0:=sel_color K false hq
    have h1:=sel_color K true hq'
    rw [h,h1] at h0
    contradiction
  exact disjoint_left.mp (hlabels_disjoint B C K hm q q' (sel_sub K false hq) (sel_sub K true hq') hn) he hf

theorem balance (h B C:ZMod L) (hB:B≠0) (hC:C≠0) (K:CutSystem L) (hm:Matching B C K)
    (hd:DisjointCuts K) (b:Bool) :
    ∀v,incident (ends h B C) (HX (d:=d) B C K b) v=incident (ends h B C) (VX K b) v := by
  apply simultaneous_balance
  · intro q hq q' hq' hne
    exact hlabels_disjoint B C K hm q q' (sel_sub K b hq) (sel_sub K b hq') hne
  · intro q hq q' hq' hne
    exact vlabels_disjoint K hd q q' (sel_sub K b hq) (sel_sub K b hq') hne
  · intro q _ v
    exact label_balance h B C hB hC q v

def HF1 (B C:ZMod L) (K:CutSystem L) : Finset (E d L) :=
  exchange (original 0) (HX B C K false) (VX K false)
def HF (B C:ZMod L) (K:CutSystem L) : Finset (E d L) :=
  exchange (HF1 B C K) (HX B C K true) (VX K true)
def BF (B C:ZMod L) (K:CutSystem L) : Finset (E d L) :=
  exchange (original (vDir false)) (VX K false) (HX B C K false)
def CF (B C:ZMod L) (K:CutSystem L) : Finset (E d L) :=
  exchange (original (vDir true)) (VX K true) (HX B C K true)

theorem exchange_all (h B C:ZMod L) (hB:B≠0) (hC:C≠0) (K:CutSystem L) (hm:Matching B C K)
    (hd:DisjointCuts K) (hdim:3≤d) :
    Disjoint (HF (d:=d) B C K) (BF B C K) ∧
    Disjoint (HF (d:=d) B C K) (CF B C K) ∧
    Disjoint (BF (d:=d) B C K) (CF B C K) ∧
    HF (d:=d) B C K ∪ BF B C K ∪ CF B C K=univ ∧
    (∀v:V d L,incident (ends h B C) (HF B C K) v=2) ∧
    (∀v:V d L,incident (ends h B C) (BF B C K) v=2) ∧
    (∀v:V d L,incident (ends h B C) (CF B C K) v=2) := by
  have hAB : Disjoint (original (d:=d) (L:=L) 0) (original (vDir false)) := original_disjoint _ _ (by decide)
  have hAC : Disjoint (original (d:=d) (L:=L) 0) (original (vDir true)) := original_disjoint _ _ (by decide)
  have hBC : Disjoint (original (d:=d) (L:=L) (vDir false)) (original (vDir true)) := original_disjoint _ _ (by decide)
  have hxB:=HX_sub (d:=d) B C K false
  have hyB:=VX_sub (d:=d) K false
  have hxC:=HX_sub (d:=d) B C K true
  have hyC:=VX_sub (d:=d) K true
  obtain ⟨hab,hcover⟩:=exchange_partition _ _ _ _ hAB hxB hyB
  obtain ⟨hac,hbc⟩:=exchange_third _ _ _ _ _ hAC hBC hxB hyB
  have hxC' : HX (d:=d) B C K true⊆HF1 B C K := by
    intro e he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hxC he,fun hh=>disjoint_left.mp (HX_disjoint B C K hm) hh he⟩)
  obtain ⟨hfc,hcover'⟩:=exchange_partition _ _ _ _ hac hxC' hyC
  obtain ⟨hfb,hcb⟩:=exchange_third _ _ _ _ _ hab hbc.symm hxC' hyC
  have hfinal : HF (d:=d) B C K ∪ BF B C K ∪ CF B C K=univ := by
    have h1 : HF (d:=d) B C K ∪ CF B C K=HF1 B C K ∪ original (vDir true) := hcover'
    have h2 : HF1 (d:=d) B C K ∪ BF B C K=original 0 ∪ original (vDir false) := hcover
    rw [show HF (d:=d) B C K ∪ BF B C K ∪ CF B C K=(HF B C K ∪ CF B C K) ∪ BF B C K by ac_rfl,
      h1,show HF1 (d:=d) B C K ∪ original (vDir true) ∪ BF B C K=HF1 B C K ∪ BF B C K ∪ original (vDir true) by ac_rfl,h2]
    ext e
    simp only [mem_union,original_mem,mem_univ,iff_true]
    have he : e.1.val<3:=e.1.isLt
    have h0:e.1=0∨e.1=1∨e.1=2 := by
      by_cases h0:e.1.val=0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1:e.1.val=1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    simpa [vDir,or_assoc] using h0
  have hBbal:=balance (d:=d) h B C hB hC K hm hd false
  have hCbal:=balance (d:=d) h B C hB hC K hm hd true
  obtain ⟨h1deg,hbdeg⟩:=exchange_both_incident _ _ _ _ _ hAB hxB hyB hBbal
  obtain ⟨hfdeg,hcdeg⟩:=exchange_both_incident _ _ _ _ _ hac hxC' hyC hCbal
  refine ⟨hfb,hfc,hcb.symm,hfinal,?_,?_,?_⟩
  · intro v
    exact (hfdeg v).trans ((h1deg v).trans (original_H_degree h B C hdim v))
  · intro v
    exact (hbdeg v).trans (original_V_degree h B C false (by simpa [step] using hB) v)
  · intro v
    exact (hcdeg v).trans (original_V_degree h B C true (by simpa [step] using hC) v)

#print axioms exchange_all
end GridThreeExchange
