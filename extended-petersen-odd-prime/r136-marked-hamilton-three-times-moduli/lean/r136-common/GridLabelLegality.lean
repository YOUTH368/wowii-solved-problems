/- SPDX-License-Identifier: MIT -/
import GridLabelRect
namespace GridLabelLegality
open Finset GridLabelRect
variable {d L:ℕ} [NeZero L]

def CutSystem (L:ℕ) := Bool→Bool→Finset (ZMod L)
def parity (i:Fin (d-1)) : Bool := decide (i.val%2=1)
def selected (K:CutSystem L) : Finset (R d L) :=
  univ.filter fun q=>q.2.2∈K (parity q.1) q.2.1

def rowPair (B C:ZMod L) (b:Bool) (r:ZMod L) : Finset (ZMod L) := {r,r+step B C b}

def Matching (B C:ZMod L) (K:CutSystem L) : Prop :=
  ∀ p b c r s,r∈K p b→s∈K p c→(b,r)≠(c,s)→Disjoint (rowPair B C b r) (rowPair B C c s)

def DisjointCuts (K:CutSystem L) : Prop := ∀b,Disjoint (K false b) (K true b)

omit [NeZero L] in
theorem hlabels_mem (B C:ZMod L) (q:R d L) (e:E d L) :
    e∈hLabels B C q ↔ ∃r∈rowPair B C q.2.1 q.2.2,e=hEdge (leftCol q.1) r := by
  simp only [hLabels,rowPair,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨_,Or.inl rfl,rfl⟩
    · exact ⟨_,Or.inr rfl,rfl⟩
  · rintro ⟨r,(rfl|rfl),rfl⟩ <;> simp

omit [NeZero L] in
theorem vlabels_mem (q:R d L) (e:E d L) :
    e∈vLabels q ↔ ∃ i:Fin d,(i=leftCol q.1∨i=rightCol q.1)∧e=vEdge q.2.1 i q.2.2 := by
  simp only [vLabels,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨_,Or.inl rfl,rfl⟩
    · exact ⟨_,Or.inr rfl,rfl⟩
  · rintro ⟨i,(rfl|rfl),rfl⟩ <;> simp

theorem selected_mem (K:CutSystem L) (q:R d L) :
    q∈selected K ↔ q.2.2∈K (parity q.1) q.2.1 := by simp [selected]

theorem left_inj : Function.Injective (leftCol (d:=d)) := by
  intro i j he
  have hh:=congrArg Fin.val he
  exact Fin.ext hh

theorem dir_inj : Function.Injective vDir := by
  intro b c he
  cases b <;> cases c <;> simp [vDir] at *

theorem hlabels_disjoint (B C:ZMod L) (K:CutSystem L) (hm:Matching B C K)
    (q q':R d L) (hq:q∈selected K) (hq':q'∈selected K) (hne:q≠q') :
    Disjoint (hLabels B C q) (hLabels B C q') := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨r,hr,he⟩:=(hlabels_mem B C q e).mp he
  obtain ⟨s,hs,hf⟩:=(hlabels_mem B C q' e).mp hf
  have hh:=he.symm.trans hf
  have hc:leftCol q.1=leftCol q'.1:=congrArg (fun e:E d L=>e.2.1) hh
  have hi:=left_inj hc
  have hrow:r=s:=congrArg (fun e:E d L=>e.2.2) hh
  have hne':(q.2.1,q.2.2)≠(q'.2.1,q'.2.2):=by
    intro h
    exact hne (Prod.ext hi h)
  have hd := hm (parity q.1) q.2.1 q'.2.1 q.2.2 q'.2.2 ((selected_mem K q).mp hq)
    (by rw [hi];exact (selected_mem K q').mp hq') hne'
  exact disjoint_left.mp hd hr (hrow ▸ hs)

theorem opposite_parity (i j:Fin (d-1)) (h:i.val+1=j.val∨j.val+1=i.val) :
    parity i≠parity j := by
  unfold parity
  intro he
  have hh:(i.val%2=1)↔(j.val%2=1):=by simpa using he
  omega

theorem vlabels_disjoint (K:CutSystem L) (hd:DisjointCuts K)
    (q q':R d L) (hq:q∈selected K) (hq':q'∈selected K) (hne:q≠q') :
    Disjoint (vLabels q) (vLabels q') := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨i,hi,he⟩:=(vlabels_mem q e).mp he
  obtain ⟨j,hj,hf⟩:=(vlabels_mem q' e).mp hf
  have hh:=he.symm.trans hf
  have hb:vDir q.2.1=vDir q'.2.1:=congrArg Prod.fst hh
  have hb':q.2.1=q'.2.1:=dir_inj hb
  have hc:i=j:=congrArg (fun e:E d L=>e.2.1) hh
  have hr:q.2.2=q'.2.2:=congrArg (fun e:E d L=>e.2.2) hh
  have hn:q.1≠q'.1:=by intro h;exact hne (Prod.ext h (Prod.ext hb' hr))
  have hneq : q.1.val≠q'.1.val:=fun h=>hn (Fin.ext h)
  have hadj:q.1.val+1=q'.1.val∨q'.1.val+1=q.1.val := by
    have hcol:=congrArg Fin.val hc
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi,hj] at hcol <;>
      simp only [leftCol,rightCol] at hcol <;> omega
  have hp:=opposite_parity q.1 q'.1 hadj
  have ha: q.2.2∈K (parity q.1) q.2.1 := (selected_mem K q).mp hq
  have ha': q.2.2∈K (parity q'.1) q.2.1 := by rw [hb',hr];exact (selected_mem K q').mp hq'
  cases h0:parity q.1 <;> cases h1:parity q'.1
  · exact hp (h0.trans h1.symm)
  · exact disjoint_left.mp (hd q.2.1) (h0 ▸ ha) (h1 ▸ ha')
  · exact disjoint_left.mp (hd q.2.1) (h1 ▸ ha') (h0 ▸ ha)
  · exact hp (h0.trans h1.symm)

#print axioms hlabels_disjoint
#print axioms vlabels_disjoint
end GridLabelLegality
