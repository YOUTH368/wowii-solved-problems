/- SPDX-License-Identifier: MIT -/
import GridLabelLegality
import ZeroShiftRowPath
import ZeroShiftMatching
import ZeroShiftBCuts
namespace ZeroShiftCutSystem
open Finset GridLabelRect GridLabelLegality ZeroShiftRowPath

def natCuts (L t:ℕ) (p b:Bool) : Finset ℕ :=
  if b then {if p then 1 else 0}
  else (BCut L t).filter fun j=>label t j=(if p then 1 else 0)

def cuts (L t:ℕ) : CutSystem L := fun p b=>(natCuts L t p b).image fun j:ℕ=>(j:ZMod L)

def natStep (t:ℕ) (b:Bool) := if b then t else 1

theorem natCut_bounds (L t:ℕ) (ht:3≤t) (hL:t+1<L) (p b:Bool) (j:ℕ)
    (hj:j∈natCuts L t p b) : j<L ∧ j+natStep t b<L := by
  cases b
  · have hh := (mem_filter.mp (by simpa [natCuts] using hj : j∈(BCut L t).filter (fun j=>label t j=(if p then 1 else 0)))).1
    simp only [BCut,mem_union,mem_Icc] at hh
    unfold natStep
    simp only [Bool.false_eq_true,if_false]
    omega
  · cases p <;> simp [natCuts,natStep] at hj ⊢ <;> omega

theorem B_index (t j:ℕ) (_ht:3≤t) (hj:1≤j) (hnt:j≠t) :
    let i:=if j<t then t-j else j
    ZeroShiftMatching.edge t i=s(j,j+1) ∧ i%2=label t j := by
  dsimp
  by_cases h:j<t
  · simp only [label,if_pos h]
    have hi:0<t-j:=by omega
    have hj':t-j<t:=by omega
    have he : row t (t-j)=j+1:=by simp [row,show t-j≠0 by omega,show t-j≤t by omega];omega
    have he' : row t (t-j+1)=j:=by simp [row,show t-j+1≤t by omega];omega
    simp [ZeroShiftMatching.edge,he,he',Sym2.eq_swap]
  · simp only [label,if_neg h]
    have he : row t j=j:=by simp [row,show j≠0 by omega,show ¬j≤t by omega]
    have he' : row t (j+1)=j+1:=by simp [row,show ¬j+1≤t by omega]
    simp [ZeroShiftMatching.edge,he,he']

-- Each selected row cut comes from a path-edge position of the prescribed parity.
theorem cut_path (L t:ℕ) (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (p b:Bool)
    (j:ℕ) (hj:j∈natCuts L t p b) :
    ∃ i, i<L-1 ∧ i%2=(if p then 1 else 0) ∧
      ZeroShiftMatching.edge t i=s(j,j+natStep t b) := by
  cases b
  · have hh : j∈BCut L t ∧ label t j=(if p then 1 else 0):=by simpa [natCuts] using hj
    have hmem:=hh.1
    simp only [BCut,mem_union,mem_Icc] at hmem
    have h1:1≤j:=by omega
    have hn:j≠t:=by omega
    have hb:=B_index t j ht h1 hn
    let i:=if j<t then t-j else j
    refine ⟨i,?_,hb.2.trans hh.2,?_⟩
    · unfold i;split <;> omega
    · simpa [i,natStep] using hb.1
  · cases p
    · have he:j=0:=by simpa [natCuts] using hj
      subst j
      refine ⟨0,by omega,rfl,?_⟩
      rw [ZeroShiftMatching.edge,(row_jump_first t (by omega)).1,(row_jump_first t (by omega)).2]
      simp [natStep]
    · have he:j=1:=by simpa [natCuts] using hj
      subst j
      refine ⟨t,by omega,ho,?_⟩
      rw [ZeroShiftMatching.edge,(row_jump_second t (by omega)).1,(row_jump_second t (by omega)).2]
      simp [natStep,Nat.add_comm]

theorem cut_pair_unique (L t:ℕ) (ht:3≤t) (hL:t+1<L) (ho:t%2=1) (p b c:Bool)
    (r s:ℕ) (hr:r∈natCuts L t p b) (hs:s∈natCuts L t p c)
    (z:ℕ) (hz:z=r∨z=r+natStep t b) (hz':z=s∨z=s+natStep t c) :
    b=c ∧ r=s := by
  obtain ⟨i,hi,hpi,hei⟩:=cut_path L t ht hL ho p b r hr
  obtain ⟨j,hj,hpj,hej⟩:=cut_path L t ht hL ho p c s hs
  have hmem : s(r,r+natStep t b)∈ZeroShiftMatching.pattern L t (if p then 1 else 0) :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hpi⟩,hei⟩
  have hmem' : s(s,s+natStep t c)∈ZeroShiftMatching.pattern L t (if p then 1 else 0) :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hpj⟩,hej⟩
  have he := ZeroShiftMatching.pattern_matching L t _ _ _ hmem hmem' z (Sym2.mem_iff.mpr hz) (Sym2.mem_iff.mpr hz')
  rcases (Sym2.mk_eq_mk_iff (p:=(r,r+natStep t b)) (q:=(s,s+natStep t c))).mp he with h|h
  · have hh:r=s:=congrArg Prod.fst h
    have hh':r+natStep t b=s+natStep t c:=congrArg Prod.snd h
    refine ⟨?_,hh⟩
    cases b <;> cases c <;> simp [natStep] at hh' ⊢ <;> omega
  · have h1:r=s+natStep t c:=congrArg Prod.fst h
    have h2:r+natStep t b=s:=congrArg Prod.snd h
    cases b <;> cases c <;> simp [natStep] at h1 h2 <;> omega

theorem matching (L t:ℕ) (ht:3≤t) (hL:t+1<L) (ho:t%2=1) :
    Matching (1:ZMod L) (t:ZMod L) (cuts L t) := by
  intro p b c r s hr hs hn
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hr
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hs
  have hbu:=natCut_bounds L t ht hL p b u hu
  have hbv:=natCut_bounds L t ht hL p c v hv
  apply disjoint_left.mpr
  intro z hz hz'
  simp only [rowPair,mem_insert,mem_singleton] at hz hz'
  have hstep (b:Bool) : step (1:ZMod L) (t:ZMod L) b=(natStep t b:ℕ) := by cases b <;> simp [step,natStep]
  rw [hstep,←Nat.cast_add] at hz
  rw [hstep,←Nat.cast_add] at hz'
  have hz0:z.val=u∨z.val=u+natStep t b:=by
    rcases hz with h|h
    · exact Or.inl (by rw [h,ZMod.val_natCast_of_lt hbu.1])
    · exact Or.inr (by rw [h,ZMod.val_natCast_of_lt hbu.2])
  have hz1:z.val=v∨z.val=v+natStep t c:=by
    rcases hz' with h|h
    · exact Or.inl (by rw [h,ZMod.val_natCast_of_lt hbv.1])
    · exact Or.inr (by rw [h,ZMod.val_natCast_of_lt hbv.2])
  obtain ⟨hbc,huv⟩:=cut_pair_unique L t ht hL ho p b c u v hu hv z.val hz0 hz1
  exact hn (Prod.ext hbc (congrArg (fun x:ℕ=>(x:ZMod L)) huv))

theorem disjointCuts (L t:ℕ) (ht:3≤t) (hL:t+1<L) : DisjointCuts (cuts L t) := by
  intro b
  apply disjoint_left.mpr
  intro r hr hs
  obtain ⟨u,hu,he⟩:=mem_image.mp hr
  obtain ⟨v,hv,hf⟩:=mem_image.mp hs
  have hbu:=natCut_bounds L t ht hL false b u hu
  have hbv:=natCut_bounds L t ht hL true b v hv
  have h:=congrArg ZMod.val (he.trans hf.symm)
  rw [ZMod.val_natCast_of_lt hbu.1,ZMod.val_natCast_of_lt hbv.1] at h
  subst v
  cases b <;> simp [natCuts] at hu hv <;> omega

#print axioms cut_path
#print axioms cut_pair_unique
#print axioms matching
#print axioms disjointCuts
end ZeroShiftCutSystem
