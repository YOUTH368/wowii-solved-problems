/- SPDX-License-Identifier: MIT -/
import GridFactorMembership
import LooseGridHorizontal
import GridKeyPreservation
namespace PureGadgetCuts
open Finset GridLabelRect GridLabelLegality GridKeyPreservation
variable {L:ℕ} [NeZero L]

abbrev Tag (L:ℕ) := Bool × (Fin 3→ZMod L)
def gadgets (T:List (Tag L)) := T.map Prod.snd
def tagged (T:List (Tag L)) (b:Bool) : Finset (Tag L) := T.toFinset.filter fun g=>g.1=b
def cuts (T:List (Tag L)) : CutSystem L :=
  fun p b=>(tagged T b).image fun g=>g.2 (if p then 1 else 0)

def Pure (B C:ZMod L) (T:List (Tag L)) : Prop :=
  ∀b f,(b,f)∈T→f 1=f 0+step B C b ∧ f 2=f 1+step B C b

omit [NeZero L] in
theorem mem_cuts (T:List (Tag L)) (p b:Bool) (r:ZMod L) :
    r∈cuts T p b ↔ ∃f,(b,f)∈T∧r=f (if p then 1 else 0) := by
  constructor
  · intro hr
    obtain ⟨⟨c,f⟩,hf,he⟩:=mem_image.mp hr
    obtain ⟨hm,hc⟩:=mem_filter.mp hf
    change c=b at hc
    subst c
    exact ⟨f,by simpa using hm,he.symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact mem_image.mpr ⟨(b,f),mem_filter.mpr ⟨by simpa using hf,rfl⟩,rfl⟩

omit [NeZero L] in
theorem mem_gadget (T:List (Tag L)) (b:Bool) (f:Fin 3→ZMod L) (h:(b,f)∈T) :
    f∈gadgets T := List.mem_map.mpr ⟨(b,f),h,rfl⟩

omit [NeZero L] in
theorem rowPair_sub (B C:ZMod L) (T:List (Tag L)) (hp:Pure B C T) (b p:Bool)
    (f:Fin 3→ZMod L) (hf:(b,f)∈T) :
    rowPair B C b (f (if p then 1 else 0))⊆LooseTreeConnectivity.starts f := by
  have hh:=hp b f hf
  cases p
  · intro x hx
    simp only [rowPair,mem_insert,mem_singleton] at hx
    rcases hx with rfl|hx
    · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨1,mem_univ _,hh.1.trans hx.symm⟩
  · intro x hx
    simp only [rowPair,if_true,mem_insert,mem_singleton] at hx
    rcases hx with rfl|hx
    · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨2,mem_univ _,hh.2.trans hx.symm⟩

omit [NeZero L] in
theorem color_unique (B C:ZMod L) (hne:B≠C) (T:List (Tag L)) (hp:Pure B C T)
    {b c:Bool} {f:Fin 3→ZMod L} (hb:(b,f)∈T) (hc:(c,f)∈T) : b=c := by
  have hh:=add_left_cancel ((hp b f hb).1.symm.trans (hp c f hc).1)
  cases b <;> cases c <;> simp [step,hne,Ne.symm hne] at hh ⊢

omit [NeZero L] in
theorem matching (B C:ZMod L) (hne:B≠C) (T:List (Tag L)) (hp:Pure B C T)
    (hG:LooseGridHorizontal.Good (gadgets T)) : Matching B C (cuts T) := by
  intro p b c r s hr hs hn
  obtain ⟨f,hf,rfl⟩:=(mem_cuts T p b r).mp hr
  obtain ⟨g,hg,rfl⟩:=(mem_cuts T p c s).mp hs
  have hfg:f≠g:=by
    intro he
    subst g
    exact hn (Prod.ext (color_unique B C hne T hp hf hg) rfl)
  exact Disjoint.mono (rowPair_sub B C T hp b p f hf) (rowPair_sub B C T hp c p g hg)
    (hG.2 f (mem_gadget T b f hf) g (mem_gadget T c g hg) hfg)

omit [NeZero L] in
theorem disjointCuts (T:List (Tag L)) (hG:LooseGridHorizontal.Good (gadgets T)) : DisjointCuts (cuts T) := by
  intro b
  apply disjoint_left.mpr
  intro r hr hs
  obtain ⟨f,hf,hr⟩:=(mem_cuts T false b r).mp hr
  obtain ⟨g,hg,hs⟩:=(mem_cuts T true b r).mp hs
  by_cases he:f=g
  · subst g
    have hh:f 0=f 1:=hr.symm.trans hs
    exact (by decide : (0:Fin 3)≠1) (hG.1 f (mem_gadget T b f hf) hh)
  · have h1:r∈LooseTreeConnectivity.starts f:=mem_image.mpr ⟨0,mem_univ _,hr.symm⟩
    have h2:r∈LooseTreeConnectivity.starts g:=mem_image.mpr ⟨1,mem_univ _,hs.symm⟩
    exact disjoint_left.mp (hG.2 f (mem_gadget T b f hf) g (mem_gadget T b g hg) he) h1 h2

omit [NeZero L] in
theorem budget (T:List (Tag L)) (h:2*T.length<L) :
    (allB (cuts T)).card+(allC (cuts T)).card<L := by
  have h0:(tagged T false).card+(tagged T true).card≤T.length:=by
    have hh:=card_filter_add_card_filter_not (s:=T.toFinset) (fun g:Tag L=>g.1=false)
    have he : T.toFinset.filter (fun g:Tag L=>¬g.1=false)=tagged T true:=by
      ext g;simp [tagged]
    rw [he] at hh
    exact hh.le.trans (List.toFinset_card_le _)
  have hB:(allB (cuts T)).card≤2*(tagged T false).card:=by
    exact (card_union_le _ _).trans (by
      have h1:=card_image_le (s:=tagged T false) (f:=fun g=>g.2 0)
      have h2:=card_image_le (s:=tagged T false) (f:=fun g=>g.2 1)
      change ((tagged T false).image (fun g=>g.2 0)).card+((tagged T false).image (fun g=>g.2 1)).card≤_
      omega)
  have hC:(allC (cuts T)).card≤2*(tagged T true).card:=by
    exact (card_union_le _ _).trans (by
      have h1:=card_image_le (s:=tagged T true) (f:=fun g=>g.2 0)
      have h2:=card_image_le (s:=tagged T true) (f:=fun g=>g.2 1)
      change ((tagged T true).image (fun g=>g.2 0)).card+((tagged T true).image (fun g=>g.2 1)).card≤_
      omega)
  omega

#print axioms matching
#print axioms disjointCuts
#print axioms budget
end PureGadgetCuts
