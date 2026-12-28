/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Card
namespace LabelledSwitch
open Finset

variable {E V:Type*} [DecidableEq E]

/-- Edge occurrences are arbitrary labels, not unordered endpoint sets.
Parallel edges produced temporarily by contraction keep their different labels. -/
def incident (ends:E→V→Bool) (A:Finset E) (v:V) : ℕ :=
  (A.filter fun e=>ends e v=true).card

def exchange (A X Y:Finset E) : Finset E := (A\X)∪Y

theorem exchange_partition (A B X Y:Finset E) (hdis:Disjoint A B)
    (hX:X⊆A) (hY:Y⊆B) :
    Disjoint (exchange A X Y) (exchange B Y X) ∧
    exchange A X Y ∪ exchange B Y X=A∪B := by
  constructor
  · apply disjoint_left.mpr
    intro e he hf
    simp only [exchange,mem_union,mem_sdiff] at he hf
    rcases he with ⟨ha,hnx⟩|hy <;> rcases hf with ⟨hb,hny⟩|hx
    · exact disjoint_left.mp hdis ha hb
    · exact hnx hx
    · exact hny hy
    · exact disjoint_left.mp hdis (hX hx) (hY hy)
  · ext e
    simp only [exchange,mem_union,mem_sdiff]
    constructor
    · rintro ((⟨ha,_⟩|hy)|(⟨hb,_⟩|hx))
      · exact Or.inl ha
      · exact Or.inr (hY hy)
      · exact Or.inr hb
      · exact Or.inl (hX hx)
    · intro he
      rcases he with ha|hb
      · by_cases hx:e∈X
        · exact Or.inr (Or.inr hx)
        · exact Or.inl (Or.inl ⟨ha,hx⟩)
      · by_cases hy:e∈Y
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (Or.inl ⟨hb,hy⟩)

theorem exchange_incident (ends:E→V→Bool) (A B X Y:Finset E)
    (hdis:Disjoint A B) (hX:X⊆A) (hY:Y⊆B)
    (hb:∀v,incident ends X v=incident ends Y v) :
    ∀v,incident ends (exchange A X Y) v=incident ends A v := by
  intro v
  let p:=fun e=>ends e v=true
  have hdis' : Disjoint (A.filter p \ X.filter p) (Y.filter p) := by
    apply disjoint_left.mpr
    intro e he hf
    exact disjoint_left.mp hdis
      (mem_filter.mp (mem_sdiff.mp he).1).1 (hY (mem_filter.mp hf).1)
  have hsub : X.filter p⊆A.filter p:=filter_subset_filter _ hX
  have hh := hb v
  change (X.filter p).card=(Y.filter p).card at hh
  unfold incident exchange
  change (((A\X)∪Y).filter p).card=(A.filter p).card
  have hFilt : (A\X).filter p = A.filter p \ X.filter p := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [filter_union,hFilt,card_union_of_disjoint hdis',card_sdiff_of_subset hsub,←hh]
  exact Nat.sub_add_cancel (card_le_card hsub)

theorem exchange_both_incident (ends:E→V→Bool) (A B X Y:Finset E)
    (hdis:Disjoint A B) (hX:X⊆A) (hY:Y⊆B)
    (hb:∀v,incident ends X v=incident ends Y v) :
    (∀v,incident ends (exchange A X Y) v=incident ends A v) ∧
    (∀v,incident ends (exchange B Y X) v=incident ends B v) := by
  exact ⟨exchange_incident ends A B X Y hdis hX hY hb,
    exchange_incident ends B A Y X hdis.symm hY hX (fun v=>(hb v).symm)⟩

theorem exchange_third (A B C X Y:Finset E)
    (hAC:Disjoint A C) (hBC:Disjoint B C) (hX:X⊆A) (hY:Y⊆B) :
    Disjoint (exchange A X Y) C ∧ Disjoint (exchange B Y X) C := by
  refine ⟨?_,?_⟩ <;> apply disjoint_left.mpr <;> intro e he hc <;>
    simp only [exchange,mem_union,mem_sdiff] at he
  · rcases he with ⟨ha,_⟩|hy
    · exact disjoint_left.mp hAC ha hc
    · exact disjoint_left.mp hBC (hY hy) hc
  · rcases he with ⟨hb,_⟩|hx
    · exact disjoint_left.mp hBC hb hc
    · exact disjoint_left.mp hAC (hX hx) hc

#print axioms exchange_partition
#print axioms exchange_incident
#print axioms exchange_both_incident
#print axioms exchange_third
end LabelledSwitch
