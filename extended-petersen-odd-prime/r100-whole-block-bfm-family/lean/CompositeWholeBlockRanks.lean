/- SPDX-License-Identifier: MIT -/
import CompositeIsolatedReserve

namespace CompositeWholeBlockRanks
open Finset CompositeIsolatedReserve

def rankBlock (k j : ℕ) : Finset ℕ := {k-2*j-1,k-2*j}
def blockSwitch (k : ℕ) (T : Finset ℕ) : Finset ℕ := T.biUnion (rankBlock k)

theorem rankBlock_sound (k j i : ℕ) (hj : j < k/2) (hi : i∈rankBlock k j) :
    k%2 < i ∧ i ≤ k ∧ (k-i)/2=j := by
  simp only [rankBlock,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl  <;> omega

theorem rankBlock_card (k j : ℕ) (hj : j < k/2) : (rankBlock k j).card=2 := by
  have h : k-2*j-1  ≠  k-2*j := by omega
  simp [rankBlock,h]

theorem rankBlock_disjoint (k i j : ℕ) (hi:i < k/2) (hj:j < k/2) (hne:i ≠ j) :
    Disjoint (rankBlock k i) (rankBlock k j) := by
  apply disjoint_left.mpr
  intro x hxi hxj
  exact hne ((rankBlock_sound k i x hi hxi).2.2.symm.trans (rankBlock_sound k j x hj hxj).2.2)

theorem rankBlock_covers (k i : ℕ) :
    (∃ j < k/2, i∈rankBlock k j) ↔ k%2 < i ∧ i ≤ k := by
  constructor
  · rintro ⟨j,hj,hi⟩
    exact ⟨(rankBlock_sound k j i hj hi).1,(rankBlock_sound k j i hj hi).2.1⟩
  · intro hi
    refine ⟨(k-i)/2,by omega,?_⟩
    simp only [rankBlock,mem_insert,mem_singleton]
    omega

theorem rankBlock_high (k j i : ℕ) (hj : j < k/16) (hi : i∈rankBlock k j) :
    1 ≤ i ∧ i ≤ k ∧ 7*k < 8*i := by
  simp only [rankBlock,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl  <;> omega

theorem blockSwitch_whole (k : ℕ) (T : Finset ℕ) (hT:T ⊆ range (k/16))
    (j i : ℕ) (hj:j < k/2) (hi:i∈rankBlock k j) :
    i∈blockSwitch k T ↔ j∈T := by
  constructor
  · intro him
    obtain ⟨l,hl,hil⟩ := mem_biUnion.mp him
    have hl' : l < k/16 := mem_range.mp (hT hl)
    have h1 := (rankBlock_sound k l i (by omega) hil).2.2
    have h2 := (rankBlock_sound k j i hj hi).2.2
    rwa [←h2.symm.trans h1] at hl
  · intro hjT
    exact mem_biUnion.mpr ⟨j,hjT,hi⟩

theorem blockSwitch_injOn (k : ℕ) : Set.InjOn (blockSwitch k) (↑(range (k/16)).powerset : Set (Finset ℕ)) := by
  intro T hT U hU he
  have ht := mem_powerset.mp hT
  have hu := mem_powerset.mp hU
  ext j
  constructor
  · intro hj
    have hj' : j < k/16 := mem_range.mp (ht hj)
    have hm : k-2*j∈rankBlock k j := by simp [rankBlock]
    exact (blockSwitch_whole k U hu j _ (by omega) hm).mp (he ▸ (blockSwitch_whole k T ht j _ (by omega) hm).mpr hj)
  · intro hj
    have hj' : j < k/16 := mem_range.mp (hu hj)
    have hm : k-2*j∈rankBlock k j := by simp [rankBlock]
    exact (blockSwitch_whole k T ht j _ (by omega) hm).mp (he.symm ▸ (blockSwitch_whole k U hu j _ (by omega) hm).mpr hj)

theorem blockSwitch_count (k : ℕ) :
    (((range (k/16)).powerset).image (blockSwitch k)).card=2^(k/16) := by
  rw [card_image_of_injOn (blockSwitch_injOn k),card_powerset,card_range]

theorem blockSwitch_high (k : ℕ) (T : Finset ℕ) (hT:T ⊆ range (k/16)) (i : ℕ)
    (hi:i∈blockSwitch k T) : 1 ≤ i ∧ i ≤ k ∧ 7*k < 8*i := by
  obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
  exact rankBlock_high k j i (mem_range.mp (hT hj)) hi

/-- When both ranks receive the same switch choice, actual consecutive
folded lengths retain coprime combined gcd in either resulting layer. -/
theorem whole_block_coprime (k j b : ℕ) (hj:j < k/2) (hb:b ≤ 1) :
    Nat.gcd (4*k+1) (Nat.gcd (2*(k-2*j-1)-b) (2*(k-2*j)-b))=1 := by
  exact pair_folded_coprime k (k-2*j-1) (k-2*j) b (by omega) (by omega) (by omega) hb

#print axioms rankBlock_sound
#print axioms rankBlock_card
#print axioms rankBlock_disjoint
#print axioms rankBlock_covers
#print axioms rankBlock_high
#print axioms blockSwitch_whole
#print axioms blockSwitch_injOn
#print axioms blockSwitch_count
#print axioms blockSwitch_high
#print axioms whole_block_coprime
end CompositeWholeBlockRanks
