/- SPDX-License-Identifier: MIT -/
import CompositeMixedMaskCount

namespace CompositeWideRankMasks
open Finset CompositeMixedBlockBits CompositeMixedMaskCount CompositeWholeBlockRanks

def goodRanks (k : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (fun i=>k%2 < i ∧ i ≤ k ∧ ¬badBlock k ((k-i)/2))

def fullBadBlocks (k : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (range (k/2)).filter (fun j=>badBlock k j ∧ lower k j∈U ∧ upper k j∈U)

def wideSwitch (k : ℕ) (P : Finset ℕ×Finset ℕ) : Finset ℕ :=
  P.1 ∪ P.2.biUnion (rankBlock k)

def wideMasks (k : ℕ) (U : Finset ℕ) : Finset (Finset ℕ) :=
  ((goodRanks k U).powerset ×ˢ (fullBadBlocks k U).powerset).image (wideSwitch k)

theorem goodRanks_mem (k : ℕ) (U : Finset ℕ) (i : ℕ) :
    i∈goodRanks k U ↔ i∈U ∧ k%2 < i ∧ i ≤ k ∧ ¬badBlock k ((k-i)/2) := by simp [goodRanks]

theorem fullBadBlocks_mem (k : ℕ) (U : Finset ℕ) (j : ℕ) :
    j∈fullBadBlocks k U ↔ j < k/2 ∧ badBlock k j ∧ lower k j∈U ∧ upper k j∈U := by simp [fullBadBlocks]

theorem badBlock_ranks_mem (k : ℕ) (U : Finset ℕ) (j : ℕ)
    (hj : j∈fullBadBlocks k U) (i : ℕ) (hi : i∈rankBlock k j) :
    i∈U ∧ k%2 < i ∧ i ≤ k ∧ badBlock k ((k-i)/2) := by
  obtain ⟨h1,h2,h3,h4⟩ := (fullBadBlocks_mem k U j).mp hj
  obtain ⟨h5,h6,h7⟩ := rankBlock_sound k j i h1 hi
  refine ⟨?_,h5,h6,by rw [h7]; exact h2⟩
  simp only [rankBlock,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact h3
  · exact h4

theorem wideSwitch_support (k : ℕ) (U : Finset ℕ) (P : Finset ℕ×Finset ℕ)
    (hS : P.1⊆goodRanks k U) (hB : P.2⊆fullBadBlocks k U) (i : ℕ)
    (hi : i∈wideSwitch k P) : i∈U ∧ k%2 < i ∧ i ≤ k := by
  rw [wideSwitch,mem_union] at hi
  rcases hi with hi|hi
  · exact ⟨((goodRanks_mem k U i).mp (hS hi)).1,
      ((goodRanks_mem k U i).mp (hS hi)).2.1,((goodRanks_mem k U i).mp (hS hi)).2.2.1⟩
  · obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    have h := badBlock_ranks_mem k U j (hB hj) i hij
    exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem wideSwitch_good (k : ℕ) (U : Finset ℕ) (P : Finset ℕ×Finset ℕ)
    (_hS : P.1⊆goodRanks k U) (hB : P.2⊆fullBadBlocks k U)
    (i : ℕ) (hi : i∈goodRanks k U) :
    i∈wideSwitch k P ↔ i∈P.1 := by
  constructor
  · intro h
    rw [wideSwitch,mem_union] at h
    rcases h with h|h
    · exact h
    · obtain ⟨j,hj,hij⟩ := mem_biUnion.mp h
      exact False.elim (((goodRanks_mem k U i).mp hi).2.2.2
        (badBlock_ranks_mem k U j (hB hj) i hij).2.2.2)
  · exact mem_union_left _

theorem wideSwitch_bad (k : ℕ) (U : Finset ℕ) (P : Finset ℕ×Finset ℕ)
    (hS : P.1⊆goodRanks k U) (hB : P.2⊆fullBadBlocks k U)
    (j i : ℕ) (hj : j < k/2) (hb : badBlock k j) (hi : i∈rankBlock k j) :
    i∈wideSwitch k P ↔ j∈P.2 := by
  have hindex := (rankBlock_sound k j i hj hi).2.2
  constructor
  · intro h
    rw [wideSwitch,mem_union] at h
    rcases h with h|h
    · have hn := ((goodRanks_mem k U i).mp (hS h)).2.2.2
      rw [hindex] at hn
      exact False.elim (hn hb)
    · obtain ⟨l,hl,hil⟩ := mem_biUnion.mp h
      have hl' := ((fullBadBlocks_mem k U l).mp (hB hl)).1
      have he := (rankBlock_sound k l i hl' hil).2.2
      have hlj : l=j := he.symm.trans hindex
      exact hlj ▸ hl
  · intro h
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,h,hi⟩)

theorem wideMasks_sound (k : ℕ) (U T : Finset ℕ) (hT : T∈wideMasks k U) :
    (∀ i∈T,i∈U ∧ k%2 < i ∧ i ≤ k) ∧
    ∀ j < k/2,badBlock k j→(lower k j∈T ↔ upper k j∈T) := by
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
  obtain ⟨hS,hB⟩ := mem_product.mp hP
  have hs := mem_powerset.mp hS
  have hb := mem_powerset.mp hB
  refine ⟨wideSwitch_support k U P hs hb,?_⟩
  intro j hj hbad
  rw [wideSwitch_bad k U P hs hb j _ hj hbad (lower_mem_block k j),
      wideSwitch_bad k U P hs hb j _ hj hbad (upper_mem_block k j)]

theorem wideSwitch_injective (k : ℕ) (U : Finset ℕ) :
    Set.InjOn (wideSwitch k) ↑((goodRanks k U).powerset ×ˢ (fullBadBlocks k U).powerset) := by
  intro P hP Q hQ he
  obtain ⟨hPS,hPB⟩ := mem_product.mp hP
  obtain ⟨hQS,hQB⟩ := mem_product.mp hQ
  have ps := mem_powerset.mp hPS
  have pb := mem_powerset.mp hPB
  have qs := mem_powerset.mp hQS
  have qb := mem_powerset.mp hQB
  apply Prod.ext
  · ext i
    by_cases hi : i∈goodRanks k U
    · rw [←wideSwitch_good k U P ps pb i hi,←wideSwitch_good k U Q qs qb i hi,he]
    · exact iff_of_false (fun h=>hi (ps h)) (fun h=>hi (qs h))
  · ext j
    by_cases hj : j∈fullBadBlocks k U
    · obtain ⟨hj',hb,_,_⟩ := (fullBadBlocks_mem k U j).mp hj
      rw [←wideSwitch_bad k U P ps pb j _ hj' hb (lower_mem_block k j),
        ←wideSwitch_bad k U Q qs qb j _ hj' hb (lower_mem_block k j),he]
    · exact iff_of_false (fun h=>hj (pb h)) (fun h=>hj (qb h))

theorem wideMasks_card (k : ℕ) (U : Finset ℕ) :
    (wideMasks k U).card=2^((goodRanks k U).card+(fullBadBlocks k U).card) := by
  rw [wideMasks,card_image_of_injOn (wideSwitch_injective k U),card_product,card_powerset,card_powerset,pow_add]

#print axioms goodRanks_mem
#print axioms fullBadBlocks_mem
#print axioms badBlock_ranks_mem
#print axioms wideSwitch_support
#print axioms wideSwitch_good
#print axioms wideSwitch_bad
#print axioms wideMasks_sound
#print axioms wideSwitch_injective
#print axioms wideMasks_card
end CompositeWideRankMasks
