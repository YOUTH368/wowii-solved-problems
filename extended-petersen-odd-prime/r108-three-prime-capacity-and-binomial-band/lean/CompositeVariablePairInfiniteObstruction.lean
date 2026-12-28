/- SPDX-License-Identifier: MIT -/
import InfiniteOddCapacityFailure
import InfiniteEvenCapacityFailure
import CompositeVariablePairGraph

namespace CompositeVariablePairInfiniteObstruction
open Finset CompositeVariablePairCapacity CompositeVariablePairGraph

theorem odd_actual_lengths (t : ℕ) :
    oddLayerSet (InfiniteOddCapacityFailure.k t) (InfiniteOddCapacityFailure.oddMask t) false =
      InfiniteOddCapacityFailure.oddNatural t := by
  unfold oddLayerSet InfiniteOddCapacityFailure.oddNatural
  congr 1
  funext i
  by_cases hi : i∈InfiniteOddCapacityFailure.oddMask t <;>
    simp [CompositeIsolatedRankLayers.switchedLength, InfiniteOddCapacityFailure.rankLen, hi]

theorem even_actual_lengths (t : ℕ) :
    evenLayerSet (InfiniteEvenCapacityFailure.h t)
      (CompositeSafeSwapCount.subsetSwitch (InfiniteEvenCapacityFailure.gainMask t)) false =
        InfiniteEvenCapacityFailure.evenNatural t := by
  let h := InfiniteEvenCapacityFailure.h t
  have hS : InfiniteEvenCapacityFailure.gainSlots t⊆range (2*h) := by
    intro j hj
    have hh := InfiniteEvenCapacityFailure.gain_free t j hj
    unfold EvenFreeSlotMasks.freeSlot at hh
    exact mem_range.mpr (by dsimp [h]; omega)
  have hlen (i : Fin (2*h)) :
      (CompositeSignedEvenKey.signedEvenDiff h
        (CompositeSafeSwapCount.subsetSwitch (InfiniteEvenCapacityFailure.gainMask t)) false i).val =
          InfiniteEvenCapacityFailure.len t i.val := by
    have hh : 1≤h := by dsimp [h,InfiniteEvenCapacityFailure.h]; omega
    rw [CompositeEvenSlotCriterion.slot_value_nat h hh]
    have hM := EvenFreeSlotMasks.rank_mem_iff h i.val (InfiniteEvenCapacityFailure.gainSlots t) i.isLt hS
    have he : (CompositeEvenSlotCriterion.slotRank h i.val) =
        EvenFreeSlotMasks.slotRank h i.val := rfl
    have hm : (CompositeEvenSlotCriterion.slotRank h i.val)∈InfiniteEvenCapacityFailure.gainMask t ↔
        i.val∈InfiniteEvenCapacityFailure.gainSlots t := by
      rw [he]
      exact hM
    unfold CompositeSafeSwapCount.subsetSwitch LowerSlotCompatibility.pick InfiniteEvenCapacityFailure.len
    by_cases hi : i.val∈InfiniteEvenCapacityFailure.gainSlots t <;> simp [hm,hi,h]
  ext a
  simp only [evenLayerSet,layerLengths,InfiniteEvenCapacityFailure.evenNatural,mem_image,mem_univ,true_and,mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,(hlen i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,hlen ⟨i,hi⟩⟩

/-- These actual admissible keys cannot be completed through the variable
coprime-pair method in their given layer, even when pairings vary independently.
No claim is made that their graphs have chromatic index above the degree. -/
theorem odd_actual_obstruction (t : ℕ) :
    (InfiniteOddCapacityFailure.oddMask t⊆CompositeWideAllowedRanks.oddAllowedRanks
      (InfiniteOddCapacityFailure.k t)) ∧
    ¬CoprimeGrouping (4*InfiniteOddCapacityFailure.k t+1)
      (oddLayerSet (InfiniteOddCapacityFailure.k t) (InfiniteOddCapacityFailure.oddMask t) false) := by
  rw [odd_actual_lengths]
  exact ⟨InfiniteOddCapacityFailure.oddMask_allowed t, InfiniteOddCapacityFailure.odd_no_grouping t⟩

theorem even_actual_obstruction (t : ℕ) :
    EvenEPG.admissibleDependent (InfiniteEvenCapacityFailure.h t)
      (CompositeSafeSwapCount.subsetSwitch (InfiniteEvenCapacityFailure.gainMask t)) ∧
    ¬CoprimeGrouping (4*(2*InfiniteEvenCapacityFailure.h t)+1)
      (evenLayerSet (InfiniteEvenCapacityFailure.h t)
        (CompositeSafeSwapCount.subsetSwitch (InfiniteEvenCapacityFailure.gainMask t)) false) := by
  rw [even_actual_lengths,show 4*(2*InfiniteEvenCapacityFailure.h t)+1 =
      8*InfiniteEvenCapacityFailure.h t+1 by omega]
  exact ⟨InfiniteEvenCapacityFailure.gain_mask_admissible t, InfiniteEvenCapacityFailure.even_no_grouping t⟩

#print axioms odd_actual_lengths
#print axioms even_actual_lengths
#print axioms odd_actual_obstruction
#print axioms even_actual_obstruction
end CompositeVariablePairInfiniteObstruction
