/- SPDX-License-Identifier: MIT -/
import CompositeWideAllowedRanks
import CompositeBroadSignedFamily

namespace CompositeWideRankGraph
open Finset EPGGraph EPGHole EPGGeneral OddEPG EvenEPG
open CompositeWideRankMasks CompositeWideMaskBounds CompositeWideAllowedRanks
open CompositeMixedBlockBits CompositeMixedMaskCount CompositeCompatibleKeyedLayer CompositeBroadSignedFamily
open CompositeSafeSwapCount CompositeOddPowerSwapCount

noncomputable section

theorem wideMasks_compatible (k : ℕ) (U T : Finset ℕ) (hT : T∈wideMasks k U) :
    BlockCompatible k T := by
  intro j hj b
  apply mixed_block_compatible k j T hj _ b
  exact (wideMasks_sound k U T hT).2 j hj

theorem wideMasks_subset (k : ℕ) (U T : Finset ℕ) (hT : T∈wideMasks k U) :
    T⊆Icc 1 k := by
  intro i hi
  obtain ⟨_,h1,h2⟩ := (wideMasks_sound k U T hT).1 i hi
  exact mem_Icc.mpr ⟨by omega,h2⟩

def wideOddFamily (k : ℕ) : Finset (Finset (ZMod (4*k+1))) :=
  (wideMasks k (oddAllowedRanks k)).image (oddSafeLayer k)

def wideEvenFamily (h : ℕ) : Finset (Finset (ZMod (4*(2*h)+1))) :=
  (wideMasks (2*h) (evenAllowedRanks h)).image (safeLayer h)

theorem wide_odd_count (k : ℕ) :
    (wideOddFamily k).card=2^((goodRanks k (oddAllowedRanks k)).card+(fullBadBlocks k (oddAllowedRanks k)).card) := by
  unfold wideOddFamily
  rw [card_image_of_injOn,wideMasks_card]
  intro T hT U hU he
  exact oddSafeLayer_injOn_powerset k (Icc 1 k) (fun a ha=>mem_Icc.mp ha)
    (mem_powerset.mpr (wideMasks_subset k (oddAllowedRanks k) T hT))
    (mem_powerset.mpr (wideMasks_subset k (oddAllowedRanks k) U hU)) he

theorem wide_even_count (h : ℕ) (hh : 1 ≤ h) :
    (wideEvenFamily h).card=2^((goodRanks (2*h) (evenAllowedRanks h)).card+(fullBadBlocks (2*h) (evenAllowedRanks h)).card) := by
  unfold wideEvenFamily
  rw [card_image_of_injOn,wideMasks_card]
  intro T hT U hU he
  exact safeLayer_injOn_powerset h (Icc 1 (2*h)) hh (fun a ha=>mem_Icc.mp ha)
    (mem_powerset.mpr (wideMasks_subset (2*h) (evenAllowedRanks h) T hT))
    (mem_powerset.mpr (wideMasks_subset (2*h) (evenAllowedRanks h) U hU)) he

theorem wide_odd_actual (k : ℕ) (hk : 3 ≤ k) (hodd : k%2=1) :
    ∀ R∈wideOddFamily k, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  classical
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  have hs := (wideMasks_sound k (oddAllowedRanks k) T hT).1
  apply broad_odd_actual k hk hodd T (wideMasks_compatible k _ T hT)
  · intro hi; have := hs 0 hi; omega
  · intro hi; have := (hs 1 hi).2.1; omega
  · intro i hi
    exact (mem_filter.mp (hs i hi).1).2

theorem wide_even_actual (h : ℕ) (hh : 1 ≤ h) :
    ∀ R∈wideEvenFamily h, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  have hs := (wideMasks_sound (2*h) (evenAllowedRanks h) T hT).1
  apply broad_even_upper_actual h hh T (wideMasks_compatible (2*h) _ T hT)
  · intro hi
    have h1 := (mem_Icc.mp (mem_filter.mp (hs 1 hi).1).1).1
    omega
  · intro i hi
    obtain ⟨he,h3⟩ := mem_filter.mp (hs i hi).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp he
    exact ⟨by omega,h2,h3⟩

theorem wide_odd_graph_lower (k : ℕ) (hk : 3 ≤ k) (hodd : k%2=1) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      2^(2*((k-1)/3)-badQuota k ((k-1)/3)-4) ≤ F.card ∧
      ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  refine ⟨wideOddFamily k,?_,wide_odd_actual k hk hodd⟩
  rw [wide_odd_count]
  exact Nat.pow_le_pow_right (by decide) (odd_exponent_lower k hk hodd)

theorem wide_even_graph_lower (h : ℕ) (hh : 1 ≤ h) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      2^(2*(h/3)-badQuota (2*h) (h/3)) ≤ F.card ∧
      ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  refine ⟨wideEvenFamily h,?_,wide_even_actual h hh⟩
  rw [wide_even_count h hh]
  exact Nat.pow_le_pow_right (by decide) (even_exponent_lower h hh)

#print axioms wideMasks_compatible
#print axioms wideMasks_subset
#print axioms wide_odd_count
#print axioms wide_even_count
#print axioms wide_odd_actual
#print axioms wide_even_actual
#print axioms wide_odd_graph_lower
#print axioms wide_even_graph_lower
end
end CompositeWideRankGraph
