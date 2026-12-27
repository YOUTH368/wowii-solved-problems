/- SPDX-License-Identifier: MIT -/
import CompositeCompatibleSignedFamily
import CompositeMixedMaskCount

namespace CompositeMixedActualFamily
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeWholeBlockRanks CompositeCompatibleKeyedLayer CompositeCompatibleSignedFamily
open CompositeMixedBlockBits CompositeMixedMaskCount CompositeSafeSwapCount CompositeOddPowerSwapCount
noncomputable section

theorem allowed_high (k : ℕ) (T : Finset ℕ) (hT : AllowedMixed k T) : HighMask k T :=
  mixedMask_high k T hT

theorem allowed_compatible (k : ℕ) (T : Finset ℕ) (hT : AllowedMixed k T) :
    BlockCompatible k T := by
  intro j hj b
  exact mixed_block_compatible k j T hj (mixedMask_pair k T hT j hj) b

theorem allowed_subset (k : ℕ) (T : Finset ℕ) (hT : AllowedMixed k T) :
    T⊆Icc 1 k := fun i hi=>mem_Icc.mpr ⟨(allowed_high k T hT i hi).1,(allowed_high k T hT i hi).2.1⟩

def mixedEvenFamily (h : ℕ) : Finset (Finset (ZMod (4*(2*h)+1))) :=
  (mixedMasks (2*h)).image (safeLayer h)

def mixedOddFamily (k : ℕ) : Finset (Finset (ZMod (4*k+1))) :=
  (mixedMasks k).image (oddSafeLayer k)

theorem mixedEvenFamily_card (h : ℕ) (hh : 1 ≤ h) :
    (mixedEvenFamily h).card=2^(2*h/16+(goodBlocks (2*h)).card) := by
  unfold mixedEvenFamily
  rw [card_image_of_injOn,mixedMasks_card]
  intro T hT U hU he
  exact safeLayer_injOn_powerset h (Icc 1 (2*h)) hh (fun a ha=>mem_Icc.mp ha)
    (mem_powerset.mpr (allowed_subset (2*h) T (mixedMasks_sound (2*h) T hT)))
    (mem_powerset.mpr (allowed_subset (2*h) U (mixedMasks_sound (2*h) U hU))) he

theorem mixedOddFamily_card (k : ℕ) :
    (mixedOddFamily k).card=2^(k/16+(goodBlocks k).card) := by
  unfold mixedOddFamily
  rw [card_image_of_injOn,mixedMasks_card]
  intro T hT U hU he
  exact oddSafeLayer_injOn_powerset k (Icc 1 k) (fun a ha=>mem_Icc.mp ha)
    (mem_powerset.mpr (allowed_subset k T (mixedMasks_sound k T hT)))
    (mem_powerset.mpr (allowed_subset k U (mixedMasks_sound k U hU))) he

/-- All independently allowed mixed block bits produce actual graphs
of optimal chromatic index. BFM is already internally proved. -/
theorem mixed_block_actual_family (k : ℕ) (hk : 32 ≤ k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^(k/16+(goodBlocks k).card) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  by_cases hodd : k%2=1
  · refine ⟨mixedOddFamily k,mixedOddFamily_card k,?_⟩
    intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have hA := mixedMasks_sound k T hT
    exact compatible_odd_chromaticIndex k hk hodd T (allowed_compatible k T hA) (allowed_high k T hA)
  · let h:=k/2
    have hh : 1 ≤ h := by dsimp [h]; omega
    have he : k=2*h := by dsimp [h]; omega
    rw [he] at ⊢
    refine ⟨mixedEvenFamily h,mixedEvenFamily_card h hh,?_⟩
    intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have hA := mixedMasks_sound (2*h) T hT
    exact compatible_even_chromaticIndex h hh T (allowed_compatible (2*h) T hA) (allowed_high (2*h) T hA)

#print axioms allowed_high
#print axioms allowed_compatible
#print axioms allowed_subset
#print axioms mixedEvenFamily_card
#print axioms mixedOddFamily_card
#print axioms mixed_block_actual_family
end
end CompositeMixedActualFamily
