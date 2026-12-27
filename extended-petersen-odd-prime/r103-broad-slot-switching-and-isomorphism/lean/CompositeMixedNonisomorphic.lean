/- SPDX-License-Identifier: MIT -/
import CompositeIsomorphismQuotient

namespace CompositeMixedNonisomorphic
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG EvenEPG
open CompositeSafeSwapCount CompositeOddPowerSwapCount CompositeSignedEvenKey
open CompositeMixedActualFamily CompositeMixedMaskCount CompositeMixedCountArithmetic
open CompositeCompatibleSignedFamily CompositeIsomorphismQuotient

theorem safeLayer_admissible (h : ℕ) (hh:1 ≤ h) (T:Finset ℕ) :
    safeLayer h T⊆positiveLengths (4*(2*h)+1) ∧ (safeLayer h T).card=2*h := by
  unfold safeLayer slotLengthSet
  constructor
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact signedEvenDiff_positive h (subsetSwitch T) hh false i
  · rw [card_image_of_injective,card_univ,Fintype.card_fin]
    intro i j he
    exact congrArg Prod.snd (signedEvenDiff_injective h (subsetSwitch T) hh (a₁:=(false,i)) (a₂:=(false,j)) he)

theorem mixed_admissible_family (k : ℕ) (hk:32≤k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^(2*(k/16)-(if 3∣(4*k+1) then (k/16+1)/3 else 0)) ∧
      ∀ R∈F,R⊆positiveLengths (4*k+1) ∧ R.card=k ∧
        HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  have he := (mixedMasks_card k).symm.trans (mixedMasks_card_explicit k)
  by_cases hodd:k%2=1
  · refine ⟨mixedOddFamily k,(mixedOddFamily_card k).trans he,?_⟩
    intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have hA := mixedMasks_sound k T hT
    exact ⟨prescribedLengths_subset k (subsetSwitch T),prescribedLengths_card k (subsetSwitch T),
      compatible_odd_chromaticIndex k hk hodd T (allowed_compatible k T hA) (allowed_high k T hA)⟩
  · let h:=k/2
    have hh : 1≤h := by dsimp [h];omega
    have hk':k=2*h := by dsimp [h];omega
    rw [hk'] at ⊢ he
    refine ⟨mixedEvenFamily h,(mixedEvenFamily_card h hh).trans he,?_⟩
    intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have hA := mixedMasks_sound (2*h) T hT
    exact ⟨(safeLayer_admissible h hh T).1,(safeLayer_admissible h hh T).2,
      compatible_even_chromaticIndex h hh T (allowed_compatible (2*h) T hA) (allowed_high (2*h) T hA)⟩

/-- Actual graph family with pairwise nonisomorphic members, conditional
only on the cited multiplier-isomorphism classification at this order. -/
theorem mixed_nonisomorphic_count (k : ℕ) (hk:32≤k)
    (hr:HRMultiplierProperty (4*k+1) k) :
    ∃ G : Finset (Finset (ZMod (4*k+1))),
      (2^(2*(k/16)-(if 3∣(4*k+1) then (k/16+1)/3 else 0))+(4*k+1).totient-1)/(4*k+1).totient≤G.card ∧
      (∀ R∈G,R⊆positiveLengths (4*k+1) ∧ R.card=k ∧ HasChromaticIndex (extendedPetersen R) (2*k+1)) ∧
      ∀ R∈G,∀ S∈G,R≠S → ¬Nonempty (extendedPetersen R ≃g extendedPetersen S) := by
  obtain ⟨F,hF,hG⟩ := mixed_admissible_family k hk
  obtain ⟨G,hsub,hcard,hiso⟩ := distinct_iso_ceiling (n:=4*k+1) (by omega) (by omega) k hr F
    (fun R hR=>⟨(hG R hR).1,(hG R hR).2.1⟩)
  rw [hF] at hcard
  exact ⟨G,hcard,fun R hR=>hG R (hsub hR),hiso⟩

#print axioms safeLayer_admissible
#print axioms mixed_admissible_family
#print axioms mixed_nonisomorphic_count
end CompositeMixedNonisomorphic
