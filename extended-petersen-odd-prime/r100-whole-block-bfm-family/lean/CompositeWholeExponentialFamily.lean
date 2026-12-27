/- SPDX-License-Identifier: MIT -/
import CompositeWholeSignedFamily

namespace CompositeWholeExponentialFamily
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeWholeBlockRanks CompositeWholeSignedFamily CompositePairCycles
open CompositeSafeSwapCount CompositeOddPowerSwapCount CompositeParityMatchingEPG
open CompositeSignedEvenKey CompositeDefaultEvenKey CompositeOddPowerEPG CompositePrimeSquareEPG
noncomputable section

def wholeEvenFamily (h : ℕ) : Finset (Finset (ZMod (4*(2*h)+1))) :=
    ((range (2*h/16)).powerset).image (fun T=>safeLayer h (blockSwitch (2*h) T))

def wholeOddFamily (k : ℕ) : Finset (Finset (ZMod (4*k+1))) :=
    ((range (k/16)).powerset).image (fun T=>oddSafeLayer k (blockSwitch k T))

theorem blockSwitch_subset (k : ℕ) (T : Finset ℕ) (hT : T∈(range (k/16)).powerset) :
    blockSwitch k T⊆Icc 1 k := by
  intro i hi
  obtain ⟨h1,h2,_⟩ := blockSwitch_high k T (mem_powerset.mp hT) i hi
  exact mem_Icc.mpr ⟨h1,h2⟩

theorem wholeEvenFamily_card (h : ℕ) (hh : 1 ≤ h) :
    (wholeEvenFamily h).card=2^(2*h/16) := by
  unfold wholeEvenFamily
  rw [card_image_of_injOn,card_powerset,card_range]
  intro T hT U hU he
  have he' := safeLayer_injOn_powerset h (Icc 1 (2*h)) hh (fun a ha=>mem_Icc.mp ha)
    (mem_powerset.mpr (blockSwitch_subset (2*h) T hT))
    (mem_powerset.mpr (blockSwitch_subset (2*h) U hU)) he
  exact blockSwitch_injOn (2*h) hT hU he'

theorem wholeOddFamily_card (k : ℕ) : (wholeOddFamily k).card=2^(k/16) := by
  unfold wholeOddFamily
  rw [card_image_of_injOn,card_powerset,card_range]
  intro T hT U hU he
  have he' := oddSafeLayer_injOn_powerset k (Icc 1 k) (fun a ha=>mem_Icc.mp ha)
    (mem_powerset.mpr (blockSwitch_subset k T hT))
    (mem_powerset.mpr (blockSwitch_subset k U hU)) he
  exact blockSwitch_injOn k hT hU he'

/-- Uniform literal connection-set family at every modulus 4k+1,
independent of prime support or totient density. The only external
premise is the classical BFM theorem at this modulus. -/
theorem whole_block_exponential (k : ℕ) (hk : 32 ≤ k) (bfm : BFMAt k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^((4*k+1)/64) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  have he : (4*k+1)/64=k/16 := by omega
  rw [he]
  by_cases hodd : k%2=1
  · refine ⟨wholeOddFamily k,wholeOddFamily_card k,?_⟩
    intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    exact whole_odd_chromaticIndex k hk hodd bfm T (mem_powerset.mp hT)
  · let h:=k/2
    have hh : 1 ≤ h := by dsimp [h]; omega
    have hek : k=2*h := by dsimp [h]; omega
    rw [hek] at bfm ⊢
    refine ⟨wholeEvenFamily h,wholeEvenFamily_card h hh,?_⟩
    intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    exact whole_even_chromaticIndex h hh bfm T (mem_powerset.mp hT)

theorem empty_blockSwitch (k : ℕ) : blockSwitch k ∅=∅ := by simp [blockSwitch]

theorem empty_subsetSwitch : subsetSwitch ∅=(fun _=>false) := by
  funext a
  simp [subsetSwitch]

theorem default_even_eq (h : ℕ) (hh : 1 ≤ h) :
    safeLayer h (blockSwitch (2*h) ∅)=oddFoldedLengths (2*h) := by
  rw [empty_blockSwitch,safeLayer,empty_subsetSwitch]
  have he : signedEvenDiff h (fun _=>false) false=defaultEvenDiff h false := by
    funext i
    rw [signedEvenDiff_switch]
    rfl
  rw [he,oddFoldedLengths,←square_default_odd_lengths h hh]

theorem default_odd_eq (k : ℕ) :
    oddSafeLayer k (blockSwitch k ∅)=oddFoldedLengths k := by
  rw [empty_blockSwitch,oddSafeLayer,empty_subsetSwitch]
  let order : ℤ→ℤ := id
  have ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)) :=
    ⟨fun _ hx=>hx,fun _ _ _ _ h=>h,fun x hx=>⟨x,hx,rfl⟩⟩
  rw [←sideDiffs_eq_prescribed (fun _=>false) ord,oddFoldedLengths,
      ←order_default_odd_lengths k order ord]
  rfl

theorem whole_default_chromaticIndex (k : ℕ) (hk : 2 ≤ k) (bfm : BFMAt k) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  by_cases hodd : k%2=1
  · rw [←default_odd_eq k]
    apply whole_odd_allowed_chromaticIndex k (by omega) hodd bfm ∅ (by simp)
    simp [empty_blockSwitch]
  · let h:=k/2
    have hh : 1 ≤ h := by dsimp [h]; omega
    have hek : k=2*h := by dsimp [h]; omega
    rw [hek] at bfm ⊢
    rw [←default_even_eq h hh]
    exact whole_even_chromaticIndex h hh bfm ∅ (by simp)

#print axioms blockSwitch_subset
#print axioms wholeEvenFamily_card
#print axioms wholeOddFamily_card
#print axioms whole_block_exponential
#print axioms empty_blockSwitch
#print axioms empty_subsetSwitch
#print axioms default_even_eq
#print axioms default_odd_eq
#print axioms whole_default_chromaticIndex
end
end CompositeWholeExponentialFamily
