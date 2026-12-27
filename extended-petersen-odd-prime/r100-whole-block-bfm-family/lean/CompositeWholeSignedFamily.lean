/- SPDX-License-Identifier: MIT -/
import CompositeWholeBlockKeyedLayer
import CompositeSignedLayerImages
import CompositeGeneralReserveFamily

namespace CompositeWholeSignedFamily
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeWholeBlockRanks CompositeWholeBlockKeyedLayer CompositeIsolatedRankLayers
open CompositePairCycles CompositeSignedLayerImages CompositeSafeSwapCount CompositeOddPowerSwapCount
open CompositeGeneralReserveFamily CompositeSignedEvenKey CompositeDefaultEvenKey
open CompositeParityMatchingEPG CompositeOddPowerEPG

theorem blockSwitch_no_zero (k : ℕ) (T : Finset ℕ) (hT : T⊆range (k/16)) :
    0∉blockSwitch k T := by
  intro h
  have hh := blockSwitch_high k T hT 0 h
  omega

theorem whole_even_chromaticIndex (h : ℕ) (hh : 1≤h) (bfm : BFMAt (2*h))
    (T : Finset ℕ) (hT : T⊆range (2*h/16)) :
    HasChromaticIndex (extendedPetersen (safeLayer h (blockSwitch (2*h) T))) (2*(2*h)+1) := by
  let U:=blockSwitch (2*h) T
  let sw:=subsetSwitch U
  have hs : ∀ i∈U,h < i := by
    intro i hi
    have hh := blockSwitch_high (2*h) T hT i hi
    omega
  have had : admissible h sw := by
    intro a ha
    have ht : 0 ≤ a ∧ a.toNat∈U := of_decide_eq_true ha
    obtain ⟨h1,h2,h3⟩ := blockSwitch_high (2*h) T hT a.toNat ht.2
    left
    omega
  have he : rankSwitch U=sw := rankSwitch_eq_subsetSwitch U (blockSwitch_no_zero (2*h) T hT)
  have hL b := even_layer_image h U hh hs b
  rw [he] at hL
  change HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) _
  exact whole_rainbow_chromaticIndex (2*h) (by omega) bfm T hT (signedEvenDiff h sw)
    hL (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh)
    (signedEvenDiff_surj h sw hh) (signedEvenLabel h sw)
    (signedEvenLabel_injective h sw hh had) (signedEven_key h sw hh had)

theorem whole_order_chromaticIndex (k : ℕ) (hk : 0<k) (bfm : BFMAt k)
    (T : Finset ℕ) (hT : T⊆range (k/16))
    (order : ℤ→ℤ) (ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (f : Fin (2*k)→ZMod (4*k+1)) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (slotDiff k order (subsetSwitch (blockSwitch k T)) b i)) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k (subsetSwitch (blockSwitch k T)))) (2*k+1) := by
  let sw:=subsetSwitch (blockSwitch k T)
  have he : rankSwitch (blockSwitch k T)=sw :=
    rankSwitch_eq_subsetSwitch _ (blockSwitch_no_zero k T hT)
  have hL b := odd_layer_image k (blockSwitch k T) order ord b
  rw [he] at hL
  rw [←sideDiffs_eq_prescribed sw ord]
  exact whole_rainbow_chromaticIndex k hk bfm T hT (slotDiff k order sw)
    hL (slotDiff_inj sw ord) (slotDiff_mem sw ord) (slotDiff_surj sw ord) f hf hkey

theorem whole_odd_allowed_chromaticIndex (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (bfm : BFMAt k) (T : Finset ℕ) (hT : T⊆range (k/16))
    (hS : ∀ i∈blockSwitch k T,oddAllowed k (i:ℤ)) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k (blockSwitch k T))) (2*k+1) := by
  let sw:=subsetSwitch (blockSwitch k T)
  have hs : ∀ i, sw i=true → oddAllowed k i := by
    intro i hi
    have h : 0 ≤ i ∧ i.toNat∈blockSwitch k T := of_decide_eq_true hi
    have he : (i.toNat:ℤ)=i := by omega
    rw [←he]
    exact hS _ h.2
  change HasChromaticIndex (extendedPetersen (prescribedLengths k sw)) _
  by_cases h3 : k%4=3
  · let r : ℤ:=3*((k:ℤ)+1)/4
    have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, sw i=true → aAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_pos h3,r] using hs i hi
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r sw hA
    apply whole_order_chromaticIndex k (by omega) bfm T hT
      (aPairIndex k r) (aPairIndex_bij hk' hr)
      (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := a_key_slot_orbit k r sw hk' hr hW hsp b i
    cases b <;> exact h
  · have h1 : k%4=1 := by omega
    let r : ℤ:=(3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using hs i hi
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    apply whole_order_chromaticIndex k (by omega) bfm T hT
      (bPairIndex k r) (bPairIndex_bij hk' hr)
      (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := b_key_slot_orbit k r sw hk' hr hW h1' hr' b i
    cases b <;> exact h

theorem whole_odd_chromaticIndex (k : ℕ) (hk : 32≤k) (hodd : k%2=1)
    (bfm : BFMAt k) (T : Finset ℕ) (hT : T⊆range (k/16)) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k (blockSwitch k T))) (2*k+1) := by
  apply whole_odd_allowed_chromaticIndex k (by omega) hodd bfm T hT
  intro i hi
  obtain ⟨_,hu,hh⟩ := blockSwitch_high k T hT i hi
  exact high_rank_oddAllowed k i hk hodd hu hh

#print axioms blockSwitch_no_zero
#print axioms whole_even_chromaticIndex
#print axioms whole_order_chromaticIndex
#print axioms whole_odd_allowed_chromaticIndex
#print axioms whole_odd_chromaticIndex
end CompositeWholeSignedFamily
