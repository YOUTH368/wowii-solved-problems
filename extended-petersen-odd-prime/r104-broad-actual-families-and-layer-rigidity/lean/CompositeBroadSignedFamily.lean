/- SPDX-License-Identifier: MIT -/
import CompositeArbitrarySlotPairing
import CompositeCompatibleSignedFamily
import EvenEPGDependentActual

namespace CompositeBroadSignedFamily
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositePairCycles CompositeCompatibleKeyedLayer CompositeSignedLayerImages CompositeSafeSwapCount CompositeOddPowerSwapCount
open CompositeCompatibleSignedFamily CompositeSignedEvenKey CompositeDefaultEvenKey CompositeArbitrarySlotPairing

theorem dependent_label_injective (h : ℕ) (sw : ℤ→Bool) (hh : 1 ≤ h) (ha : admissibleDependent h sw) :
    Function.Injective (signedEvenLabel h sw) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  apply zLabel_injective
  · intro q hq hu
    push_cast at hu ⊢
    obtain ⟨h1,h2⟩ := label_range_dep hhi ha hq (by omega)
    exact ⟨h1,by omega⟩
  · intro q r hq hqr hru he
    push_cast at hru
    exact (ne_of_lt hqr) (label_inj_dep hhi ha hq (by omega) (by omega) (by omega) he)

theorem dependent_even_key (h : ℕ) (sw : ℤ→Bool) (hh : 1 ≤ h) (ha : admissibleDependent h sw)
    (b : Bool) (i : Fin (2*h)) :
    s((pairForSide (signedEvenLabel h sw) b i).1,(pairForSide (signedEvenLabel h sw) b i).2)∈
      edgeOrbit (signedEvenDiff h sw b i) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  cases b
  · exact zLabel_left_orbit (label h sw) i _
      (left_cyclic_length_dep hhi ha (by positivity) hi)
  · exact zLabel_right_orbit (label h sw) i _
      (right_cyclic_length_dep hhi ha (by positivity) hi)

/-- Dependent swaps need not preserve consecutive odd/even rank pairs.
Pair the actual adjacent slots in the key instead. -/
theorem dependent_even_actual (h : ℕ) (sw : ℤ→Bool) (hh : 1 ≤ h) (ha : admissibleDependent h sw)
    (hg : SlotsCompatible (2*h) (signedEvenDiff h sw)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  exact slot_paired_rainbow (2*h) (by omega) (by omega) (signedEvenDiff h sw) hg
    (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh) (signedEvenDiff_surj h sw hh)
    (signedEvenLabel h sw) (dependent_label_injective h sw hh ha) (dependent_even_key h sw hh ha)

theorem broad_order_chromaticIndex (k : ℕ) (hk : 0<k) (T : Finset ℕ) (hC : BlockCompatible k T)
    (h0 : 0∉T) (h1 : 1∉T)
    (order : ℤ→ℤ) (ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (f : Fin (2*k)→ZMod (4*k+1)) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (slotDiff k order (subsetSwitch T) b i)) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k (subsetSwitch T))) (2*k+1) := by
  let sw:=subsetSwitch T
  have he : rankSwitch T=sw := rankSwitch_eq_subsetSwitch _ h0
  have hL b := odd_layer_image k T order ord b
  rw [he] at hL
  rw [←sideDiffs_eq_prescribed sw ord]
  exact compatible_rainbow_chromaticIndex k hk T hC h1 (slotDiff k order sw)
    hL (slotDiff_inj sw ord) (slotDiff_mem sw ord) (slotDiff_surj sw ord) f hf hkey

theorem broad_odd_actual (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (hC : BlockCompatible k T) (h0 : 0∉T) (h1 : 1∉T)
    (hS : ∀ i∈T,oddAllowed k (i:ℤ)) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) := by
  let sw:=subsetSwitch T
  have hs : ∀ i, sw i=true → oddAllowed k i := by
    intro i hi
    have h : 0 ≤ i ∧ i.toNat∈T := of_decide_eq_true hi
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
    apply broad_order_chromaticIndex k (by omega) T hC h0 h1
      (aPairIndex k r) (aPairIndex_bij hk' hr)
      (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := a_key_slot_orbit k r sw hk' hr hW hsp b i
    cases b <;> exact h
  · have hm1 : k%4=1 := by omega
    let r : ℤ:=(3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast hm1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using hs i hi
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    apply broad_order_chromaticIndex k (by omega) T hC h0 h1
      (bPairIndex k r) (bPairIndex_bij hk' hr)
      (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := b_key_slot_orbit k r sw hk' hr hW h1' hr' b i
    cases b <;> exact h

/-- Exact independently admissible upper even ranks, rather than a fixed
asymptotic high band. -/
theorem broad_even_upper_actual (h : ℕ) (hh : 1≤h) (T : Finset ℕ)
    (hC : BlockCompatible (2*h) T) (h1 : 1∉T)
    (hS : ∀ i∈T,h < i ∧ i≤2*h ∧ 4*h+1≤3*i) :
    HasChromaticIndex (extendedPetersen (safeLayer h T)) (2*(2*h)+1) := by
  let sw:=subsetSwitch T
  have h0 : 0∉T := by intro hi; have := hS 0 hi; omega
  have hs : ∀ i∈T,h < i := fun i hi=>(hS i hi).1
  have had : admissible h sw := by
    intro a ha
    have ht : 0 ≤ a ∧ a.toNat∈T := of_decide_eq_true ha
    obtain ⟨h1',h2,h3⟩ := hS a.toNat ht.2
    left
    omega
  have he : rankSwitch T=sw := rankSwitch_eq_subsetSwitch T h0
  have hL b := even_layer_image h T hh hs b
  rw [he] at hL
  change HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) _
  exact compatible_rainbow_chromaticIndex (2*h) (by omega) T hC h1 (signedEvenDiff h sw)
    hL (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh)
    (signedEvenDiff_surj h sw hh) (signedEvenLabel h sw)
    (signedEvenLabel_injective h sw hh had) (signedEven_key h sw hh had)

#print axioms dependent_label_injective
#print axioms dependent_even_key
#print axioms dependent_even_actual
#print axioms broad_order_chromaticIndex
#print axioms broad_odd_actual
#print axioms broad_even_upper_actual
end CompositeBroadSignedFamily
