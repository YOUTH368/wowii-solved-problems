/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairGraph
import CompositeVariableOddFamily

namespace AllKeyedLayerTransfer
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeKeyedLayer CompositeAbstractKeyedEPG CompositeVariablePairGraph
open CompositeSignedEvenKey CompositeBroadSignedFamily CompositeSafeSwapCount
open CompositeOddPowerSwapCount CompositeIsolatedRankLayers CompositeVariableOddFamily
open CompositeWideAllowedRanks
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- A complete local keyed-layer construction, independent of which
admissible key template has generated the layer. -/
def AllKeyed (k : ℕ) : Prop :=
  ∀ X : Finset ℕ,X⊆Icc 1 (2*k) → X.card=k → ∀ key : ℕ→V k,KeyedLayer k X key

/-- Every alternating rainbow key whose two reduced direction layers have
valid keyed Hamilton decompositions yields actual perfect matchings covering
the EPG. The universal local hypothesis is the only new interface. -/
theorem all_keyed_rainbow_factors (k : ℕ) (hk : 0<k) (hL : AllKeyed k)
    (d : Bool→Fin k→V k)
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (f : Fin (2*k)→V k) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  apply keyed_rainbow_factors k hk d _ hi hmem honto f hf hkey
  intro b key
  exact hL _ (layerLengths_subset k d hmem b) (layerLengths_card k d hi b) key

theorem all_even_factors (h : ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (ha : admissibleDependent h sw) (hL : AllKeyed (2*h)) :
    HasFactors (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  exact all_keyed_rainbow_factors (2*h) (by omega) hL (signedEvenDiff h sw)
    (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh)
    (signedEvenDiff_surj h sw hh) (signedEvenLabel h sw)
    (dependent_label_injective h sw hh ha) (dependent_even_key h sw hh ha)

/-- Odd-key order wrappers require no per-layer population premise. -/
theorem all_odd_order_factors (k : ℕ) (hk : 0<k) (T : Finset ℕ)
    (hL : AllKeyed k)
    (order : ℤ→ℤ) (ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (f : Fin (2*k)→V k) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (slotDiff k order (subsetSwitch T) b i)) :
    HasFactors (extendedPetersen (prescribedLengths k (subsetSwitch T))) (2*k+1) := by
  let sw:=subsetSwitch T
  rw [←sideDiffs_eq_prescribed sw ord]
  exact all_keyed_rainbow_factors k hk hL (slotDiff k order sw)
    (slotDiff_inj sw ord) (slotDiff_mem sw ord) (slotDiff_surj sw ord) f hf hkey

theorem all_odd_factors (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (hL : AllKeyed k)
    (hS : ∀ i∈T,oddAllowed k (i:ℤ)) :
    HasFactors (extendedPetersen (oddSafeLayer k T)) (2*k+1) := by
  let sw:=subsetSwitch T
  have hs : ∀ i, sw i=true → oddAllowed k i := by
    intro i hi
    have h : 0 ≤ i ∧ i.toNat∈T := of_decide_eq_true hi
    have he : (i.toNat:ℤ)=i := by omega
    rw [←he]
    exact hS _ h.2
  change HasFactors (extendedPetersen (prescribedLengths k sw)) _
  by_cases h3 : k%4=3
  · let r : ℤ:=3*((k:ℤ)+1)/4
    have hr : 4*r=3*((k:ℤ)+1) := by
      have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
      dsimp [r];omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, sw i=true → aAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_pos h3,r] using hs i hi
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r sw hA
    apply all_odd_order_factors k (by omega) T hL
      (aPairIndex k r) (aPairIndex_bij hk' hr)
      (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := a_key_slot_orbit k r sw hk' hr hW hsp b i
    cases b <;> exact h
  · have hm1 : k%4=1 := by omega
    let r : ℤ:=(3*(k:ℤ)+1)/4
    have hr : 4*r=3*(k:ℤ)+1 := by
      have hm : (k:ℤ)%4=1 := by exact_mod_cast hm1
      dsimp [r];omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using hs i hi
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    apply all_odd_order_factors k (by omega) T hL
      (bPairIndex k r) (bPairIndex_bij hk' hr)
      (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := b_key_slot_orbit k r sw hk' hr hW h1' hr' b i
    cases b <;> exact h

theorem all_odd_family_factors (k : ℕ) (hk : 3≤k) (hodd : k%2=1) (hL : AllKeyed k) :
    (oddSafeFamily k (oddAllowedRanks k)).card=2^(oddAllowedRanks k).card ∧
    ∀ R∈oddSafeFamily k (oddAllowedRanks k),HasFactors (extendedPetersen R) (2*k+1) := by
  refine ⟨oddSafeFamily_card k _ (fun a ha=>mem_Icc.mp (allowed_subset k ha)),?_⟩
  intro R hR
  obtain ⟨T,hT,rfl⟩:=mem_image.mp hR
  exact all_odd_factors k hk hodd T hL (allowed_switches k T (mem_powerset.mp hT))

#print axioms all_keyed_rainbow_factors
#print axioms all_even_factors
#print axioms all_odd_order_factors
#print axioms all_odd_factors
#print axioms all_odd_family_factors
end AllKeyedLayerTransfer
