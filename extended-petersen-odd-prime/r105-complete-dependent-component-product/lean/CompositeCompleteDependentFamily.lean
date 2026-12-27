/- SPDX-License-Identifier: MIT -/
import CompositeCompleteSlotMasks
import CompositeDependentRankLegality

namespace CompositeCompleteDependentFamily
open Finset EPGHole EPGGraph EvenEPG
open CompositeCompleteSlotMasks CompositeDependentSlotLegality CompositeDependentRankLegality
open EvenFreeSlotMasks CompositeDependentSlotComponents
open CompositeSafeSwapCount CompositeSignedEvenKey CompositeArbitrarySlotPairing
open CompositeDependentMaskFamilies CompositeBroadSignedFamily

def completeRankMasks (h : ℕ) : Finset (Finset ℕ) :=
  (completeMasks h).image (toRanks h)

theorem rank_map_inj (h : ℕ) :
    Set.InjOn (toRanks h) {S | S⊆range (2*h)} := by
  intro S hs T ht he
  ext j
  by_cases hj : j < 2*h
  · rw [←rank_mem_iff h j S hj hs,←rank_mem_iff h j T hj ht,he]
  · have hS : j∉S := fun h=>hj (mem_range.mp (hs h))
    have hT : j∉T := fun h=>hj (mem_range.mp (ht h))
    simp [hS,hT]

theorem completeRankMasks_card (h : ℕ) : (completeRankMasks h).card=productCount h := by
  unfold completeRankMasks
  rw [card_image_of_injOn,completeMasks_card]
  intro S hS T hT he
  exact rank_map_inj h ((completeMasks_mem_iff h S).mp hS).1
    ((completeMasks_mem_iff h T).mp hT).1 he

theorem completeRankMasks_iff (h : ℕ) (hh : 2≤h) (T : Finset ℕ) :
    T∈completeRankMasks h ↔
      T⊆Icc 1 (2*h) ∧ admissibleDependent h (subsetSwitch T) ∧
      SlotsCompatible (2*h) (signedEvenDiff h (subsetSwitch T)) := by
  constructor
  · intro ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    have hs := (completeMasks_mem_iff h S).mp hS
    exact ⟨rank_mask_subset h S hs.1,slotLegal_admissible h S hs,
      slotLegal_compatible h hh S hs⟩
  · rintro ⟨ht,ha,hg⟩
    refine mem_image.mpr ⟨fromRanks h T,?_,toRanks_fromRanks h T ht⟩
    exact (completeMasks_mem_iff h _).mpr (admissible_compatible_slotLegal h hh T ha hg)

noncomputable def completeGraphFamily (h : ℕ) : Finset (Finset (ZMod (4*(2*h)+1))) :=
  (completeRankMasks h).image (dependentLayer h)

theorem completeGraphFamily_card (h : ℕ) (hh : 2≤h) :
    (completeGraphFamily h).card=productCount h := by
  unfold completeGraphFamily
  rw [card_image_of_injOn,completeRankMasks_card]
  intro T ht U hu he
  exact dependentLayer_injOn h (by omega)
    ((completeRankMasks_iff h hh T).mp ht).1
    ((completeRankMasks_iff h hh U).mp hu).1 he

theorem completeGraphFamily_mem_iff (h : ℕ) (hh : 2≤h)
    (R : Finset (ZMod (4*(2*h)+1))) :
    R∈completeGraphFamily h ↔ ∃ T : Finset ℕ,
      T⊆Icc 1 (2*h) ∧ admissibleDependent h (subsetSwitch T) ∧
      SlotsCompatible (2*h) (signedEvenDiff h (subsetSwitch T)) ∧
      R=dependentLayer h T := by
  unfold completeGraphFamily
  constructor
  · intro hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    obtain ⟨h1,h2,h3⟩ := (completeRankMasks_iff h hh T).mp hT
    exact ⟨T,h1,h2,h3,rfl⟩
  · rintro ⟨T,h1,h2,h3,rfl⟩
    exact mem_image.mpr ⟨T,(completeRankMasks_iff h hh T).mpr ⟨h1,h2,h3⟩,rfl⟩

theorem completeGraphFamily_class1 (h : ℕ) (hh : 2≤h) :
    ∀ R∈completeGraphFamily h,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨T,_,ha,hg,rfl⟩ := (completeGraphFamily_mem_iff h hh R).mp hR
  exact dependent_even_actual h _ (by omega) ha hg

/-- Exact product cardinality of the complete dependent-key family under its
fixed adjacent-slot gcd criterion, for arbitrary moduli n=8h+1. -/
theorem complete_dependent_graph_count (h : ℕ) (hh : 2≤h) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      F.card=productCount h ∧
      ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) :=
  ⟨completeGraphFamily h,completeGraphFamily_card h hh,completeGraphFamily_class1 h hh⟩

#print axioms rank_map_inj
#print axioms completeRankMasks_card
#print axioms completeRankMasks_iff
#print axioms completeGraphFamily_card
#print axioms completeGraphFamily_mem_iff
#print axioms completeGraphFamily_class1
#print axioms complete_dependent_graph_count
end CompositeCompleteDependentFamily
