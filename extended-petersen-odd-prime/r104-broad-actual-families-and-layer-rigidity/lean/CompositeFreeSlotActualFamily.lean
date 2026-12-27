/- SPDX-License-Identifier: MIT -/
import CompositeDependentMaskFamilies
import CompositeEvenSlotCriterion
import EvenFreeSlotCount

namespace CompositeFreeSlotActualFamily
open Finset EPGHole EPGGraph EvenEPG
open CompositeDependentMaskFamilies CompositeEvenSlotCriterion CompositeSafeSwapCount
open CompositeSignedEvenKey CompositeArbitrarySlotPairing

theorem free_mask_admissible (h : ℕ) (T : Finset ℕ) (hT : T∈EvenFreeSlotMasks.freeMasks h) :
    admissibleDependent h (subsetSwitch T) := by
  intro i hi
  have ht : 0 ≤ i ∧ i.toNat∈T := of_decide_eq_true hi
  rcases (EvenFreeSlotMasks.freeMasks_properties h T hT).2.1 _ ht.2 with h1|h1
  · exact Or.inl ⟨by omega,by omega,Or.inl (by omega)⟩
  · exact Or.inr ⟨by omega,by omega,by omega⟩

theorem free_mask_compatible (h : ℕ) (hh : 2 ≤ h) (T : Finset ℕ) (hT : T∈EvenFreeSlotMasks.freeMasks h) :
    SlotsCompatible (2*h) (signedEvenDiff h (subsetSwitch T)) := by
  apply (dependent_slots_iff h hh _ (free_mask_admissible h T hT)).mpr
  intro j hj h3 hm
  have he := (EvenFreeSlotMasks.freeMasks_properties h T hT).2.2 j (by omega) ⟨h3,hm⟩
  change slotRank h (2*j)∈T ↔ slotRank h (2*j+1)∈T at he
  simp [subsetSwitch,he]

theorem free_slot_actual_family (h : ℕ) (hh : 2 ≤ h) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      F.card=2^(h-(EvenFreeSlotMasks.affected h).card) ∧
      ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨F,hF,hC⟩ := dependent_mask_family h (by omega)
    (EvenFreeSlotMasks.freeMasks h)
    (fun T hT=>(EvenFreeSlotMasks.freeMasks_properties h T hT).1)
    (free_mask_admissible h) (free_mask_compatible h hh)
  rw [EvenFreeSlotMasks.freeMasks_count_explicit h] at hF
  exact ⟨F,hF,hC⟩

theorem free_slot_actual_three (h : ℕ) (hh : 2 ≤ h) (h3 : 3 ∣ (8*h+1)) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      F.card=2^(h-(2*(h/3)/3+1-(h/3+4)/6)) ∧
      ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨F,hF,hC⟩ := free_slot_actual_family h hh
  rw [EvenFreeSlotMasks.affected_count_three h h3] at hF
  exact ⟨F,hF,hC⟩

theorem free_slot_actual_uniform_lower (h : ℕ) (hh : 2 ≤ h) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      2^(5*h/6-1) ≤ F.card ∧
      ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨F,hF,hC⟩ := free_slot_actual_family h hh
  refine ⟨F,?_,hC⟩
  rw [hF]
  apply Nat.pow_le_pow_right (by decide)
  have he := EvenFreeSlotMasks.exponent_lower h
  omega

#print axioms free_mask_admissible
#print axioms free_mask_compatible
#print axioms free_slot_actual_family
#print axioms free_slot_actual_three
#print axioms free_slot_actual_uniform_lower
end CompositeFreeSlotActualFamily
