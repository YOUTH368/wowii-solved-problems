/- SPDX-License-Identifier: MIT -/
import CompositeDependentSlotLegality

namespace CompositeDependentRankLegality
open Finset EvenEPG
open EvenFreeSlotMasks CompositeDependentSlotComponents CompositeDependentSlotLegality
open CompositeSafeSwapCount CompositeSignedEvenKey CompositeArbitrarySlotPairing

theorem slotRank_bounds (h j : ℕ) (hj : j < 2*h) : 1 ≤ slotRank h j ∧ slotRank h j ≤ 2*h := by
  unfold slotRank
  split <;> omega

theorem slotRank_surj (h i : ℕ) (hi : i∈Icc 1 (2*h)) :
    ∃ j < 2*h,slotRank h j=i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  by_cases h1 : h < i
  · refine ⟨i-h-1,by omega,?_⟩
    unfold slotRank
    rw [if_pos (by omega)]
    omega
  · refine ⟨2*h-i,by omega,?_⟩
    unfold slotRank
    rw [if_neg (by omega)]
    omega

theorem free_slot_iff (h j : ℕ) (hj : j < 2*h) :
    freeSlot h j ↔
    (h < slotRank h j ∧ slotRank h j ≤ 2*h ∧ 4*h+1 ≤ 3*slotRank h j) ∨
    (2 ≤ slotRank h j ∧ slotRank h j ≤ h ∧ 2*h+2 < 3*slotRank h j) := by
  unfold freeSlot slotRank
  split <;> omega

theorem rank_mask_subset (h : ℕ) (S : Finset ℕ) (hs : S⊆range (2*h)) :
    toRanks h S⊆Icc 1 (2*h) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_Icc.mpr (slotRank_bounds h j (mem_range.mp (hs hj)))

theorem slot_switch_iff (h : ℕ) (S : Finset ℕ) (hs : S⊆range (2*h))
    (j : ℕ) (hj : j < 2*h) :
    subsetSwitch (toRanks h S) (slotRank h j:ℤ)=true ↔ j∈S := by
  simpa [subsetSwitch] using rank_mem_iff h j S hj hs

theorem slotLegal_admissible (h : ℕ) (S : Finset ℕ) (hs : SlotLegal h S) :
    admissibleDependent h (subsetSwitch (toRanks h S)) := by
  intro i hi
  have ht : 0 ≤ i ∧ i.toNat∈toRanks h S := of_decide_eq_true hi
  obtain ⟨j,hj,he⟩ := mem_image.mp ht.2
  have hj' := mem_range.mp (hs.1 hj)
  have hEq : i=(slotRank h j:ℤ) := by omega
  rw [hEq]
  rcases hs.2.1 j hj with hf|⟨hd,hp⟩
  · rcases (free_slot_iff h j hj').mp hf with hf|hf
    · exact Or.inl ⟨by omega,by omega,Or.inl (by omega)⟩
    · exact Or.inr ⟨by omega,by omega,by omega⟩
  · have hR : slotRank h j=h+j+1 := by unfold slotRank; rw [if_pos hd.1]
    have hjh := hd.1
    have hP := dep_partner_rank h j hd
    have hsw := (slot_switch_iff h S hs.1 (partner h j) hP.2.1).mpr hp
    left
    refine ⟨by omega,by omega,Or.inr ?_⟩
    rw [show 3*(slotRank h j:ℤ)-3*(h:ℤ)=(slotRank h (partner h j):ℤ) by omega]
    exact hsw

theorem slotLegal_compatible (h : ℕ) (hh : 2 ≤ h) (S : Finset ℕ) (hs : SlotLegal h S) :
    SlotsCompatible (2*h) (signedEvenDiff h (subsetSwitch (toRanks h S))) := by
  apply (CompositeEvenSlotCriterion.dependent_slots_iff h hh _ (slotLegal_admissible h S hs)).mpr
  intro l hl h3 hm
  have hL := hs.2.2 l (by omega) ⟨h3,hm⟩
  have h1 := slot_switch_iff h S hs.1 (2*l) (by omega)
  have h2 := slot_switch_iff h S hs.1 (2*l+1) (by omega)
  change subsetSwitch (toRanks h S) (slotRank h (2*l):ℤ)=
    subsetSwitch (toRanks h S) (slotRank h (2*l+1):ℤ)
  cases he : subsetSwitch (toRanks h S) (slotRank h (2*l):ℤ) <;>
    cases hf : subsetSwitch (toRanks h S) (slotRank h (2*l+1):ℤ) <;>
    simp_all

def fromRanks (h : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (range (2*h)).filter (fun j=>slotRank h j∈T)

theorem toRanks_fromRanks (h : ℕ) (T : Finset ℕ) (ht : T⊆Icc 1 (2*h)) :
    toRanks h (fromRanks h T)=T := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  · intro hi
    obtain ⟨j,hj,he⟩ := slotRank_surj h i (ht hi)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,he.symm ▸ hi⟩,he⟩

theorem fromRanks_switch_iff (h : ℕ) (T : Finset ℕ) (j : ℕ) (hj : j < 2*h) :
    j∈fromRanks h T ↔ subsetSwitch T (slotRank h j:ℤ)=true := by
  simp [fromRanks,hj,subsetSwitch]

theorem admissible_compatible_slotLegal (h : ℕ) (hh : 2 ≤ h) (T : Finset ℕ)
    (ha : admissibleDependent h (subsetSwitch T))
    (hg : SlotsCompatible (2*h) (signedEvenDiff h (subsetSwitch T))) :
    SlotLegal h (fromRanks h T) := by
  refine ⟨fun _ hj=>(mem_filter.mp hj).1,?_,?_⟩
  · intro j hj
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have hi := (fromRanks_switch_iff h T j hj').mp hj
    have hA := ha _ hi
    rcases hA with ⟨h1,h2,h3⟩|hL
    · rcases h3 with hf|hd
      · exact Or.inl ((free_slot_iff h j hj').mpr (Or.inl ⟨by omega,by omega,by omega⟩))
      · by_cases hf : 4*h+1 ≤ 3*slotRank h j
        · exact Or.inl ((free_slot_iff h j hj').mpr (Or.inl ⟨by omega,by omega,hf⟩))
        · have hJ : j < h := by unfold slotRank at h1; split at h1 <;> omega
          have hR : slotRank h j=h+j+1 := by unfold slotRank; rw [if_pos hJ]
          have hPN : 3*j+3 ≤ h := by omega
          have hpa := ha _ hd
          have hineq : 2*(h:ℤ)+2 < 3*(3*(slotRank h j:ℤ)-3*(h:ℤ)) := by
            rcases hpa with hp|hp
            · omega
            · exact hp.2.2
          have hdep : Dep h j := ⟨hJ,by omega,by omega⟩
          have hp := dep_partner_rank h j hdep
          right
          refine ⟨hdep,(fromRanks_switch_iff h T _ hp.2.1).mpr ?_⟩
          rw [show (slotRank h (partner h j):ℤ)=3*(slotRank h j:ℤ)-3*(h:ℤ) by omega]
          exact hd
    · exact Or.inl ((free_slot_iff h j hj').mpr (Or.inr ⟨by omega,by omega,by omega⟩))
  · intro l hl hb
    rw [fromRanks_switch_iff h T _ (by omega),fromRanks_switch_iff h T _ (by omega)]
    by_cases hL : l < h-1
    · have he := (CompositeEvenSlotCriterion.dependent_slots_iff h hh _ ha).mp hg l hL hb.1 hb.2
      change subsetSwitch T (slotRank h (2*l):ℤ)=subsetSwitch T (slotRank h (2*l+1):ℤ) at he
      rw [he]
    · have he : l=h-1 := by omega
      have hR : slotRank h (2*l)=2 := by unfold slotRank; rw [if_neg (by omega)]; omega
      have hS : slotRank h (2*l+1)=1 := by unfold slotRank; rw [if_neg (by omega)]; omega
      obtain ⟨h1,h2⟩ := CompositeEvenSlotCriterion.dep_sw_one_two_false h hh _ ha
      rw [hR,hS]
      change subsetSwitch T 2=true ↔ subsetSwitch T 1=true
      simp [h1,h2]

#print axioms slotRank_bounds
#print axioms slotRank_surj
#print axioms free_slot_iff
#print axioms rank_mask_subset
#print axioms slot_switch_iff
#print axioms slotLegal_admissible
#print axioms slotLegal_compatible
#print axioms toRanks_fromRanks
#print axioms fromRanks_switch_iff
#print axioms admissible_compatible_slotLegal
end CompositeDependentRankLegality
