/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairNecessity
import CompositeEvenSlotCriterion
import CompositeDependentMaskFamilies
import EvenFreeSlotMasks

namespace InfiniteEvenCapacityFailure
open Finset EvenEPG EvenFreeSlotMasks CompositeVariablePairCapacity
open CompositeEvenSlotCriterion CompositeDependentMaskFamilies CompositeSafeSwapCount
def h (t : ℕ) := 9*t+4
def gainSlots (t : ℕ) : Finset ℕ :=
  (Icc (3*t+1) (12*t+4)).filter (fun j=>j%3=1)
def gainMask (t : ℕ) : Finset ℕ := (gainSlots t).image (EvenFreeSlotMasks.slotRank (h t))
def len (t j : ℕ) : ℕ :=
  if j∈gainSlots t then slotEvenLength (h t) j else 2*CompositeEvenSlotCriterion.slotRank (h t) j-1
def evenNatural (t : ℕ) : Finset ℕ := (range (2*h t)).image (len t)

theorem gain_free (t j : ℕ) (hj : j∈gainSlots t) : freeSlot (h t) j := by
  simp only [gainSlots,mem_filter,mem_Icc] at hj
  unfold freeSlot h
  omega

theorem gain_mask_admissible (t : ℕ) :
    admissibleDependent (h t) (subsetSwitch (gainMask t)) := by
  intro i hi
  have hi' : 0 ≤ i ∧ i.toNat∈gainMask t := of_decide_eq_true hi
  obtain ⟨j,hj,he⟩ := mem_image.mp hi'.2
  have hf := gain_free t j hj
  have he' : (EvenFreeSlotMasks.slotRank (h t) j:ℤ)=i := by omega
  rw [←he']
  unfold EvenFreeSlotMasks.slotRank
  split
  · left
    refine ⟨?_,?_,Or.inl ?_⟩ <;> unfold freeSlot h at hf <;> unfold h at * <;> omega
  · right
    unfold freeSlot h at hf
    unfold h at *
    omega

theorem gain_card (t : ℕ) : (gainSlots t).card=3*t+2 := by
  have he : gainSlots t=(range (3*t+2)).image (fun a=>3*t+1+3*a) := by
    ext j
    simp only [gainSlots,mem_filter,mem_Icc,mem_image,mem_range]
    constructor
    · intro hj
      refine ⟨(j-(3*t+1))/3,by omega,by omega⟩
    · rintro ⟨a,ha,rfl⟩
      omega
  rw [he,card_image_of_injOn,card_range]
  intro a _ b _ he
  dsimp at he
  omega

theorem gain_mod (t j : ℕ) (hj : j∈gainSlots t) :
    3∣slotEvenLength (h t) j ∧ ¬3∣(2*CompositeEvenSlotCriterion.slotRank (h t) j-1) := by
  simp only [gainSlots,mem_filter,mem_Icc] at hj
  unfold slotEvenLength CompositeEvenSlotCriterion.slotRank h
  repeat' split
  all_goals omega

theorem slotRank_surj (H i : ℕ) (hi : i∈Icc 1 (2*H)) :
    ∃ j∈range (2*H), CompositeEvenSlotCriterion.slotRank H j=i := by
  have hI := mem_Icc.mp hi
  by_cases hu : H < i
  · refine ⟨i-H-1,mem_range.mpr (by omega),?_⟩
    unfold CompositeEvenSlotCriterion.slotRank
    rw [if_pos (by omega)]
    omega
  · refine ⟨2*H-i,mem_range.mpr (by omega),?_⟩
    unfold CompositeEvenSlotCriterion.slotRank
    rw [if_neg (by omega)]
    omega

def baseSlots (t : ℕ) : Finset ℕ := (range (2*h t)).filter (fun j=>CompositeEvenSlotCriterion.slotRank (h t) j%3=2)

theorem baseSlots_card (t : ℕ) : (baseSlots t).card=6*t+3 := by
  let R:=CompositeEvenSlotCriterion.slotRank (h t)
  have hs : (baseSlots t).image R=(range (6*t+3)).image (fun a=>3*a+2) := by
    ext i
    simp only [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hh := mem_filter.mp hj
      have hj' := mem_range.mp hh.1
      have hm := hh.2
      change R j % 3 = 2 at hm
      have hR : 1≤R j ∧ R j≤2*h t := by dsimp [R,CompositeEvenSlotCriterion.slotRank]; split <;> omega
      refine ⟨R j/3,?_,?_⟩
      · apply mem_range.mpr
        have hbound := hR.2
        change R j ≤ 2*(9*t+4) at hbound
        omega
      · omega
    · rintro ⟨a,ha,rfl⟩
      have hi : 3*a+2∈Icc 1 (2*h t) := by
        have hh:=mem_range.mp ha
        apply mem_Icc.mpr
        unfold h
        omega
      obtain ⟨j,hj,he⟩ := slotRank_surj (h t) (3*a+2) hi
      refine ⟨j,mem_filter.mpr ⟨hj,?_⟩,he⟩
      rw [he]
      omega
  have he := congrArg card hs
  rw [card_image_of_injOn,card_image_of_injOn,card_range] at he
  · exact he
  · intro a _ b _ he
    dsimp at he
    omega
  · exact (EvenFreeSlotMasks.rank_inj (h t)).mono (filter_subset _ _)

theorem len_inj (t : ℕ) : Set.InjOn (len t) ↑(range (2*h t)) := by
  intro a ha b hb he
  simp only [mem_coe,mem_range] at ha hb
  unfold len at he
  by_cases hA : a∈gainSlots t <;> by_cases hB : b∈gainSlots t
  · rw [if_pos hA,if_pos hB] at he
    unfold slotEvenLength CompositeEvenSlotCriterion.slotRank at he
    repeat' split at he
    all_goals omega
  · rw [if_pos hA,if_neg hB] at he
    unfold slotEvenLength CompositeEvenSlotCriterion.slotRank at he
    repeat' split at he
    all_goals omega
  · rw [if_neg hA,if_pos hB] at he
    unfold slotEvenLength CompositeEvenSlotCriterion.slotRank at he
    repeat' split at he
    all_goals omega
  · rw [if_neg hA,if_neg hB] at he
    unfold CompositeEvenSlotCriterion.slotRank at he
    split at he <;> split at he <;> omega

theorem evenNatural_card (t : ℕ) : (evenNatural t).card=2*h t := by
  rw [evenNatural,card_image_of_injOn (len_inj t),card_range]

theorem even_mult_count (t : ℕ) :
    ((evenNatural t).filter (fun a=>3∣a)).card=9*t+5 := by
  have hsub : gainSlots t⊆range (2*h t) := by
    intro j hj
    have hh := gain_free t j hj
    unfold freeSlot at hh
    exact mem_range.mpr (by omega)
  have hdis : Disjoint (baseSlots t) (gainSlots t) := by
    apply disjoint_left.mpr
    intro j hj hk
    have hm := (mem_filter.mp hj).2
    have hn := (gain_mod t j hk).2
    have hr : 1≤CompositeEvenSlotCriterion.slotRank (h t) j := by
      have hh := mem_range.mp (hsub hk)
      unfold CompositeEvenSlotCriterion.slotRank
      split <;> omega
    omega
  have hU : baseSlots t∪gainSlots t⊆range (2*h t) :=
    union_subset (filter_subset _ _) hsub
  have he : (evenNatural t).filter (fun a=>3∣a)=(baseSlots t∪gainSlots t).image (len t) := by
    ext a
    rw [evenNatural,mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hm⟩
      refine ⟨j,mem_union.mpr ?_,rfl⟩
      by_cases hg : j∈gainSlots t
      · exact Or.inr hg
      · left
        rw [len,if_neg hg] at hm
        have hR : 1≤CompositeEvenSlotCriterion.slotRank (h t) j := by
          have hh:=mem_range.mp hj
          unfold CompositeEvenSlotCriterion.slotRank
          split <;> omega
        exact mem_filter.mpr ⟨hj,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      refine ⟨⟨j,hU hj,rfl⟩,?_⟩
      rcases mem_union.mp hj with hj|hj
      · have hn : j∉gainSlots t := fun hk=>disjoint_left.mp hdis hj hk
        rw [len,if_neg hn]
        have hm := (mem_filter.mp hj).2
        have hR : 1≤CompositeEvenSlotCriterion.slotRank (h t) j := by
          have hh:=mem_range.mp (mem_filter.mp hj).1
          unfold CompositeEvenSlotCriterion.slotRank
          split <;> omega
        omega
      · rw [len,if_pos hj]
        exact (gain_mod t j hj).1
  rw [he,card_image_of_injOn,card_union_of_disjoint hdis,baseSlots_card,gain_card]
  · omega
  · exact (len_inj t).mono hU

theorem even_capacity_failure (t : ℕ) : ¬PrimeCapacity (8*h t+1) (evenNatural t) := by
  intro H
  have hp : 3∈(8*h t+1).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨by decide,by unfold h; omega,by omega⟩
  have h0 := H 3 hp
  rw [evenNatural_card,even_mult_count] at h0
  unfold h at h0
  omega

theorem even_no_grouping (t : ℕ) : ¬CoprimeGrouping (8*h t+1) (evenNatural t) :=
  fun h=>even_capacity_failure t (grouping_capacity _ _ h)

#print axioms gain_free
#print axioms gain_mask_admissible
#print axioms gain_card
#print axioms gain_mod
#print axioms slotRank_surj
#print axioms baseSlots_card
#print axioms len_inj
#print axioms evenNatural_card
#print axioms even_mult_count
#print axioms even_capacity_failure
#print axioms even_no_grouping
end InfiniteEvenCapacityFailure
