/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairNecessity
import CompositeWideAllowedRanks
import CompositeOddPowerSwapCount

namespace InfiniteOddCapacityFailure
open Finset OddEPG CompositeWideAllowedRanks CompositeSafeSwapCount CompositeOddPowerSwapCount
open CompositeVariablePairCapacity

def k (t : ℕ) := 36*t+17
def oddMask (t : ℕ) : Finset ℕ :=
  (Icc (12*t+8) (k t)).filter (fun i=>i%3=0)
def rankLen (T : Finset ℕ) (i : ℕ) := if i∈T then 2*i else 2*i-1
def oddNatural (t : ℕ) : Finset ℕ := (Icc 1 (k t)).image (rankLen (oddMask t))

theorem rankLen_inj (T : Finset ℕ) (m : ℕ) : Set.InjOn (rankLen T) ↑(Icc 1 m) := by
  intro a ha b hb he
  simp only [mem_coe,mem_Icc] at ha hb
  unfold rankLen at he
  split at he <;> split at he <;> omega

theorem oddMask_allowed (t : ℕ) : oddMask t⊆oddAllowedRanks (k t) := by
  intro i hi
  obtain ⟨hI,hm⟩ := mem_filter.mp hi
  have hI' := mem_Icc.mp hI
  have hk4 : k t%4=1 := by unfold k; omega
  have hkR : oddSpecial (k t)=27*t+13 := by unfold oddSpecial; rw [if_neg (by omega)]; unfold k; omega
  have hkC : collisionTarget (k t)=90*t+46 := by
    unfold collisionTarget
    rw [hkR,if_neg (by omega)]
    unfold k
    omega
  apply odd_rank_allowed_of_not_exception (k t) i (by unfold k; omega) (by unfold k; omega) hI'.2
  · unfold k at *
    omega
  · intro he
    rw [oddExceptions,mem_insert] at he
    rcases he with he|he
    · omega
    · rw [collisionRanks,mem_filter] at he
      obtain ⟨_,he⟩ := he
      omega

theorem oddMask_card (t : ℕ) : (oddMask t).card=8*t+3 := by
  have he : oddMask t=(Icc (4*t+3) (12*t+5)).image (3*·) := by
    ext i
    simp only [oddMask,mem_filter,mem_Icc,mem_image,k]
    constructor
    · intro hi
      exact ⟨i/3,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he,card_image_of_injOn,Nat.card_Icc]
  · omega
  · intro a _ b _ he
    dsimp at he
    omega

def baseMult (t : ℕ) : Finset ℕ := (Icc 1 (k t)).filter (fun i=>i%3=2)

theorem baseMult_card (t : ℕ) : (baseMult t).card=12*t+6 := by
  have he : baseMult t=(range (12*t+6)).image (fun j=>3*j+2) := by
    ext i
    simp only [baseMult,mem_filter,mem_Icc,mem_image,mem_range,k]
    constructor
    · intro hi
      exact ⟨i/3,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he,card_image_of_injOn,card_range]
  intro a _ b _ he
  dsimp at he
  omega

theorem oddNatural_card (t : ℕ) : (oddNatural t).card=k t := by
  rw [oddNatural,card_image_of_injOn (rankLen_inj _ _),Nat.card_Icc]
  omega

theorem odd_mask_mult_count (t : ℕ) :
    ((oddNatural t).filter (fun a=>3∣a)).card=20*t+9 := by
  have hsub : oddMask t⊆Icc 1 (k t) := by
    intro i hi
    have H := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨by omega,H.2⟩
  have hd : Disjoint (baseMult t) (oddMask t) := by
    apply disjoint_left.mpr
    intro i hi hj
    have hm := (mem_filter.mp hi).2
    have hn := (mem_filter.mp hj).2
    omega
  have hU : baseMult t∪oddMask t⊆Icc 1 (k t) :=
    union_subset (filter_subset _ _) hsub
  have he : (oddNatural t).filter (fun a=>3∣a)=
      (baseMult t∪oddMask t).image (rankLen (oddMask t)) := by
    ext a
    rw [oddNatural,mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hdvd⟩
      refine ⟨i,mem_union.mpr ?_,rfl⟩
      by_cases ht : i∈oddMask t
      · exact Or.inr ht
      · left
        have hi0 := (mem_Icc.mp hi).1
        rw [rankLen,if_neg ht] at hdvd
        exact mem_filter.mpr ⟨hi,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      refine ⟨⟨i,hU hi,rfl⟩,?_⟩
      rcases mem_union.mp hi with hi|hi
      · have ht : i∉oddMask t := fun hm=>disjoint_left.mp hd hi hm
        have hi0 := (mem_Icc.mp (mem_filter.mp hi).1).1
        have hm := (mem_filter.mp hi).2
        rw [rankLen,if_neg ht]
        omega
      · rw [rankLen,if_pos hi]
        have hm := (mem_filter.mp hi).2
        omega
  rw [he,card_image_of_injOn,card_union_of_disjoint hd,baseMult_card,oddMask_card]
  · omega
  · exact (rankLen_inj _ _).mono hU

/-- All these admissible wide-key masks overload the multiples of three
in one layer. No jointly coprime pair grouping can cover them, even after an
arbitrary allowed unit reserve. This is not a statement of graph Class 2. -/
theorem odd_capacity_failure (t : ℕ) : ¬PrimeCapacity (4*k t+1) (oddNatural t) := by
  intro H
  have hp : 3∈(4*k t+1).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨by decide,by unfold k; omega,by omega⟩
  have hc := H 3 hp
  rw [oddNatural_card,odd_mask_mult_count] at hc
  unfold k at hc
  omega

theorem odd_no_grouping (t : ℕ) : ¬CoprimeGrouping (4*k t+1) (oddNatural t) :=
  fun h=>odd_capacity_failure t (grouping_capacity _ _ h)

#print axioms rankLen_inj
#print axioms oddMask_allowed
#print axioms oddMask_card
#print axioms baseMult_card
#print axioms oddNatural_card
#print axioms odd_mask_mult_count
#print axioms odd_capacity_failure
#print axioms odd_no_grouping
end InfiniteOddCapacityFailure
