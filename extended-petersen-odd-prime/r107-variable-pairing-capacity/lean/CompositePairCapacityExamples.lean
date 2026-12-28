/- SPDX-License-Identifier: MIT -/
import CompositeActualFamilyQuotient
import CompositeVariablePairDefinitions

/-! Explicit admissible-key counterexamples to a universal connected-pair
completion strategy. These are not counterexamples to graph Class 1. -/
namespace CompositePairCapacityExamples
open Finset EPGHole EPGGraph OddEPG EvenEPG
open CompositeDependentMaskFamilies CompositeOddPowerSwapCount CompositeSafeSwapCount

def evenMask33 : Finset ℕ := {4,6}
def oddMask69 : Finset ℕ := {9,12,15}

theorem evenMask33_admissible : admissibleDependent 4 (subsetSwitch evenMask33) := by
  intro i hi
  have ht : 0 ≤ i ∧ i.toNat∈evenMask33 := of_decide_eq_true hi
  have h : i=4 ∨ i=6 := by
    have hd : i.toNat=4 ∨ i.toNat=6 := by simpa [evenMask33] using ht.2
    omega
  rcases h with rfl|rfl
  · right; decide
  · left; exact ⟨by decide,by decide,Or.inl (by decide)⟩

theorem oddMask69_admissible : ∀ i∈oddMask69,oddAllowed 17 (i:ℤ) := by
  intro i hi
  have h : i=9 ∨ i=12 ∨ i=15 := by simpa [oddMask69] using hi
  rcases h with rfl|rfl|rfl <;> norm_num [oddAllowed,bAllowed,bRank]

theorem oddMask69_zero_one : 0∉oddMask69 ∧ 1∉oddMask69 := by decide

def evenLayer33 : Finset (ZMod 33) := dependentLayer 4 evenMask33
noncomputable def oddLayer69 : Finset (ZMod 69) := oddSafeLayer 17 oddMask69

set_option maxRecDepth 100000 in
theorem evenLayer33_eq : evenLayer33={1,3,5,6,9,12,13,15} := by decide

set_option maxRecDepth 100000 in
theorem oddLayer69_eq : oddLayer69={1,3,5,7,9,11,13,15,18,19,21,24,25,27,30,31,33} := by decide

theorem evenLayer33_capacity :
    ((evenLayer33.image ZMod.val).filter (fun a=>3∣a)).card > (evenLayer33.image ZMod.val).card/2 := by
  rw [evenLayer33_eq]
  decide

theorem oddLayer69_capacity :
    ((oddLayer69.image ZMod.val).filter (fun a=>3∣a)).card > (oddLayer69.image ZMod.val).card/2 := by
  rw [oddLayer69_eq]
  decide

theorem evenLayer33_not_primeCapacity :
    ¬ CompositeVariablePairCapacity.PrimeCapacity 33 (evenLayer33.image ZMod.val) := by
  intro h
  exact (not_le_of_gt evenLayer33_capacity) (h 3 (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩))

theorem oddLayer69_not_primeCapacity :
    ¬ CompositeVariablePairCapacity.PrimeCapacity 69 (oddLayer69.image ZMod.val) := by
  intro h
  exact (not_le_of_gt oddLayer69_capacity) (h 3 (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩))

#print axioms evenLayer33_not_primeCapacity
#print axioms oddLayer69_not_primeCapacity
#print axioms evenMask33_admissible
#print axioms oddMask69_admissible
#print axioms oddMask69_zero_one
#print axioms evenLayer33_eq
#print axioms oddLayer69_eq
#print axioms evenLayer33_capacity
#print axioms oddLayer69_capacity
end CompositePairCapacityExamples
