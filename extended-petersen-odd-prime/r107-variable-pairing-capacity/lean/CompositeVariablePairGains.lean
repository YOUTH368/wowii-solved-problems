/- SPDX-License-Identifier: MIT -/
import CompositeActualFamilyQuotient
import CompositeVariablePairDefinitions

/-! Two admitted masks genuinely extending the fixed pairing template.
The variable-pair graph bridge will use the two per-layer capacities. -/
namespace CompositeVariablePairGains
open Finset EPGHole EPGGraph OddEPG EvenEPG
open CompositeDependentMaskFamilies CompositeOddPowerSwapCount CompositeSafeSwapCount
open CompositeSignedEvenKey CompositeArbitrarySlotPairing CompositeEvenSlotCriterion
open CompositeVariablePairCapacity CompositeMixedMaskCount CompositeCompatibleKeyedLayer CompositeIsolatedRankLayers

def evenGain : Finset ℕ := {6}
def oddGain : Finset ℕ := {8}

theorem evenGain_admissible : admissibleDependent 4 (subsetSwitch evenGain) := by
  intro i hi
  have ht : 0 ≤ i ∧ i.toNat∈evenGain := of_decide_eq_true hi
  have h : i=6 := by
    have h6 : i.toNat=6 := by simpa [evenGain] using ht.2
    omega
  subst i
  left; exact ⟨by decide,by decide,Or.inl (by decide)⟩

theorem oddGain_admissible : ∀ i∈oddGain,oddAllowed 11 (i:ℤ) := by
  intro i hi
  have h : i=8 := by simpa [oddGain] using hi
  subst i
  norm_num [oddAllowed,aAllowed,aRank]

theorem oddGain_zero_one : 0∉oddGain ∧ 1∉oddGain := by decide

theorem evenGain_fixed_fails : ¬SlotsCompatible 8 (signedEvenDiff 4 (subsetSwitch evenGain)) := by
  intro h
  have he := (dependent_slots_iff 4 (by decide) _ evenGain_admissible).mp h 0 (by decide) (by decide) (by decide)
  have hn : subsetSwitch evenGain (slotRank 4 0:ℤ) ≠ subsetSwitch evenGain (slotRank 4 1:ℤ) := by decide
  exact hn he

theorem oddGain_fixed_fails : ¬BlockCompatible 11 oddGain := by
  intro h
  have he := h 1 (by decide) true
  have hn : (45:ℕ).gcd ((switchedLength oddGain true 8).gcd (switchedLength oddGain true 9))≠1 := by decide
  exact hn he

set_option maxRecDepth 100000 in
theorem evenGain_capacity (b : Bool) :
    PrimeCapacity 33 ((slotLengthSet (signedEvenDiff 4 (subsetSwitch evenGain) b)).image ZMod.val) := by
  intro p hp
  have hpr := Nat.mem_primeFactors.mp hp
  have hd : p∣3*11 := hpr.2.1
  rcases hpr.1.dvd_mul.mp hd with hd|hd
  · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 3)).mp hd
    subst p; cases b <;> decide
  · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 11)).mp hd
    subst p; cases b <;> decide

set_option maxRecDepth 100000 in
theorem oddGain_capacity (b : Bool) :
    PrimeCapacity 45 ((Icc 1 11).image (switchedLength oddGain b)) := by
  intro p hp
  have hpr := Nat.mem_primeFactors.mp hp
  have hd : p∣3*3*5 := hpr.2.1
  rcases hpr.1.dvd_mul.mp hd with hd|hd
  · have h3 : p∣3 := by rcases hpr.1.dvd_mul.mp hd with h|h <;> exact h
    have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 3)).mp h3
    subst p; cases b <;> decide
  · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 5)).mp hd
    subst p; cases b <;> decide

#print axioms evenGain_admissible
#print axioms oddGain_admissible
#print axioms oddGain_zero_one
#print axioms evenGain_fixed_fails
#print axioms oddGain_fixed_fails
#print axioms evenGain_capacity
#print axioms oddGain_capacity
end CompositeVariablePairGains
