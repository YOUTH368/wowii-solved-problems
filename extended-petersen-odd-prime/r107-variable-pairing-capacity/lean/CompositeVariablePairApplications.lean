/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairGraph
import CompositeVariablePairGains
import CompositePairCapacityExamples
import CompositeVariablePairNecessity

namespace CompositeVariablePairApplications
open Finset EPGGraph EPGHole OddEPG EvenEPG
open CompositeVariablePairCapacity CompositeVariablePairGraph CompositeVariablePairGains CompositePairCapacityExamples
open CompositeDependentMaskFamilies CompositeOddPowerSwapCount CompositeSafeSwapCount CompositeSignedEvenKey CompositeBroadSignedFamily CompositeCompatibleKeyedLayer

theorem two_prime_grouping_iff_capacity (n : ℕ) (hn : n≠0) (X : Finset ℕ)
    (hp : n.primeFactors.card≤2) : CoprimeGrouping n X ↔ PrimeCapacity n X :=
  ⟨grouping_capacity n X,two_prime_capacity_sufficient n hn X hp⟩

theorem support33 : (33:ℕ).primeFactors.card≤2 := by
  have hX : (33:ℕ).primeFactors ⊆ ({3,11}:Finset ℕ) := by
    intro p hp
    have hpr := Nat.mem_primeFactors.mp hp
    have hd : p∣3*11 := hpr.2.1
    rcases hpr.1.dvd_mul.mp hd with hd|hd
    · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 3)).mp hd
      simp [he]
    · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 11)).mp hd
      simp [he]
  exact (card_le_card hX).trans (by decide)

theorem support45 : (45:ℕ).primeFactors.card≤2 := by
  have hX : (45:ℕ).primeFactors ⊆ ({3,5}:Finset ℕ) := by
    intro p hp
    have hpr := Nat.mem_primeFactors.mp hp
    have hd : p∣3*3*5 := hpr.2.1
    rcases hpr.1.dvd_mul.mp hd with hd|hd
    · have h3 : p∣3 := by rcases hpr.1.dvd_mul.mp hd with h|h <;> exact h
      have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 3)).mp h3
      simp [he]
    · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 5)).mp hd
      simp [he]
  exact (card_le_card hX).trans (by decide)

theorem evenGain_actual : HasChromaticIndex (extendedPetersen (dependentLayer 4 evenGain)) 17 := by
  apply capacity_even_actual 4 (subsetSwitch evenGain) (by decide) evenGain_admissible support33
  intro b
  have h := evenGain_capacity b
  unfold evenLayerSet layerLengths
  unfold slotLengthSet at h
  rw [image_image] at h
  exact h

theorem oddGain_actual : HasChromaticIndex (extendedPetersen (oddSafeLayer 11 oddGain)) 23 := by
  apply capacity_odd_actual 11 (by decide) (by decide) oddGain oddGain_zero_one.1 oddGain_admissible support45
  exact oddGain_capacity

theorem evenObstruction_no_grouping : ¬CoprimeGrouping 33 (evenLayer33.image ZMod.val) :=
  fun h=>evenLayer33_not_primeCapacity (grouping_capacity _ _ h)

theorem oddObstruction_no_grouping : ¬CoprimeGrouping 69 (oddLayer69.image ZMod.val) :=
  fun h=>oddLayer69_not_primeCapacity (grouping_capacity _ _ h)

#print axioms two_prime_grouping_iff_capacity
#print axioms evenGain_actual
#print axioms oddGain_actual
#print axioms evenObstruction_no_grouping
#print axioms oddObstruction_no_grouping
end CompositeVariablePairApplications
