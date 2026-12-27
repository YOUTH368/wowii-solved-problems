/- SPDX-License-Identifier: MIT -/
import CompositeUniversalOneUnit
import TotientSignedFamilies
import LayerSpecificEPG

namespace CompositeUniversalTotientEPG
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG EvenEPG
open CompositePairCycles CompositeUnitNormalize CompositeFourPrimeEPG CompositeSignedFamilies
open TotientEPG TotientSignedFamilies LayerSpecificEPG CompositeUniversalOneUnit

/-- Actual one-unit grouping no longer invokes an external Hamilton-pair
assumption. The alternating key and totient bound remain essential. -/
theorem universal_totient_rainbow (k : ℕ) (hk : 0 < k)
    (ht : 3*k+k%2 ≤ (4*k+1).totient)
    (d : Bool → Fin k → CompositeUnitNormalize.V k)
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1), ∃ b i,d b i=x)
    (f : Fin (2*k) → CompositeUnitNormalize.V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) :=
  totient_rainbow_chromaticIndex k hk ht (universal_one_unit k hk) d hi hmem honto f hf hkey

theorem universal_layer_count_rainbow (k : ℕ) (hk : 0 < k)
    (d : Bool → Fin k → CompositeUnitNormalize.V k)
    (ht : ∀ b, (((Finset.univ : Finset (Fin k)).image (fun i => (d b i).val)).filter
      (fun a => ¬(4*k+1).Coprime a)).card ≤ k/2)
    (hi : Function.Injective (fun p : Bool × Fin k => d p.1 p.2))
    (hmem : ∀ b i, d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1), ∃ b i,d b i=x)
    (f : Fin (2*k) → CompositeUnitNormalize.V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) :=
  layer_count_rainbow_chromaticIndex k hk (universal_one_unit k hk) d ht hi hmem honto f hf hkey

theorem universal_odd_totient (k : ℕ) (sw : ℤ→Bool)
    (hk : 3 ≤ k) (hodd : k%2=1)
    (ht : 3*k+k%2 ≤ (4*k+1).totient)
    (hS : ∀ i, sw i=true → oddAllowed k i) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k sw)) (2*k+1) :=
  odd_totient_prescribed_chromaticIndex k sw hk hodd ht (universal_one_unit k (by omega)) hS

theorem universal_even_independent_totient (h : ℕ) (sw : ℤ→Bool)
    (hh : 1 ≤ h) (ht : 3*(2*h)+(2*h)%2 ≤ (4*(2*h)+1).totient)
    (ha : admissible h sw) :
    HasChromaticIndex (extendedPetersen (compositeEvenLengths h sw)) (2*(2*h)+1) :=
  even_totient_independent_chromaticIndex h sw hh ht (universal_one_unit (2*h) (by omega)) ha

theorem universal_even_dependent_totient (h : ℕ) (sw : ℤ→Bool)
    (hh : 1 ≤ h) (ht : 3*(2*h)+(2*h)%2 ≤ (4*(2*h)+1).totient)
    (ha : admissibleDependent h sw) :
    HasChromaticIndex (extendedPetersen (compositeEvenLengths h sw)) (2*(2*h)+1) :=
  even_totient_dependent_chromaticIndex h sw hh ht (universal_one_unit (2*h) (by omega)) ha

#print axioms universal_totient_rainbow
#print axioms universal_layer_count_rainbow
#print axioms universal_odd_totient
#print axioms universal_even_independent_totient
#print axioms universal_even_dependent_totient
end CompositeUniversalTotientEPG
