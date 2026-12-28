/- SPDX-License-Identifier: MIT -/
import AllKeyedLayerTransfer
import SemiprimeTripleLayer
import CompositeDependentChoiceCount

namespace SemiprimeKeyedGraph
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeKeyedLayer CompositeAbstractKeyedEPG CompositeVariablePairGraph
open CompositeSignedEvenKey CompositeBroadSignedFamily CompositeSafeSwapCount
open CompositeOddPowerSwapCount CompositeIsolatedRankLayers CompositeVariableOddFamily CompositeWideAllowedRanks
open AllKeyedLayerTransfer SemiprimeTripleLayer CompositeDependentChoiceCount
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Every k-element reduced direction set has a keyed Hamilton decomposition
for n=3q prime q≥7. This does not assert a rainbow key exists for every
connection set. -/
theorem semiprime_all_keyed (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) : AllKeyed k := by
  intro X hX hcard key
  exact keyed_semiprime_layer k q hq hq7 hn X hX hcard key

/-- Actual graph-level factorization for any supplied alternating rainbow
key at these semiprime moduli, with neither fixed-slot nor population caps. -/
theorem semiprime_rainbow_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (d : Bool→Fin k→V k)
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (f : Fin (2*k)→V k) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) :=
  all_keyed_rainbow_factors k (by omega) (semiprime_all_keyed k q hq hq7 hn) d hi hmem honto f hf hkey

theorem semiprime_even_factors (h q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*(2*h)+1=3*q) (sw : ℤ→Bool) (ha : admissibleDependent h sw) :
    HasFactors (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) :=
  all_even_factors h sw (by omega) ha (semiprime_all_keyed (2*h) q hq hq7 hn)

theorem semiprime_odd_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (hodd : k%2=1)
    (T : Finset ℕ) (hS : ∀ i∈T,oddAllowed k (i:ℤ)) :
    HasFactors (extendedPetersen (oddSafeLayer k T)) (2*k+1) :=
  all_odd_factors k (by omega) hodd T (semiprime_all_keyed k q hq hq7 hn) hS

theorem semiprime_even_class1 (h q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*(2*h)+1=3*q) (sw : ℤ→Bool) (ha : admissibleDependent h sw) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  classical
  exact hasFactors_chromaticIndex _ (semiprime_even_factors h q hq hq7 hn sw ha)

theorem semiprime_odd_class1 (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (hodd : k%2=1)
    (T : Finset ℕ) (hS : ∀ i∈T,oddAllowed k (i:ℤ)) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (semiprime_odd_factors k q hq hq7 hn hodd T hS)

/-- Entire independent ternary/binary even-choice family admitted, including
previously overloaded masks; exact count of literal connection sets. -/
theorem semiprime_even_family (h q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*(2*h)+1=3*q) :
    let d := h/3-(2*h+2)/9
    (dependentChoiceFamily h).card=2^(h-d)*3^d ∧
    ∀ R∈dependentChoiceFamily h,HasFactors (extendedPetersen R) (2*(2*h)+1) := by
  refine ⟨dependentChoiceFamily_simple_card h (by omega),?_⟩
  intro R hR
  obtain ⟨p,_,rfl⟩:=mem_image.mp hR
  exact semiprime_even_factors h q hq hq7 hn _ (choiceSwap_admissible _ _)

/-- All allowed odd-key ranks can now be switched independently without
a capacity restriction. Count is of literal connection sets. -/
theorem semiprime_odd_family (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (hodd : k%2=1) :
    (oddSafeFamily k (oddAllowedRanks k)).card=2^(oddAllowedRanks k).card ∧
    ∀ R∈oddSafeFamily k (oddAllowedRanks k),HasFactors (extendedPetersen R) (2*k+1) :=
  all_odd_family_factors k (by omega) hodd (semiprime_all_keyed k q hq hq7 hn)

#print axioms semiprime_all_keyed
#print axioms semiprime_rainbow_factors
#print axioms semiprime_even_factors
#print axioms semiprime_odd_factors
#print axioms semiprime_even_class1
#print axioms semiprime_odd_class1
#print axioms semiprime_even_family
#print axioms semiprime_odd_family
end SemiprimeKeyedGraph
