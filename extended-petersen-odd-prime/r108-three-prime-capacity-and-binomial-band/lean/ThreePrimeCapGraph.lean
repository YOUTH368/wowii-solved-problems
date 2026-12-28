/- SPDX-License-Identifier: MIT -/
import ThreePrimeCapOnly
import CompositeVariablePairGraph

namespace ThreePrimeCapOnly
open Finset CompositeVariablePairCapacity CompositeVariablePairGraph
open CompositeBroadSignedFamily CompositeSignedEvenKey CompositeSafeSwapCount
open CompositeIsolatedRankLayers CompositeOddPowerSwapCount EPGGraph EPGHole CompositeAbstractKeyedEPG
open OddEPG EvenEPG

/-- All admissible even-key masks are handled whenever both layers meet the
single population cap (vacuous when the modulus is not divisible by three),
for any modulus with at most three distinct prime divisors. -/
theorem cap_only_even_actual (h : ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (ha : admissibleDependent h sw) (hp : (4*(2*h)+1).primeFactors.card≤3)
    (hc : ∀ b,3∣4*(2*h)+1 → ((evenLayerSet h sw b).filter (fun a=>3∣a)).card≤h) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  apply grouped_even_actual h sw hh ha
  intro b
  have hcard : (evenLayerSet h sw b).card=2*h :=
    layerLengths_card (2*h) _ (signedEvenDiff_injective h sw hh) b
  have hX : evenLayerSet h sw b⊆Icc 1 (2*(2*h)) :=
    layerLengths_subset (2*h) _ (signedEvenDiff_positive h sw hh) b
  exact (cap_only_three_primes (2*h) _ hcard hX hp).mpr (fun hd=>by
    have he := hc b hd
    omega)

theorem cap_only_odd_actual (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (h0 : 0∉T) (hS : ∀ i∈T,oddAllowed k (i:ℤ))
    (hp : (4*k+1).primeFactors.card≤3)
    (hc : ∀ b,3∣4*k+1 → ((oddLayerSet k T b).filter (fun a=>3∣a)).card≤k/2) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) := by
  apply grouped_odd_actual k hk hodd T h0 _ hS
  intro b
  have hcard : (oddLayerSet k T b).card=k := by
    unfold oddLayerSet
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj he
      have hi1 : i ∈ Set.Ici 1 := (mem_Icc.mp hi).1
      have hj1 : j ∈ Set.Ici 1 := (mem_Icc.mp hj).1
      exact switched_inj T b hi1 hj1 he
  have hX : oddLayerSet k T b⊆Icc 1 (2*k) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact switched_mem k T b i hi
  exact (cap_only_three_primes k _ hcard hX hp).mpr (hc b)

#print axioms cap_only_even_actual
#print axioms cap_only_odd_actual
end ThreePrimeCapOnly
