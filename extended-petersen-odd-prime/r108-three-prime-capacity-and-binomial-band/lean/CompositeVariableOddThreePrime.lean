/- SPDX-License-Identifier: MIT -/
import CompositeVariableOddFamily
import ThreePrimeCapGraph

namespace CompositeVariableOddThreePrime
open Finset CompositeVariableOddFamily CompositeVariablePairGraph CompositeVariablePairPrimeThree
open CompositeOddLayerThreeCount CompositeWideAllowedRanks CompositeOddPowerSwapCount
open EPGGraph EPGOrbit EPGHole EPGGeneral ThreePrimeCapOnly

theorem variableFamily_three_actual (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hp : (4*k+1).primeFactors.card≤3) (h3 : 3∣4*k+1) :
    ∀ R∈variableFamily k,HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  intro R hR
  obtain ⟨T,hT,hcap,rfl⟩ := (variableFamily_mem k R h3).mp hR
  apply cap_only_odd_actual k hk hodd T (allowed_nonzero k T hT) (allowed_switches k T hT) hp
  intro b hd
  exact (prime_capacity_iff_three k _ (oddLayerSet_subset k T b) (oddLayerSet_card k T b)).mp (hcap b) hd

theorem allAllowed_three_no_three (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hp : (4*k+1).primeFactors.card≤3) (hn3 : ¬3∣4*k+1) :
    (oddSafeFamily k (oddAllowedRanks k)).card=2^(oddAllowedRanks k).card ∧
      ∀ R∈oddSafeFamily k (oddAllowedRanks k),HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  refine ⟨oddSafeFamily_card k _ (fun a ha=>mem_Icc.mp (allowed_subset k ha)),?_⟩
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  have ht := mem_powerset.mp hT
  exact cap_only_odd_actual k hk hodd T (allowed_nonzero k T ht) (allowed_switches k T ht) hp
    (fun _ hd=>False.elim (hn3 hd))

#print axioms variableFamily_three_actual
#print axioms allAllowed_three_no_three
end CompositeVariableOddThreePrime
