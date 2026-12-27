/- SPDX-License-Identifier: MIT -/
import CompositeExactParityCapacity
import CompositeGeneralReserveFamily

namespace CompositeScalarReserveFamily
open Finset EPGGraph EPGGeneral EPGHole
open CompositeExactParityCapacity CompositeGeneralReserveFamily CompositeReserveRankBound

/-- Only the desired number L of safe ranks has to fit the arithmetic
reserve capacity. There is no need to reserve the entire high band. -/
theorem scalar_reserve_exponential (k L : ℕ) (hk : 32 ≤ k)
    (hscore : L ≤ (safeRanks k).card)
    (hcap : 2*k+2*L+imbalance (4*k+1) ≤ (4*k+1).totient) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^L ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨U,hU,hcard⟩ := exists_subset_card_eq hscore
  have hc : ∀ b ≤ 1,2*(CompositeParityCountMatching.parityNonunits k b).card+U.card ≤ k := by
    rw [hcard]
    exact (parity_capacity_iff k L (by omega)).mpr hcap
  obtain ⟨F,hF,hG⟩ := reserve_family k hk U (fun i hi=>safeRanks_sound k i (hU hi)) hc
  exact ⟨F,by rwa [hcard] at hF,hG⟩

theorem scalar_reserve_sum (k L : ℕ) (hk : 32 ≤ k)
    (hscore : L+2*(∑ p∈(4*k+1).primeFactors,((k/8)/p+1)) ≤ k/8)
    (hcap : 2*k+2*L+imbalance (4*k+1) ≤ (4*k+1).totient) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^L ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  apply scalar_reserve_exponential k L hk _ hcap
  have h := safeRanks_card_lower k
  omega

/-- Stronger general criterion using any explicit safe high-rank set U;
does not rely on the union bound for safe offsets. -/
theorem scalar_reserve_from_set (k : ℕ) (hk : 32 ≤ k) (U : Finset ℕ)
    (hU : ∀ i∈U,1 ≤ i ∧ i ≤ k ∧ 7*k < 8*i ∧
      (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i))
    (hcap : 2*k+2*U.card+imbalance (4*k+1) ≤ (4*k+1).totient) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^U.card ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) :=
  reserve_family k hk U hU ((parity_capacity_iff k U.card (by omega)).mpr hcap)

#print axioms scalar_reserve_exponential
#print axioms scalar_reserve_sum
#print axioms scalar_reserve_from_set
end CompositeScalarReserveFamily
