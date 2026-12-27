/- SPDX-License-Identifier: MIT -/
import CompositeRadicalQuota
import CompositeSafeRankResidues
import CompositeFixedRadicalFamily

namespace CompositeDensityReserveFamily
open Finset EPGGraph EPGGeneral EPGHole CompositeScalarReserveFamily CompositeExactParityCapacity
open CompositeFixedRadicalCapacity CompositeSafeRankResidues CompositeHighRankBlocks CompositeRadicalQuota
open CompositeReserveRankBound

def highBlockRanks (k : ℕ) : Finset ℕ :=
    blockRanks (radical (4*k+1)) k (safeResidues (4*k+1) (radical (4*k+1)))

theorem highBlockRanks_card (k : ℕ) :
    (highBlockRanks k).card =
      blockCount (radical (4*k+1)) k*adjacentMass (4*k+1) := by
  have hR : ∀ r∈safeResidues (4*k+1) (radical (4*k+1)),1 ≤ r ∧ r≤radical (4*k+1) := by
    intro r hr
    exact mem_Icc.mp (mem_filter.mp hr).1
  unfold highBlockRanks
  rw [blockRanks_card _ _ (radical_pos _) _ hR,
    safeResidues_card _ _ (by omega) (by omega) rfl]
  rfl

theorem highBlockRanks_sound (k i : ℕ) (hi : i∈highBlockRanks k) :
    1 ≤ i ∧ i≤k ∧ 7*k<8*i ∧ (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i) := by
  let n:=4*k+1
  let D:=radical n
  obtain ⟨⟨j,r⟩,hj,rfl⟩ := mem_image.mp hi
  have hj' := mem_range.mp (mem_product.mp hj).1
  have hr := mem_filter.mp (mem_product.mp hj).2
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr.1
  obtain ⟨h1,h2,h3⟩ := blockRank_high D k j r (radical_pos n) hj' hr1 hr2
  have hperiod := (safeResidues_period n D r (k/D-blockCount D k+j) (by omega) rfl hr1).mpr hr.2
  exact ⟨h1,h2,h3,hperiod⟩

/-- Exact constructive quota: min(number of all eligible ranks in full
high radical periods, same-parity matching reserve capacity). -/
theorem density_reserve_family (k : ℕ) (hk : 32≤k)
    (hbase : 2*k+imbalance (4*k+1)≤(4*k+1).totient) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^(reserveQuota k) ∧
       ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  have hq : reserveQuota k≤(highBlockRanks k).card := by
    rw [highBlockRanks_card]
    exact Nat.min_le_left _ _
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hq
  obtain ⟨F,hF,hG⟩ := scalar_reserve_from_set k hk U
    (fun i hi=>highBlockRanks_sound k i (hU hi))
    (by rw [hc]; exact quota_capacity k hbase)
  exact ⟨F,by rwa [hc] at hF,hG⟩

/-- Fixed-support exponent coefficient:
 min(∏(p−2), 8(2∏(p−1)−D))/(32D), up to an additive 2D
loss in the binary exponent. -/
theorem fixed_density_reserve_family (k : ℕ)
    (hk : 32≤k) (hkD : (radical (4*k+1))^2≤k)
    (hdensity : radical (4*k+1)<2*totientRadical (4*k+1)) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      2^((4*k+1)*densityNumerator (4*k+1)/(32*radical (4*k+1))-
          2*radical (4*k+1))≤F.card ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  have h := radical_capacity k _ rfl (by simpa [pow_two] using hkD) hdensity
  have hbase : 2*k+imbalance (4*k+1)≤(4*k+1).totient := by omega
  obtain ⟨F,hF,hG⟩ := density_reserve_family k hk hbase
  refine ⟨F,?_,hG⟩
  rw [hF]
  exact Nat.pow_le_pow_right (by decide) (quota_density_lower k hbase hdensity)

#print axioms highBlockRanks_card
#print axioms highBlockRanks_sound
#print axioms density_reserve_family
#print axioms fixed_density_reserve_family
end CompositeDensityReserveFamily
