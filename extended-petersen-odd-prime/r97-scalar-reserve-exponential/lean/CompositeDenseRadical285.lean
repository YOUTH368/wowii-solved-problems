/- SPDX-License-Identifier: MIT -/
import CompositeScalarReserveFamily

namespace CompositeDenseRadical285
open Finset EPGGraph EPGGeneral EPGHole CompositeScalarReserveFamily CompositeExactParityCapacity

/-- One explicit reserve rank per block of 285, selected sufficiently
high to be admissible in both even and odd rainbow keys. -/
def denseRank (k j : ℕ) : ℕ := 285*(k/285-k/4560+j)+1

def denseRanks (k : ℕ) : Finset ℕ := (range (k/4560)).image (denseRank k)

theorem denseRanks_card (k : ℕ) : (denseRanks k).card=k/4560 := by
  unfold denseRanks
  rw [card_image_of_injective,card_range]
  intro a b he
  unfold denseRank at he
  omega

theorem dense_coprime (n a : ℕ) (hn : 0 < n) (hs : n.primeFactors={3,5,19})
    (h : a%285=1 ∨ a%285=2) : n.Coprime a := by
  by_contra! hnc
  obtain ⟨p,hp,hdn,hda⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hm : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hdn,by omega⟩
  rw [hs] at hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · have hz := Nat.mod_eq_zero_of_dvd hda
    omega
  · have hz := Nat.mod_eq_zero_of_dvd hda
    omega
  · have hz := Nat.mod_eq_zero_of_dvd hda
    omega

theorem denseRanks_sound (k i : ℕ) (hk : 4560 ≤ k)
    (hs : (4*k+1).primeFactors={3,5,19}) (hi : i∈denseRanks k) :
    1 ≤ i ∧ i ≤ k ∧ 7*k < 8*i ∧
      (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hj' := mem_range.mp hj
  unfold denseRank
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · apply dense_coprime (4*k+1) _ (by omega) hs
    left
    omega
  · apply dense_coprime (4*k+1) _ (by omega) hs
    right
    omega

theorem dense_capacity (k M : ℕ) (hn : 4*k+1=285*M)
    (hs : (4*k+1).primeFactors={3,5,19}) :
    2*k+2*(denseRanks k).card+imbalance (4*k+1) ≤ (4*k+1).totient := by
  have hφ : (4*k+1).totient=144*M := by
    rw [Nat.totient_eq_div_primeFactors_mul,hs]
    have h1 : (∏ p∈({3,5,19}:Finset ℕ),p)=285 := by decide
    have h2 : (∏ p∈({3,5,19}:Finset ℕ),(p-1))=144 := by decide
    rw [h1,h2,hn,Nat.mul_div_cancel_left M (by decide : 0 < 285),mul_comm]
  have himb : imbalance (4*k+1)=0 := by
    unfold imbalance
    rw [hs,if_pos]
    exact ⟨5,by simp,by decide⟩
  rw [denseRanks_card,himb,hφ]
  omega

/-- A dense-support example beyond the sparse prime-sum sufficient
conditions. Prime exponents are arbitrary. Its totient density 48/95
is just above one half, yet exponentially many literal connection sets
have optimal chromatic index by the exact arithmetic capacity. -/
theorem dense_radical_285_exponential (k M : ℕ) (hk : 4560 ≤ k)
    (hn : 4*k+1=285*M) (hs : (4*k+1).primeFactors={3,5,19}) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^((4*k+1)/18240) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨F,hF,hG⟩ := scalar_reserve_from_set k (by omega) (denseRanks k)
    (fun i hi=>denseRanks_sound k i hk hs hi) (dense_capacity k M hn hs)
  rw [denseRanks_card] at hF
  have he : (4*k+1)/18240=k/4560 := by omega
  exact ⟨F,by rwa [he],hG⟩

#print axioms denseRanks_card
#print axioms dense_coprime
#print axioms denseRanks_sound
#print axioms dense_capacity
#print axioms dense_radical_285_exponential
end CompositeDenseRadical285
