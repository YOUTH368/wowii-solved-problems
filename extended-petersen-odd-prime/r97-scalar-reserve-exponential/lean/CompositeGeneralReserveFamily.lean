/- SPDX-License-Identifier: MIT -/
import CompositeReserveRankBound
import CompositeReservedParityMatching
import CompositeMatchingSafeOdd
import CompositeMatchingSafeEven

namespace CompositeGeneralReserveFamily
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG
open CompositeReservedParityMatching CompositeMatchingSafeOdd CompositeMatchingSafeEven
open CompositeSafeSwapCount CompositeOddPowerSwapCount CompositeReserveRankBound
open CompositeParityCountMatching CompositePrimeSupportBound

/-- The high rank band is admissible for either odd key ordering,
including exclusion of the special-rank collision. -/
theorem high_rank_oddAllowed (k i : ℕ) (hk : 32 ≤ k) (hkodd : k%2=1)
    (hi : i ≤ k) (hHigh : 7*k < 8*i) : oddAllowed k (i:ℤ) := by
  by_cases h3 : k%4=3
  · let s : ℤ := 3*((k:ℤ)+1)/4
    have hmod : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hs : 4*s=3*((k:ℤ)+1) := by dsimp [s]; omega
    have hiS : s  <  (i:ℤ) := by omega
    have hCollision : (k:ℤ)+2*s  <  3*(i:ℤ) := by omega
    rw [oddAllowed,if_pos h3]
    change aAllowed k s i
    refine ⟨⟨by omega,by omega⟩,by omega,by omega,?_⟩
    rw [aRank,if_neg (by omega)]
    omega
  · have h1 : k%4=1 := by omega
    let s : ℤ := (3*(k:ℤ)+1)/4
    have hmod : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hs : 4*s=3*(k:ℤ)+1 := by dsimp [s]; omega
    have hiS : s  <  (i:ℤ) := by omega
    have hCollision : (k:ℤ)+2*s+3  <  3*(i:ℤ) := by omega
    rw [oddAllowed,if_neg h3]
    change bAllowed k s i
    refine ⟨⟨by omega,by omega⟩,by omega,by omega,?_⟩
    rw [bRank,if_neg (by omega)]
    omega

theorem reserve_even_family (h : ℕ) (hh : 16 ≤ h) (U : Finset ℕ)
    (hU : ∀ i∈U,1 ≤ i  ∧  i ≤ 2*h  ∧  7*(2*h) < 8*i  ∧ 
      (4*(2*h)+1).Coprime (2*i-1)  ∧  (4*(2*h)+1).Coprime (2*i))
    (hcount : ∀ b ≤ 1,2*(parityNonunits (2*h) b).card+U.card ≤ 2*h) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))), F.card=2^U.card  ∧ 
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨P,hm,hprotect⟩ := reserved_parity_matching (2*h) U (by omega)
    (fun i hi=>⟨(hU i hi).1,(hU i hi).2.1,(hU i hi).2.2.2⟩) hcount
  refine ⟨safeFamily h U,?_,?_⟩
  · exact safeFamily_card h U (by omega) (fun i hi=>⟨(hU i hi).1,(hU i hi).2.1⟩)
  · intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have htU : T⊆U := mem_powerset.mp hT
    apply matching_safe_even_from_indices h P (subsetSwitch T) (by omega) hm
    intro a ha
    have ht : 0 ≤ a  ∧  a.toNat∈T := of_decide_eq_true ha
    obtain ⟨ha1,ha2,ha3,_,_⟩ := hU _ (htU ht.2)
    exact ⟨ht.1,by omega,ha2,by omega,hprotect _ (htU ht.2)⟩

theorem reserve_odd_family (k : ℕ) (hk : 32 ≤ k) (hkodd : k%2=1) (U : Finset ℕ)
    (hU : ∀ i∈U,1 ≤ i  ∧  i ≤ k  ∧  7*k < 8*i  ∧ 
      (4*k+1).Coprime (2*i-1)  ∧  (4*k+1).Coprime (2*i))
    (hcount : ∀ b ≤ 1,2*(parityNonunits k b).card+U.card ≤ k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^U.card  ∧ 
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨P,hm,hprotect⟩ := reserved_parity_matching k U (by omega)
    (fun i hi=>⟨(hU i hi).1,(hU i hi).2.1,(hU i hi).2.2.2⟩) hcount
  refine ⟨oddSafeFamily k U,?_,?_⟩
  · exact oddSafeFamily_card k U (fun i hi=>⟨(hU i hi).1,(hU i hi).2.1⟩)
  · intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have htU : T⊆U := mem_powerset.mp hT
    apply matching_safe_odd_from_indices k (by omega) hkodd P hm (subsetSwitch T)
    intro a ha
    have ht : 0 ≤ a  ∧  a.toNat∈T := of_decide_eq_true ha
    have hc : (a.toNat:ℤ)=a := by omega
    obtain ⟨ha1,ha2,ha3,_,_⟩ := hU _ (htU ht.2)
    obtain ⟨hop,hep⟩ := hprotect _ (htU ht.2)
    have had := high_rank_oddAllowed k a.toNat hk hkodd ha2 ha3
    refine ⟨by rwa [hc] at had,?_,?_⟩
    · have he : (2*a-1).toNat=2*a.toNat-1 := by omega
      rwa [he]
    · have he : (2*a).toNat=2*a.toNat := by omega
      rwa [he]

/-- General reserve theorem: every subset of the simultaneously
reserved high ranks gives a distinct literal connection set. -/
theorem reserve_family (k : ℕ) (hk : 32 ≤ k) (U : Finset ℕ)
    (hU : ∀ i∈U,1 ≤ i  ∧  i ≤ k  ∧  7*k < 8*i  ∧ 
      (4*k+1).Coprime (2*i-1)  ∧  (4*k+1).Coprime (2*i))
    (hcount : ∀ b ≤ 1,2*(parityNonunits k b).card+U.card ≤ k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^U.card  ∧ 
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  by_cases ho : k%2=1
  · exact reserve_odd_family k hk ho U hU hcount
  · let h := k/2
    have he : k=2*h := by dsimp [h]; omega
    have hh : 16 ≤ h := by omega
    rw [he] at hU hcount ⊢
    exact reserve_even_family h hh U hU hcount

/-- A flexible explicit count criterion using sums over distinct prime
factors; no uniform lower bound on their sizes is imposed. -/
theorem reserve_sum_exponential (k q : ℕ) (hk : 32 ≤ k)
    (hscore : q+2*(∑ p∈(4*k+1).primeFactors,((k/8)/p+1)) ≤ k/8)
    (hsupply : 2*(∑ p∈(4*k+1).primeFactors,(k/p+1))+k/8 ≤ k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), 2^q ≤ F.card  ∧ 
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let U := safeRanks k
  have hscore' := safeRanks_card_lower k
  have hUcard : q ≤ U.card := by change q ≤ (safeRanks k).card; omega
  have hcount : ∀ b ≤ 1,2*(parityNonunits k b).card+U.card ≤ k := by
    intro b _hb
    have hN := parity_bad_support_bound k b
    have hU := safeRanks_upper k
    change 2*(parityBad k b).card+(safeRanks k).card ≤ k
    omega
  obtain ⟨F,hF,hG⟩ := reserve_family k hk U (safeRanks_sound k) hcount
  exact ⟨F,hF.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hUcard,hG⟩

/-- A support-only exponential lower bound, uniform in factorization
exponents and the number of distinct prime factors. For n=4k+1 the
exponent floor(k/32) equals floor(n/128). -/
theorem sparse_support_exponential (k s : ℕ)
    (hs : (4*k+1).primeFactors.card ≤ s)
    (hp : ∀ p∈(4*k+1).primeFactors,4*s+1 ≤ p)
    (hk : 128*(s+1) ≤ k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), 2^((4*k+1)/128) ≤ F.card  ∧ 
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let U := safeRanks k
  have hscore := safeRanks_sparse_linear k s hs hp hk
  have hcount : ∀ b ≤ 1,2*(parityNonunits k b).card+U.card ≤ k := by
    intro b _hb
    exact safeRanks_sparse_supply k s b hs hp hk
  obtain ⟨F,hF,hG⟩ := reserve_family k (by omega) U (safeRanks_sound k) hcount
  have he : (4*k+1)/128=k/32 := by omega
  rw [he]
  exact ⟨F,hF.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hscore,hG⟩

#print axioms high_rank_oddAllowed
#print axioms reserve_even_family
#print axioms reserve_odd_family
#print axioms reserve_family
#print axioms reserve_sum_exponential
#print axioms sparse_support_exponential
end CompositeGeneralReserveFamily
