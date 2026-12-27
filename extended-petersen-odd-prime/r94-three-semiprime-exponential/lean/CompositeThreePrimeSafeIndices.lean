/- SPDX-License-Identifier: MIT -/
import CompositeOddPowerSafeIndices

namespace CompositeThreePrimeSafeIndices
open Finset OddEPG

/-- Ranks in the unprotected middle band. Every rank is one modulo three,
so neither adjacent length is divisible by three. -/
def rank (q j : ℕ) : ℕ := 3*(11*q/50+j)+1

def threeSafeRanks (q : ℕ) : Finset ℕ := (range (q/40)).image (rank q)

theorem threeSafeRanks_card (q : ℕ) : (threeSafeRanks q).card=q/40 := by
  unfold threeSafeRanks
  rw [card_image_of_injective,card_range]
  intro i j he
  unfold rank at he
  omega

theorem threeSafeRanks_core (q k i : ℕ) (_hq : 200 ≤ q) (hn : 4*k+1=3*q)
    (hi : i∈threeSafeRanks q) :
    11*(3*q)  ≤  50*i+147 ∧ 200*i+400 ≤ 147*q ∧
    2 ≤ i ∧ i ≤ k ∧ i%3=1 ∧ q < 2*i-1 ∧ 2*i+4 ≤ 2*k := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hj' := mem_range.mp hj
  unfold rank
  omega

theorem threeSafeRanks_odd (q k i : ℕ) (hq : 200 ≤ q)
    (hn : 4*k+1=3*q) (hkodd : k%2=1) (hi : i∈threeSafeRanks q) :
    1 ≤ i ∧ i ≤ k ∧ oddAllowed k (i:ℤ) ∧ i%3=1 ∧ q < 2*i-1 ∧ 2*i+4 ≤ 2*k := by
  obtain ⟨hlo,hhi,hi0,hik,hm,hqlo,hkhi⟩ := threeSafeRanks_core q k i hq hn hi
  refine ⟨by omega,hik,?_,hm,hqlo,hkhi⟩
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

theorem threeSafeRanks_even (q h i : ℕ) (hq : 200 ≤ q)
    (hn : 8*h+1=3*q) (hi : i∈threeSafeRanks q) :
    h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i ∧ i%3=1 ∧ q < 2*i-1 ∧ 2*i+4 ≤ 4*h := by
  obtain ⟨hlo,hhi,hi0,hik,hm,hqlo,hkhi⟩ := threeSafeRanks_core q (2*h) i hq (by omega) hi
  omega

theorem threeSafeRanks_nondiv (q k i : ℕ) (hq : 200 ≤ q) (hn : 4*k+1=3*q)
    (hi : i∈threeSafeRanks q) :
    ¬3 ∣ (2*i-1) ∧ ¬3 ∣ 2*i ∧ ¬q ∣ (2*i-1) ∧ ¬q ∣ 2*i := by
  obtain ⟨_,_,_,_,hm,hlo,hhi⟩ := threeSafeRanks_core q k i hq hn hi
  have hnq (x : ℕ) (hx : q < x) (ht : x < 2*q) : ¬q ∣ x := by
    rintro ⟨j,hj⟩
    have hj1 : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> simp_all
    have hp := Nat.mul_le_mul_left q hj1
    omega
  refine ⟨?_,?_,hnq (2*i-1) hlo (by omega),hnq (2*i) (by omega) (by omega)⟩
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    omega
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    omega

#print axioms threeSafeRanks_card
#print axioms threeSafeRanks_core
#print axioms threeSafeRanks_odd
#print axioms threeSafeRanks_even
#print axioms threeSafeRanks_nondiv
end CompositeThreePrimeSafeIndices
