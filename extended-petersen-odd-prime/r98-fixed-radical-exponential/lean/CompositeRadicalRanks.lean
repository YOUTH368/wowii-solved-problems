/- SPDX-License-Identifier: MIT -/
import CompositeScalarReserveFamily

namespace CompositeRadicalRanks
open Finset EPGGraph EPGGeneral EPGHole CompositeScalarReserveFamily

def radicalRank (D k j : ℕ) : ℕ := D*(k/D-k/(16*D)+j)+1

def radicalRanks (D k : ℕ) : Finset ℕ := (range (k/(16*D))).image (radicalRank D k)

theorem radicalRanks_card (D k : ℕ) (hD : 0<D) :
    (radicalRanks D k).card=k/(16*D) := by
  unfold radicalRanks
  rw [card_image_of_injective,card_range]
  intro a b he
  unfold radicalRank at he
  have hh : D*(k/D-k/(16*D)+a)=D*(k/D-k/(16*D)+b) := by omega
  have heq := Nat.eq_of_mul_eq_mul_left hD hh
  omega

theorem radicalRank_high (D k j : ℕ) (hD : 0<D) (hk : 16*D≤k)
    (hj : j<k/(16*D)) : 1≤radicalRank D k j ∧ radicalRank D k j≤k ∧
       7*k<8*radicalRank D k j := by
  let Q := k/D
  let L := k/(16*D)
  have hQL : L≤Q := by
    dsimp [L,Q]
    exact Nat.div_le_div_left (by omega) hD
  have hq : D*Q≤k := by simpa [Q,mul_comm] using Nat.div_mul_le_self k D
  have hq' : k<D*Q+D := by
    have hh := Nat.mod_add_div k D
    have hr := Nat.mod_lt k hD
    dsimp [Q]
    omega
  have hL : 16*(D*L)≤k := by
    dsimp [L]
    rw [←mul_assoc,mul_comm (16*D)]
    exact Nat.div_mul_le_self k (16*D)
  have hI : Q-L+j+1≤Q := by omega
  have hmul := Nat.mul_le_mul_left D hI
  have hsplit : D*(Q-L)+D*L=D*Q := by rw [← Nat.mul_add, Nat.sub_add_cancel hQL]
  change 1≤D*(Q-L+j)+1 ∧ D*(Q-L+j)+1≤k ∧ 7*k<8*(D*(Q-L+j)+1)
  rw [Nat.mul_add]
  rw [Nat.mul_add, Nat.mul_one] at hmul
  rw [Nat.mul_add] at hmul
  omega

theorem radical_coprime_pair (n D t : ℕ) (_hn : 0<n) (hodd : ¬2∣n)
    (hD : ∀ p∈n.primeFactors,p∣D) :
    n.Coprime (2*(D*t+1)-1) ∧ n.Coprime (2*(D*t+1)) := by
  have hc : n.Coprime (D*t+1) := by
    by_contra! hnc
    obtain ⟨p,hp,hdn,hda⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hdp : p∣D := hD p (Nat.mem_primeFactors.mpr ⟨hp,hdn,by omega⟩)
    have hdpt : p∣D*t := dvd_mul_of_dvd_left hdp _
    have hv : p∣1 := by simpa using Nat.dvd_sub hda hdpt
    exact hp.not_dvd_one hv
  constructor
  · by_contra! hnc
    obtain ⟨p,hp,hdn,hda⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hdp : p∣D := hD p (Nat.mem_primeFactors.mpr ⟨hp,hdn,by omega⟩)
    have hdpt : p∣2*(D*t) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdp _) _
    have he : 2*(D*t+1)-1=2*(D*t)+1 := by omega
    rw [he] at hda
    have hv : p∣1 := by simpa using Nat.dvd_sub hda hdpt
    exact hp.not_dvd_one hv
  · apply (Nat.Coprime.mul_right ?_ hc)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm

theorem radicalRanks_sound (k D i : ℕ) (hD : 0<D) (hk : 16*D≤k)
    (hs : ∀ p∈(4*k+1).primeFactors,p∣D) (hi : i∈radicalRanks D k) :
    1 ≤ i ∧ i ≤ k ∧ 7*k < 8*i ∧ (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,hb,hc⟩ := radicalRank_high D k j hD hk (mem_range.mp hj)
  have hp := radical_coprime_pair (4*k+1) D (k/D-k/(16*D)+j) (by omega) (by omega) hs
  exact ⟨ha,hb,hc,hp⟩

theorem radical_exponent_eq (k D : ℕ) :
    (4*k+1)/(64*D)=k/(16*D) := by
  have he : 64*D=4*(16*D) := by omega
  rw [he, ←Nat.div_div_eq_div_mul]
  have h : (4*k+1)/4=k := by omega
  rw [h]

#print axioms radicalRanks_card
#print axioms radicalRank_high
#print axioms radical_coprime_pair
#print axioms radicalRanks_sound
#print axioms radical_exponent_eq
end CompositeRadicalRanks
