/- SPDX-License-Identifier: MIT -/
import OddEPGWideFamily

namespace CompositeOddPowerSafeIndices
open Finset OddEPG

/-- Explicit rectangular family of pair ranks, lying in the first allowed
swap block and avoiding the protected root/quotient lengths. -/
def oddPowerSafeIndex (p B j r : ℕ) : ℕ := p*(B/5+j)+r

def oddPowerSafePairIndices (p B : ℕ) : Finset ℕ :=
  ((range (B/200)) ×ˢ (Icc 1 (p/2))).image fun jr => oddPowerSafeIndex p B jr.1 jr.2

theorem odd_power_safe_index_arithmetic (p B k j r : ℕ) (hp : 3 ≤ p) (hB : 200 ≤ B)
    (hodd : p%2=1) (hkodd : k%2=1) (hn : 4*k+1=p*B)
    (hj : j < B/200) (hr0 : 1 ≤ r) (hr : r ≤ p/2) :
    let i := oddPowerSafeIndex p B j r
    1 ≤ i ∧ i ≤ k ∧ oddAllowed k (i:ℤ) ∧ ¬ (p ∣ (2*i-1)) ∧ ¬ (p ∣ 2*i) ∧ B  <  2*i-1 := by
  dsimp only
  let q := B/5+j
  let i := oddPowerSafeIndex p B j r
  change 1 ≤ i ∧ i ≤ k ∧ oddAllowed k (i:ℤ) ∧ ¬ (p ∣ (2*i-1)) ∧ ¬ (p ∣ 2*i) ∧ B  <  2*i-1
  have hi : i=p*q+r := rfl
  have hpB : p*B ≥ 200*p := by
    simpa [mul_comm] using Nat.mul_le_mul_left p hB
  have hBp : 3*B ≤ p*B := Nat.mul_le_mul_right B hp
  have hqlo : B ≤ 5*q+4 := by dsimp [q]; omega
  have hmullo := Nat.mul_le_mul_left p hqlo
  have hilo : p*B ≤ 5*i+4*p := by
    calc
      p*B ≤ p*(5*q+4) := hmullo
      _=5*(p*q)+4*p := by ring
      _ ≤ 5*i+4*p := by rw [hi]; omega
  have hqhi : 200*q ≤ 41*B := by dsimp [q]; omega
  have hmulhi := Nat.mul_le_mul_left p hqhi
  have hihi : 200*i ≤ 41*(p*B)+100*p := by
    have hm : 200*(p*q) ≤ 41*(p*B) := by
      calc
        200*(p*q)=p*(200*q) := by ring
        _ ≤ p*(41*B) := hmulhi
        _=41*(p*B) := by ring
    rw [hi]
    omega
  have hiBounds : 1 ≤ i ∧ i ≤ k ∧ k+5 ≤ 3*i ∧ B < 2*i-1 := by omega
  have hiAllowed : oddAllowed k (i:ℤ) := by
    have hnI : 4*(k:ℤ)+1=(p:ℤ)*B := by exact_mod_cast hn
    have hLo : (p:ℤ)*B ≤ 5*(i:ℤ)+4*(p:ℤ) := by exact_mod_cast hilo
    have hHi : 200*(i:ℤ) ≤ 41*((p:ℤ)*B)+100*(p:ℤ) := by exact_mod_cast hihi
    have hpb : 200*(p:ℤ) ≤ (p:ℤ)*B := by exact_mod_cast hpB
    have hpm : 3 ≤ (p:ℤ) := by exact_mod_cast hp
    have hbm : 200 ≤ (B:ℤ) := by exact_mod_cast hB
    have hlow : 2 ≤ (i:ℤ) := by omega
    by_cases h3 : k%4=3
    · let r : ℤ := 3*((k:ℤ)+1)/4
      have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
      have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
      have hri : r < (i:ℤ) := by omega
      have hcol : 3*(i:ℤ) < (k:ℤ)+2*r := by omega
      simp only [oddAllowed,if_pos h3]
      change aAllowed (k:ℤ) r (i:ℤ)
      unfold aAllowed aRank
      rw [if_neg (by omega)]
      exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
    · have h1 : k%4=1 := by omega
      let r : ℤ := (3*(k:ℤ)+1)/4
      have hm : (k:ℤ)%4=1 := by exact_mod_cast h1
      have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
      have hri : r < (i:ℤ) := by omega
      have hcol : 3*(i:ℤ) < (k:ℤ)+2*r := by omega
      simp only [oddAllowed,if_neg h3]
      change bAllowed (k:ℤ) r (i:ℤ)
      unfold bAllowed bRank
      rw [if_neg (by omega)]
      exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
  have hr2 : 0 < 2*r ∧ 2*r < p := by omega
  have hr1 : 0 < 2*r-1 ∧ 2*r-1 < p := by omega
  have heven : 2*i=2*r+p*(2*q) := by rw [hi]; ring
  have hoddEq : 2*i-1=(2*r-1)+p*(2*q) := by rw [heven]; omega
  have hmEven : (2*i)%p=2*r := by
    rw [heven,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr2.2]
  have hmOdd : (2*i-1)%p=2*r-1 := by
    rw [hoddEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr1.2]
  refine ⟨hiBounds.1,hiBounds.2.1,hiAllowed,?_,?_,hiBounds.2.2.2⟩
  · intro hd
    have hz : (2*i-1)%p=0 := Nat.mod_eq_zero_of_dvd hd
    omega
  · intro hd
    have hz : (2*i)%p=0 := Nat.mod_eq_zero_of_dvd hd
    omega

theorem odd_power_safe_index_injective (p B : ℕ) (hp : 0 < p) :
    Set.InjOn (fun jr : ℕ×ℕ => oddPowerSafeIndex p B jr.1 jr.2) {jr | jr.2 < p} := by
  rintro ⟨j,r⟩ h1 ⟨j',r'⟩ h2 he
  change r < p at h1
  change r' < p at h2
  change p*(B/5+j)+r=p*(B/5+j')+r' at he
  have hm := congrArg (fun x : ℕ => x%p) he
  rw [add_comm (p*(B/5+j)) r,add_comm (p*(B/5+j')) r',
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hm
  subst r'
  have hmul : p*(B/5+j)=p*(B/5+j') := Nat.add_right_cancel he
  have hj := Nat.eq_of_mul_eq_mul_left hp hmul
  exact Prod.ext (Nat.add_left_cancel hj) rfl

theorem card_odd_power_safe_indices (p B : ℕ) (hp : 3 ≤ p) :
    (oddPowerSafePairIndices p B).card=(B/200)*(p/2) := by
  unfold oddPowerSafePairIndices
  rw [card_image_of_injOn]
  · rw [card_product,card_range,Nat.card_Icc]
    simp
  · intro x hx y hy he
    have hx' := (mem_Icc.mp (mem_product.mp hx).2).2
    have hy' := (mem_Icc.mp (mem_product.mp hy).2).2
    exact odd_power_safe_index_injective p B (by omega) (show x.2 < p by omega) (show y.2 < p by omega) he

theorem odd_power_safe_indices_sound (p B k : ℕ) (hp : 3 ≤ p) (hB : 200 ≤ B) (hodd : p%2=1) (hkodd : k%2=1)
    (hn : 4*k+1=p*B) :
    ∀ i∈oddPowerSafePairIndices p B,
      1 ≤ i ∧ i ≤ k ∧ oddAllowed k (i:ℤ) ∧ ¬ (p ∣ (2*i-1)) ∧ ¬ (p ∣ 2*i) ∧ B  <  2*i-1 := by
  intro i hi
  unfold oddPowerSafePairIndices at hi
  obtain ⟨⟨j,r⟩,hm,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hr⟩ := mem_product.mp hm
  exact odd_power_safe_index_arithmetic p B k j r hp hB hodd hkodd hn (mem_range.mp hj)
    (mem_Icc.mp hr).1 (mem_Icc.mp hr).2

theorem card_odd_power_safe_switch_subsets (p B : ℕ) (hp : 3 ≤ p) :
    (oddPowerSafePairIndices p B).powerset.card=2^((B/200)*(p/2)) := by
  rw [card_powerset,card_odd_power_safe_indices p B hp]

#print axioms odd_power_safe_index_arithmetic
#print axioms odd_power_safe_index_injective
#print axioms card_odd_power_safe_indices
#print axioms odd_power_safe_indices_sound
#print axioms card_odd_power_safe_switch_subsets
end CompositeOddPowerSafeIndices
