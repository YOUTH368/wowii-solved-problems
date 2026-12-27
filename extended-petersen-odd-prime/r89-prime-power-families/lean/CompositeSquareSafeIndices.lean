/- SPDX-License-Identifier: MIT -/
import Mathlib

namespace CompositeSquareSafeIndices
open Finset

/-- Explicit rectangular family of pair ranks, lying in the first allowed
swap block and avoiding the protected root/quotient lengths. -/
def safeIndex (p j r : ℕ) : ℕ := p*(p/5+j)+r

def safePairIndices (p : ℕ) : Finset ℕ :=
  ((range (p/100)) ×ˢ (Icc 1 (p/2))).image fun jr => safeIndex p jr.1 jr.2

theorem safe_index_arithmetic (p h j r : ℕ) (hp : 100≤p)
    (hodd : p%2=1) (hn : 8*h+1=p*p)
    (hj : j<p/100) (hr0 : 1≤r) (hr : r≤p/2) :
    let i := safeIndex p j r
    h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i ∧ ¬ (p ∣ 2*i) ∧ ¬ (p ∣ (2*i-1)) ∧ p < 2*i-1 := by
  dsimp only
  let q := p/5+j
  let i := safeIndex p j r
  change h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i ∧ ¬ (p ∣ 2*i) ∧ ¬ (p ∣ (2*i-1)) ∧ p < 2*i-1
  have hi : i=p*q+r := rfl
  have hp2 : p*p ≥ 100*p := by
    simpa [mul_comm] using Nat.mul_le_mul_left p hp
  have hqlo : p≤5*q+4 := by dsimp [q]; omega
  have hmullo := Nat.mul_le_mul_left p hqlo
  have hilo : p*p≤5*i+4*p := by
    calc
      p*p≤p*(5*q+4) := hmullo
      _=5*(p*q)+4*p := by ring
      _≤5*i+4*p := by rw [hi]; omega
  have hqhi : 100*q≤21*p := by dsimp [q]; omega
  have hmulhi := Nat.mul_le_mul_left p hqhi
  have hihi : 100*i≤21*(p*p)+50*p := by
    have hm : 100*(p*q)≤21*(p*p) := by
      calc
        100*(p*q)=p*(100*q) := by ring
        _≤p*(21*p) := hmulhi
        _=21*(p*p) := by ring
    rw [hi]
    omega
  have hiBounds : h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i ∧ p < 2*i-1 := by omega
  have hr2 : 0<2*r ∧ 2*r<p := by omega
  have hr1 : 0<2*r-1 ∧ 2*r-1<p := by omega
  have heven : 2*i=2*r+p*(2*q) := by rw [hi]; ring
  have hoddEq : 2*i-1=(2*r-1)+p*(2*q) := by rw [heven]; omega
  have hmEven : (2*i)%p=2*r := by
    rw [heven,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr2.2]
  have hmOdd : (2*i-1)%p=2*r-1 := by
    rw [hoddEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr1.2]
  refine ⟨hiBounds.1,hiBounds.2.1,hiBounds.2.2.1,?_,?_,hiBounds.2.2.2⟩
  · intro hd
    have hz : (2*i)%p=0 := Nat.mod_eq_zero_of_dvd hd
    omega
  · intro hd
    have hz : (2*i-1)%p=0 := Nat.mod_eq_zero_of_dvd hd
    omega

theorem safe_index_injective (p : ℕ) (hp : 0<p) :
    Set.InjOn (fun jr : ℕ×ℕ => safeIndex p jr.1 jr.2) {jr | jr.2<p} := by
  rintro ⟨j,r⟩ h1 ⟨j',r'⟩ h2 he
  change r<p at h1
  change r'<p at h2
  change p*(p/5+j)+r=p*(p/5+j')+r' at he
  have hm := congrArg (fun x : ℕ => x%p) he
  rw [add_comm (p*(p/5+j)) r,add_comm (p*(p/5+j')) r',
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hm
  subst r'
  have hmul : p*(p/5+j)=p*(p/5+j') := Nat.add_right_cancel he
  have hj := Nat.eq_of_mul_eq_mul_left hp hmul
  exact Prod.ext (Nat.add_left_cancel hj) rfl

theorem card_safe_indices (p : ℕ) (hp : 100≤p) :
    (safePairIndices p).card=(p/100)*(p/2) := by
  unfold safePairIndices
  rw [card_image_of_injOn]
  · rw [card_product,card_range,Nat.card_Icc]
    simp
  · intro x hx y hy he
    have hx' := (mem_Icc.mp (mem_product.mp hx).2).2
    have hy' := (mem_Icc.mp (mem_product.mp hy).2).2
    exact safe_index_injective p (by omega) (show x.2<p by omega) (show y.2<p by omega) he

theorem safe_indices_sound (p h : ℕ) (hp : 100≤p) (hodd : p%2=1)
    (hn : 8*h+1=p*p) :
    ∀ i∈safePairIndices p,
      h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i ∧ ¬ (p ∣ 2*i) ∧ ¬ (p ∣ (2*i-1)) ∧ p < 2*i-1 := by
  intro i hi
  unfold safePairIndices at hi
  obtain ⟨⟨j,r⟩,hm,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hr⟩ := mem_product.mp hm
  exact safe_index_arithmetic p h j r hp hodd hn (mem_range.mp hj)
    (mem_Icc.mp hr).1 (mem_Icc.mp hr).2

theorem card_safe_switch_subsets (p : ℕ) (hp : 100≤p) :
    (safePairIndices p).powerset.card=2^((p/100)*(p/2)) := by
  rw [card_powerset,card_safe_indices p hp]

#print axioms safe_index_arithmetic
#print axioms safe_index_injective
#print axioms card_safe_indices
#print axioms safe_indices_sound
#print axioms card_safe_switch_subsets
end CompositeSquareSafeIndices
