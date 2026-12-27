/- SPDX-License-Identifier: MIT -/
import LowerSlotCompatibility
namespace LowerSlotCompatibility

theorem unit_top_even (h : ℕ) : (8*h+1).gcd (4*h)=1 := by
  rw [show 8*h+1=1+2*(4*h) by omega, Nat.gcd_add_mul_right_left]
  simp

theorem cross_odd (h : ℕ) (hh : 1≤h) : (8*h+1).gcd ((4*h-1).gcd (2*h-1))=1 := by
  rw [show 4*h-1=1+2*(2*h-1) by omega,Nat.gcd_add_mul_right_left]
  simp

theorem cross_even (h : ℕ) : (8*h+1).gcd ((4*h).gcd (2*h-2))=1 := by
  rw [←Nat.gcd_assoc,unit_top_even,Nat.gcd_one_left]

theorem cross_short (h : ℕ) : (8*h+1).gcd ((4*h).gcd (2*h-1))=1 := by
  rw [←Nat.gcd_assoc,unit_top_even,Nat.gcd_one_left]

theorem cross_long_iff (h : ℕ) (hh : 1≤h) :
    (8*h+1).gcd ((4*h-1).gcd (2*h-2))=1 ↔ ¬ 3 ∣ 8*h+1 := by
  constructor
  · intro hg hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    have h1 : 3∣(4*h-1) := by omega
    have h2 : 3∣(2*h-2) := by omega
    have he := Nat.dvd_gcd hd (Nat.dvd_gcd h1 h2)
    rw [hg] at he
    omega
  · intro hd
    by_contra! hnc
    have hnc' : ¬ (8*h+1).Coprime ((4*h-1).gcd (2*h-2)) := hnc
    obtain ⟨p,hp,hpn,hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc'
    have h1 := hpg.trans (Nat.gcd_dvd_left _ _)
    have h2 := hpg.trans (Nat.gcd_dvd_right _ _)
    have h3 := Nat.dvd_sub h1 (Nat.dvd_mul_left_of_dvd h2 2)
    rw [show 4*h-1-2*(2*h-2)=3 by omega] at h3
    have he : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 |>.resolve_left hp.ne_one
    subst p
    exact hd hpn

theorem cross_block_iff (h : ℕ) (hh : 1≤h) (s t : Bool) :
    (∀ b : Bool, (8*h+1).gcd ((pick (4*h-1) (4*h) s b).gcd
      (pick (2*h-1) (2*h-2) t b))=1) ↔
      (3 ∣ (8*h+1) → s=t) := by
  cases s <;> cases t <;> simp [Bool.forall_bool,pick,cross_odd h hh,cross_even h,cross_short h,cross_long_iff h hh]

theorem closure_block (h : ℕ) : (8*h+1).gcd ((3:ℕ).gcd 1)=1 ∧
      (8*h+1).gcd ((2:ℕ).gcd (2*h))=1 := by
  constructor
  · simp
  · have h2 : (8*h+1).gcd 2=1 := by
      rw [show 8*h+1=1+(4*h)*2 by omega,Nat.gcd_add_mul_right_left]
      simp
    rw [←Nat.gcd_assoc,h2,Nat.gcd_one_left]

#print axioms unit_top_even
#print axioms cross_odd
#print axioms cross_even
#print axioms cross_short
#print axioms cross_long_iff
#print axioms cross_block_iff
#print axioms closure_block
end LowerSlotCompatibility
