/- SPDX-License-Identifier: MIT -/
import CompositeMixedBlockBits
namespace LowerSlotCompatibility

/-- Slot length selected by swapping the two original lengths. -/
def pick (a b : ℕ) (s layer : Bool) : ℕ := if s = layer then a else b

theorem diff3_iff (n x y : ℕ) (he : y = x + 3) :
    n.gcd (x.gcd y) = 1 ↔ ¬ (3 ∣ n ∧ 3 ∣ x) := by
  constructor
  · intro h ⟨hn,hx⟩
    have hy : 3 ∣ y := by rw [he]; exact Nat.dvd_add hx (by decide)
    have hd := Nat.dvd_gcd hn (Nat.dvd_gcd hx hy)
    rw [h] at hd
    omega
  · intro h
    by_contra! hn
    have hn' : ¬ n.Coprime (x.gcd y) := hn
    obtain ⟨p,hp,hpn,hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn'
    have hx := hpg.trans (Nat.gcd_dvd_left x y)
    have hy := hpg.trans (Nat.gcd_dvd_right x y)
    have hd := Nat.dvd_sub hy hx
    rw [show y-x=3 by omega] at hd
    have hp3 : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left hp.ne_one
    subst p
    exact h ⟨hpn,hx⟩

theorem lower_same (h a : ℕ) (ha : 3 ≤ a) (b : Bool) :
    (8*h+1).gcd ((pick (2*a-1) (2*a-2) b false).gcd
      (pick (2*(a-1)-1) (2*(a-1)-2) b false)) = 1 := by
  have h1 := CompositeIsolatedReserve.pair_folded_coprime (2*h) (a-1) a 1 (by omega) (by omega) (by omega) (by decide)
  have h2 := CompositeIsolatedReserve.pair_folded_coprime (2*h) (a-2) (a-1) 0 (by omega) (by omega) (by omega) (by decide)
  cases b
  · simpa [pick,Nat.gcd_comm,show 4*(2*h)+1=8*h+1 by omega] using h1
  · simpa [pick,Nat.gcd_comm,show 4*(2*h)+1=8*h+1 by omega,show 2*(a-2)=2*(a-1)-2 by omega,show 2*(a-1)=2*a-2 by omega] using h2

theorem lower_mixed_long (h a : ℕ) (ha : 3 ≤ a) :
    (8*h+1).gcd ((2*a-1).gcd (2*(a-1)-2))=1 ↔
      ¬ (3 ∣ (8*h+1) ∧ a%3=2) := by
  rw [Nat.gcd_comm (2*a-1)]
  rw [diff3_iff _ _ _ (by omega)]
  have he : 3 ∣ (2*(a-1)-2) ↔ a%3=2 := by omega
  rw [he]

theorem lower_mixed_short (h a : ℕ) (ha : 3 ≤ a) :
    (8*h+1).gcd ((2*a-2).gcd (2*(a-1)-1))=1 := by
  rw [show 2*a-2=1+(2*(a-1)-1) by omega,Nat.gcd_add_self_left]
  simp

/-- Exact simultaneous compatibility of the two lower consecutive ordinary slots. -/
theorem lower_block_iff (h a : ℕ) (ha : 3 ≤ a) (s t : Bool) :
    (∀ b : Bool, (8*h+1).gcd ((pick (2*a-1) (2*a-2) s b).gcd
      (pick (2*(a-1)-1) (2*(a-1)-2) t b))=1) ↔
      (3 ∣ (8*h+1) ∧ a%3=2 → s=t) := by
  have h0 := lower_same h a ha false
  have h1 := lower_same h a ha true
  simp only [pick,if_true,Bool.true_eq_false,if_false] at h0 h1
  cases s <;> cases t <;>
    simp [Bool.forall_bool,pick,h0,h1,lower_mixed_short h a ha,lower_mixed_long h a ha]

#print axioms diff3_iff
#print axioms lower_same
#print axioms lower_mixed_long
#print axioms lower_mixed_short
#print axioms lower_block_iff
end LowerSlotCompatibility
