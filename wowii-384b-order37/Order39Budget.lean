import Order39MarkReserve

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem forty_triple_bonus_fast :
    ∀ m : Mask40, fastChoose 36 (fortyK false m) ≤ 3*fastChoose 35 (fortyK false m) := by
  decide +kernel

theorem forty_k_range (extra : Bool) (m : Mask40) :
    23 ≤ fortyK extra m ∧ fortyK extra m ≤ 24 := by
  unfold fortyK
  split <;> decide


theorem forty_low_budget_algebra (extra : Bool) (L Q a b : ℕ)
    (hc : 39-fortyHigh extra ≤ a+2*b) (hPair : 2*L ≤ Q)
    (hTriple : extra = false → Q ≤ 3*L) :
    (39-fortyHigh extra)*L ≤ a*L+b*Q ∧
      ((if extra then 2*L else Q) ≤ a*L+b*Q ∨
        (b = 0 ∧ a = 39-fortyHigh extra)) := by
  let q := 39-fortyHigh extra
  let W := a*L+b*Q
  have hBase : q*L ≤ W := calc
    _ ≤ (a+2*b)*L := Nat.mul_le_mul_right _ hc
    _ = a*L+b*(2*L) := by rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left b hPair) _
  refine ⟨hBase,?_⟩
  by_cases hb : 0 < b
  · have hW : Q ≤ W := by
      dsimp [W]
      have hB := Nat.mul_le_mul_right Q (show 1≤b by omega)
      rw [Nat.one_mul] at hB
      exact hB.trans (Nat.le_add_left _ _)
    cases extra
    · exact Or.inl hW
    · exact Or.inl (hPair.trans hW)
  · have hb0 : b=0 := by omega
    by_cases ha : a = q
    · exact Or.inr ⟨hb0,ha⟩
    · left
      change q ≤ a+2*b at hc
      cases he : extra
      · have hq : q=2 := by simp [q,he,fortyHigh]
        have hh3 : 3 ≤ a := by omega
        exact (hTriple he).trans ((Nat.mul_le_mul_right L hh3).trans (Nat.le_add_right _ _))
      · have hq : q=1 := by simp [q,he,fortyHigh]
        have hh2 : 2 ≤ a := by omega
        exact (Nat.mul_le_mul_right L hh2).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 14000 in
theorem forty_low_budget (extra : Bool) (m : Mask40) (a b : ℕ)
    (hc : 39-fortyHigh extra ≤ a+2*b) :
    let h := fortyHigh extra
    let k := fortyK extra m
    let W := a*(h-2).choose k + b*(h-1).choose k
    (39-h)*(h-2).choose k ≤ W ∧
    ((if extra then 2*(h-2).choose k else (h-1).choose k) ≤ W ∨
      (b = 0 ∧ a = 39-h)) := by
  let h := fortyHigh extra
  let k := fortyK extra m
  have hh : h=37 ∨ h=38 := by cases extra <;> decide
  have hk := forty_k_range extra m
  change 23 ≤ k ∧ k ≤ 24 at hk
  apply forty_low_budget_algebra extra ((h-2).choose k) ((h-1).choose k) a b hc
    (pair_bonus_dominates h k (by omega) (by omega))
  intro he
  change (fortyHigh extra-1).choose (fortyK extra m) ≤ 3*(fortyHigh extra-2).choose (fortyK extra m)
  rw [he]
  change (36 : ℕ).choose (fortyK false m) ≤ 3*(35 : ℕ).choose (fortyK false m)
  simpa only [fastChoose_eq] using forty_triple_bonus_fast m

/-- Isolate the small arithmetic append step from the actual graph proof.
This avoids reducing large binomial expressions under a cast. -/
theorem forty_extend_score (h k : ℕ) (m : Mask40) (p q s t : ℕ)
    (hpq : p ≤ q) (hst : s ≤ t)
    (hs : h.choose k*19 < fortyBase h k m+p+fortyGain h k s) :
    h.choose k*19 < fortyBase h k m+q+fortyGain h k t := by
  exact hs.trans_le (Nat.add_le_add (Nat.add_le_add_left hpq _) (fortyGain_mono h k hst))

#print axioms forty_low_budget
end Wowii384b.Kernel
