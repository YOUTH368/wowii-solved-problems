/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Ring.Parity
namespace ExactBarrierArithmetic
open Finset

/-- For a finite collection of barriers, a leading coefficient separated
by two and a one-bit parity correction determine its exact maximum. -/
theorem exact_barrier {T : Type*} [DecidableEq T] (s : Finset T)
    (d c : T → ℕ) (m L C : ℕ)
    (hm : C + 2 ≤ m) (hCe : Even L)
    (he : ∀ t ∈ s, Even (d t))
    (hc : ∀ t ∈ s, Even (c t) ∧ c t ≤ L)
    (hup : ∀ t ∈ s, d t ≤ m * c t / 2 + C)
    (htop : ∀ t ∈ s, c t = L → m * L / 2 ≤ d t + 1 ∧ d t ≤ m * L / 2)
    (hex : ∃ t ∈ s, c t = L) :
    (∀ t ∈ s, d t ≤ 2 * (m * L / 4)) ∧
      ∃ t ∈ s, d t = 2 * (m * L / 4) := by
  have htop_eq : ∀ t ∈ s, c t = L → d t = 2 * (m * L / 4) := by
    intro t ht h
    obtain ⟨hlo,hhi⟩ := htop t ht h
    obtain ⟨u,hu⟩ := he t ht
    omega
  constructor
  · intro t ht
    by_cases h : c t = L
    · exact le_of_eq (htop_eq t ht h)
    · obtain ⟨hc_even,hc_le⟩ := hc t ht
      obtain ⟨a,ha⟩ := hc_even
      obtain ⟨b,hb⟩ := hCe
      have hab : a + 1 ≤ b := by omega
      have hmul : m * (a+1) ≤ m*b := Nat.mul_le_mul_left _ hab
      have hma : m * c t = 2 * (m*a) := by rw [ha,Nat.mul_add]; omega
      have hmb : m * L = 2 * (m*b) := by rw [hb,Nat.mul_add]; omega
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hbound := hup t ht
      omega
  · obtain ⟨t,ht,h⟩ := hex
    exact ⟨t,ht,htop_eq t ht h⟩

#print axioms exact_barrier
end ExactBarrierArithmetic
