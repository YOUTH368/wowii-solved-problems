/- SPDX-License-Identifier: MIT -/
import ThreeSupportExact
import CompositeFourPrimeDischarge

namespace ThreePrimeReserveArithmetic
open Finset CompositeOrdinaryCriterion ThreeSupportPeel CompositeSupportBridge
  CompositeReserveCompletion CompositeVariablePairCapacity

/-- Distinct primes are coprime; the elementary proof fixes the orientation of divisibility. -/
theorem distinct_prime_coprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr (fun hd=>hne
    ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one))

/-- The exact number of positive multiples of p not divisible by three
in the full interval, provided p and three are coprime. -/
theorem nonthree_full_count (L p : ℕ) (hp : p.Coprime 3) :
    ((Ioc 0 L).filter (fun a=>p∣a ∧ ¬3∣a)).card = L/p-(L/p)/3 := by
  let Y := (Ioc 0 L).filter (fun a=>p∣a)
  have h1 : Y.filter (fun a=>3∣a)=(Ioc 0 L).filter (fun a=>p*3∣a) := by
    ext a
    simp only [Y,mem_filter]
    constructor
    · rintro ⟨⟨ha,hpa⟩,h3a⟩
      exact ⟨ha,hp.mul_dvd_of_dvd_of_dvd hpa h3a⟩
    · rintro ⟨ha,hpa⟩
      exact ⟨⟨ha,(dvd_mul_right p 3).trans hpa⟩,(dvd_mul_left 3 p).trans hpa⟩
  have h2 : Y.filter (fun a=>¬3∣a)=(Ioc 0 L).filter (fun a=>p∣a ∧ ¬3∣a) := by
    ext a
    simp only [Y,mem_filter]
    tauto
  have h := card_filter_add_card_filter_not (s:=Y) (fun a=>3∣a)
  rw [h1,h2] at h
  dsimp [Y] at h
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div,←Nat.div_div_eq_div_mul] at h
  omega

theorem remove_third_monotone (a b : ℕ) (h : a≤b) : a-a/3≤b-b/3 := by omega

/-- Robust arbitrary-subset bound: monotonicity is on the quotient, not on
the difference between two unrelated divisor bounds. -/
theorem nonthree_subset_bound (L p v : ℕ) (X : Finset ℕ)
    (hX : X⊆Icc 1 L) (hv : 0<v) (hpv : v≤p) (hp : p.Coprime 3) :
    (X.filter (fun a=>p∣a ∧ ¬3∣a)).card ≤ L/v-(L/v)/3 := by
  have hEq : Icc 1 L=Ioc 0 L := by ext x; simp [Nat.one_le_iff_ne_zero]
  rw [hEq] at hX
  calc
    _ ≤ ((Ioc 0 L).filter (fun a=>p∣a ∧ ¬3∣a)).card :=
      card_le_card (filter_subset_filter _ hX)
    _ = L/p-(L/p)/3 := nonthree_full_count L p hp
    _ ≤ L/v-(L/v)/3 := remove_third_monotone _ _ (Nat.div_le_div_left hpv hv)

/-- A uniform floor inequality for every k≥26. The unbounded regime is
linear Presburger arithmetic, while the bounded remainder is a finite
kernel calculation. -/
theorem three_floor_reserve (k : ℕ) (hk : 26≤k) :
    ((2*k)/5-((2*k)/5)/3)+((2*k)/7-((2*k)/7)/3)+(2*k)/105≤k/2 := by
  by_cases hh : 110≤k
  · omega
  · interval_cases k <;> decide

#print axioms distinct_prime_coprime
#print axioms nonthree_full_count
#print axioms remove_third_monotone
#print axioms nonthree_subset_bound
#print axioms three_floor_reserve
end ThreePrimeReserveArithmetic
