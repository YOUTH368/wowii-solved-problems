/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace CompositePrimeSupportBound
open Finset

def parityBad (k b : ℕ) : Finset ℕ :=
  ((Icc 1 (2*k)).filter (fun a=>a%2=b)).filter (fun a=>¬(4*k+1).Coprime a)

def parityMultiples (k b p : ℕ) : Finset ℕ :=
  ((Icc 1 (2*k)).filter (fun a=>a%2=b)).filter (fun a=>p∣a)

/-- For odd p, quotient by p preserves parity on multiples. -/
theorem odd_div_parity (p a : ℕ) (hp : p%2=1) (ha : p∣a) :
    (a/p)%2=a%2 := by
  have he := Nat.mul_div_cancel' ha
  have h := congrArg (fun z : ℕ=>z%2) he
  change (p*(a/p))%2=a%2 at h
  rw [Nat.mul_mod,hp,one_mul,Nat.mod_mod] at h
  exact h

/-- In a fixed parity half-layer of [1,2k], at most floor(k/p)+1
lengths are divisible by any odd p. -/
theorem parity_multiples_card (k b p : ℕ) (hp : 0 < p) (hodd : p%2=1) :
    (parityMultiples k b p).card ≤ k/p+1 := by
  classical
  have hcard : (parityMultiples k b p).card ≤ (range (k/p+1)).card := by
    apply card_le_card_of_injOn (fun a=>a/p/2)
    · intro a ha
      obtain ⟨ha',hd⟩ := mem_filter.mp ha
      have hab := mem_Icc.mp (mem_filter.mp ha').1
      have hq := Nat.mul_div_cancel' hd
      have hmul : p*(2*(a/p/2)) ≤ p*(a/p) := Nat.mul_le_mul_left p (by omega)
      rw [hq] at hmul
      have hm : p*(a/p/2) ≤ k := by
        have he : p*(2*(a/p/2))=2*(p*(a/p/2)) := by ring
        rw [he] at hmul
        omega
      have hle : a/p/2 ≤ k/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hm)
      apply mem_range.mpr
      change a/p/2 < k/p+1
      omega
    · intro a ha c hc he
      obtain ⟨ha',hda⟩ := mem_filter.mp ha
      obtain ⟨hc',hdc⟩ := mem_filter.mp hc
      have hpa := (odd_div_parity p a hodd hda).trans (mem_filter.mp ha').2
      have hpc := (odd_div_parity p c hodd hdc).trans (mem_filter.mp hc').2
      change a/p/2=c/p/2 at he
      have hq : a/p=c/p := by omega
      calc
        a=p*(a/p) := (Nat.mul_div_cancel' hda).symm
        _=p*(c/p) := by rw [hq]
        _=c := Nat.mul_div_cancel' hdc
  simpa only [card_range] using hcard

/-- Every nonunit is divisible by some prime factor of the modulus. -/
theorem nonunit_prime_factor (n a : ℕ) (hn : 0 < n) (hnu : ¬n.Coprime a) :
    ∃ p∈n.primeFactors, p∣a := by
  have hg0 : 0 < n.gcd a := Nat.gcd_pos_of_pos_left a hn
  have hg1 : n.gcd a ≠ 1 := hnu
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by exact hg1)
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd.trans (Nat.gcd_dvd_left _ _),by omega⟩,
    hd.trans (Nat.gcd_dvd_right _ _)⟩

theorem odd_modulus_prime_factor (k p : ℕ) (hp : p∈(4*k+1).primeFactors) :
    0 < p  ∧  p%2=1 := by
  obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hdvd
    have hz := Nat.mod_eq_zero_of_dvd hdvd
    omega
  exact ⟨hprime.pos,hprime.eq_two_or_odd.resolve_left hp2⟩

/-- A union bound on a fixed parity layer, preserving the prime support
rather than imposing any restriction on factorization exponents. -/
theorem parity_bad_support_bound (k b : ℕ) :
    (parityBad k b).card ≤ ∑ p∈(4*k+1).primeFactors, (k/p+1) := by
  classical
  let P := (4*k+1).primeFactors
  have hsub : parityBad k b⊆P.biUnion (parityMultiples k b) := by
    intro a ha
    obtain ⟨ha',hnu⟩ := mem_filter.mp ha
    obtain ⟨p,hp,hd⟩ := nonunit_prime_factor (4*k+1) a (by omega) hnu
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ha',hd⟩⟩
  calc
    _ ≤ (P.biUnion (parityMultiples k b)).card := card_le_card hsub
    _ ≤ ∑ p∈P,(parityMultiples k b p).card := card_biUnion_le
    _ ≤ ∑ p∈P,(k/p+1) := sum_le_sum (fun p hp =>
      parity_multiples_card k b p (odd_modulus_prime_factor k p hp).1 (odd_modulus_prime_factor k p hp).2)

theorem support_sum_bound (k s : ℕ) (P : Finset ℕ)
    (hs : P.card ≤ s) (hp : ∀ p∈P, 2*s+1 ≤ p)
    (hk : 2*s*(2*s+1) ≤ k) :
    (∑ p∈P,(k/p+1)) ≤ k/2 := by
  let D := 2*s+1
  let q := k/D
  have hq : 2*s ≤ q := (Nat.le_div_iff_mul_le (by dsimp [D]; omega)).mpr (by
    simpa [D] using hk)
  have hDq : D*q ≤ k := by simpa [q,mul_comm] using Nat.div_mul_le_self k D
  have hDpos : 0 < D := by dsimp [D]; omega
  have hsum : (∑ p∈P,(k/p+1)) ≤ P.card*(q+1) := by
    calc
      _ ≤ ∑ _p∈P,(q+1) := by
        apply sum_le_sum
        intro p hp'
        have hDp : D ≤ p := hp p hp'
        have hle : k/p ≤ q := Nat.div_le_div_left hDp hDpos
        exact Nat.add_le_add_right hle 1
      _=_ := by simp
  have hmul : P.card*(q+1) ≤ s*(q+1) := Nat.mul_le_mul_right _ hs
  have h2 : 2*(s*(q+1)) ≤ D*q := by
    dsimp [D]
    calc
      _=2*s*q+2*s := by ring
      _ ≤ 2*s*q+q := Nat.add_le_add_left hq _
      _=(2*s+1)*q := by ring
  have hfin : s*(q+1) ≤ k/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [mul_comm] using h2.trans hDq)
  exact hsum.trans (hmul.trans hfin)

theorem parity_bad_sparse_support (k s b : ℕ)
    (hs : (4*k+1).primeFactors.card ≤ s)
    (hp : ∀ p∈(4*k+1).primeFactors, 2*s+1 ≤ p)
    (hk : 2*s*(2*s+1) ≤ k) :
    (parityBad k b).card ≤ k/2 :=
  (parity_bad_support_bound k b).trans (support_sum_bound k s _ hs hp hk)

#print axioms odd_div_parity
#print axioms parity_multiples_card
#print axioms nonunit_prime_factor
#print axioms odd_modulus_prime_factor
#print axioms parity_bad_support_bound
#print axioms support_sum_bound
#print axioms parity_bad_sparse_support
end CompositePrimeSupportBound
