/- SPDX-License-Identifier: MIT -/
import CompositeExactParityCounts
import CompositeParityCorrectionProduct
import CompositeReservedParityMatching

namespace CompositeExactParityCapacity
open CompositeExactParityCounts CompositeQuarterCount CompositeParityCorrectionProduct
open CompositeParityCountMatching CompositeParityMatchingEPG CompositeReservedParityMatching
open CompositeMatchingSafeEven CompositeUniversalOneUnit
open EPGGraph EPGGeneral EPGHole Finset

/-- Arithmetic imbalance depends only on the prime support, not exponents.
It vanishes whenever a factor prime is one modulo four. -/
def imbalance (n : ℕ) : ℕ :=
  if ∃ p∈n.primeFactors,p%4=1 then 0 else 2^n.primeFactors.card

theorem correction_eq_imbalance (n : ℕ) (hn : n%2=1) :
    correction n=(imbalance n:ℤ) := by
  rw [correction_odd_formula n hn]
  unfold imbalance
  split <;> simp

/-- Exact arithmetic capacity of the adjacent-pair reserve. This is an
iff about unit supply in the matching construction, not about the
necessity of the class-1 graph property. -/
theorem parity_capacity_iff (k L : ℕ) (hk : 0 < k) :
    (∀ b ≤ 1,2*(parityNonunits k b).card+L ≤ k) ↔
      2*k+2*L+imbalance (4*k+1) ≤ (4*k+1).totient := by
  obtain ⟨hE,hO⟩ := exact_parity_units k hk
  rw [correction_eq_imbalance (4*k+1) (by omega)] at hE hO
  have hE' := parity_counts_add k 0 (by decide)
  have hO' := parity_counts_add k 1 (by decide)
  constructor
  · intro h
    have h1 := h 1 (by decide)
    omega
  · intro h b hb
    interval_cases b <;> omega

theorem explicit_parity_capacity_default (k : ℕ) (hk : 2 ≤ k)
    (h : 2*k+imbalance (4*k+1) ≤ (4*k+1).totient) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  apply CompositeSparseSupportEPG.parity_count_default_chromaticIndex k hk
  have ht := (parity_capacity_iff k 0 (by omega)).mpr (by omega)
  intro b hb
  have hh := ht b hb
  omega

/-- Every selected adjacent pair of unit lengths can be reserved when
the arithmetic slack covers its cardinality. -/
theorem explicit_reserve_matching (k : ℕ) (U : Finset ℕ) (hk : 0 < k)
    (hU : ∀ i∈U,1 ≤ i ∧ i ≤ k ∧ (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i))
    (hcap : 2*k+2*U.card+imbalance (4*k+1) ≤ (4*k+1).totient) :
    ∃ P : ℕ→ℕ,ParityMatching k P ∧
      ∀ i∈U, ¬MatchingProtected k P (2*i-1) ∧ ¬MatchingProtected k P (2*i) :=
  reserved_parity_matching k U hk hU ((parity_capacity_iff k U.card hk).mpr hcap)

#print axioms correction_eq_imbalance
#print axioms parity_capacity_iff
#print axioms explicit_parity_capacity_default
#print axioms explicit_reserve_matching
end CompositeExactParityCapacity
