/- SPDX-License-Identifier: MIT -/
import CompositeQuarterCount
import CompositeParityCountMatching
import CompositeSparseSupportEPG

namespace CompositeExactParityCounts
open Finset CompositeQuarterCount CompositeParityCountMatching CompositeSparseSupportEPG OneUnitGrouping
open EPGGraph EPGGeneral EPGHole CompositeParityMatchingEPG

theorem even_units_quarter (k : ℕ) :
    (parityUnits k 0).card=copCount (4*k+1) k := by
  classical
  let U := (Icc 1 k).filter (fun a => (4*k+1).Coprime a)
  have h2 : (4*k+1).Coprime 2 := by
    rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    omega
  have he : parityUnits k 0=U.image (fun a=>2*a) := by
    ext a
    simp only [parityUnits,paritySet,mem_filter,mem_Icc,mem_image,U]
    constructor
    · rintro ⟨⟨⟨ha,hA⟩,hm⟩,hc⟩
      have hEq : 2*(a/2)=a := by omega
      refine ⟨a/2,⟨⟨by omega,by omega⟩,?_⟩,hEq⟩
      have hc' : (4*k+1).Coprime (2*(a/2)) := hEq.symm ▸ hc
      exact (Nat.coprime_mul_iff_right.mp hc').2
    · rintro ⟨a,⟨⟨ha,hA⟩,hc⟩,rfl⟩
      exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,h2.mul_right hc⟩
  rw [he,card_image_of_injective _ (by intro a b h; dsimp at h; omega)]
  rfl

theorem parity_units_sum (k : ℕ) (hk : 0 < k) :
    2*((parityUnits k 0).card+(parityUnits k 1).card)=(4*k+1).totient := by
  classical
  let U := (Icc 1 (2*k)).filter (fun a => (4*k+1).Coprime a)
  have hU : U=parityUnits k 0∪parityUnits k 1 := by
    ext a
    simp only [U,parityUnits,paritySet,mem_filter,mem_union]
    constructor
    · rintro ⟨ha,hc⟩
      by_cases h0 : a%2=0
      · exact Or.inl ⟨⟨ha,h0⟩,hc⟩
      · exact Or.inr ⟨⟨ha,by omega⟩,hc⟩
    · rintro (⟨⟨ha,_⟩,hc⟩|⟨⟨ha,_⟩,hc⟩) <;> exact ⟨ha,hc⟩
  have hdis : Disjoint (parityUnits k 0) (parityUnits k 1) := by
    apply disjoint_left.mpr
    intro a ha hb
    have h0 := (mem_filter.mp (mem_filter.mp ha).1).2
    have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
    omega
  have hc := folded_unit_count k hk
  change 2*U.card=(4*k+1).totient at hc
  rw [hU,card_union_of_disjoint hdis] at hc
  exact hc

theorem exact_parity_units (k : ℕ) (hk : 0 < k) :
    4*((parityUnits k 0).card:ℤ)=((4*k+1).totient:ℕ)+correction (4*k+1) ∧
    4*((parityUnits k 1).card:ℤ)=((4*k+1).totient:ℕ)-correction (4*k+1) := by
  have he := quarter_formula (4*k+1) (by omega) (by omega)
  have hd : (4*k+1)/4=k := by omega
  rw [hd,←even_units_quarter k] at he
  have hsum := parity_units_sum k hk
  exact ⟨he,by omega⟩

/-- Exact scalar criterion, using the absolute Möbius correction;
equivalent to the availability of same-parity unit matching. -/
theorem parity_count_iff_correction (k : ℕ) (hk : 0 < k) :
    (∀ b  ≤  1,(parityNonunits k b).card  ≤  k/2) ↔
      4*((k-k/2:ℕ):ℤ)+|correction (4*k+1)|  ≤  ((4*k+1).totient:ℕ) := by
  obtain ⟨hE,hO⟩ := exact_parity_units k hk
  have hE' := parity_counts_add k 0 (by decide)
  have hO' := parity_counts_add k 1 (by decide)
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    by_cases hs : 0 ≤ correction (4*k+1)
    · rw [abs_of_nonneg hs]; omega
    · rw [abs_of_neg (by omega)]; omega
  · intro h b hb
    by_cases hs : 0 ≤ correction (4*k+1)
    · rw [abs_of_nonneg hs] at h
      interval_cases b <;> omega
    · rw [abs_of_neg (by omega)] at h
      interval_cases b <;> omega

theorem scalar_parity_default (k : ℕ) (hk : 2 ≤ k)
    (ht : 4*((k-k/2:ℕ):ℤ)+|correction (4*k+1)| ≤ ((4*k+1).totient:ℕ)) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) :=
  parity_count_default_chromaticIndex k hk ((parity_count_iff_correction k (by omega)).mpr ht)

#print axioms even_units_quarter
#print axioms parity_units_sum
#print axioms exact_parity_units
#print axioms parity_count_iff_correction
#print axioms scalar_parity_default
end CompositeExactParityCounts
