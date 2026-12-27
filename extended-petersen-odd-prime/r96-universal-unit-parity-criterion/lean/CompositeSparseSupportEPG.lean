/- SPDX-License-Identifier: MIT -/
import CompositePrimeSupportBound
import CompositeParityCountMatching
import CompositeUniversalOneUnit

namespace CompositeSparseSupportEPG
open Finset EPGGraph EPGGeneral EPGOrbit EPGHole CompositeParityMatchingEPG
open CompositeParityCountMatching CompositeUniversalOneUnit CompositePrimeSupportBound

/-- The exact same-parity cardinal test implies the literal odd/even
extended Petersen graph has optimal chromatic index. Unlike the global
totient sufficient condition, this uses counts on each side. -/
theorem parity_count_default_chromaticIndex (k : ℕ) (hk : 2 ≤ k)
    (hN : ∀ b ≤ 1,(parityNonunits k b).card ≤ k/2) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  obtain ⟨P,hm⟩ := parity_matching_from_counts k (universal_one_unit k (by omega)) hN
  exact matching_default_chromaticIndex k hk P hm

/-- A simple sufficient arithmetic condition without any prime-power
or semiprime factorization restriction. -/
theorem prime_support_sum_default (k : ℕ) (hk : 2 ≤ k)
    (h : (∑ p∈(4*k+1).primeFactors,(k/p+1)) ≤ k/2) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  apply parity_count_default_chromaticIndex k hk
  intro b _hb
  exact (parity_bad_support_bound k b).trans h

/-- At most s distinct prime factors, all at least 2s+1, yield the
default odd/even graph theorem for every k≥2s(2s+1), without any
restriction on the exponents of those factors. -/
theorem sparse_support_default (k s : ℕ) (hk : 2 ≤ k)
    (hs : (4*k+1).primeFactors.card ≤ s)
    (hp : ∀ p∈(4*k+1).primeFactors, 2*s+1 ≤ p)
    (hk' : 2*s*(2*s+1) ≤ k) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) :=
  prime_support_sum_default k hk (support_sum_bound k s _ hs hp hk')

theorem three_sparse_prime_support_default (k : ℕ) (hk : 42 ≤ k)
    (hs : (4*k+1).primeFactors.card ≤ 3)
    (hp : ∀ p∈(4*k+1).primeFactors, 7 ≤ p) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) :=
  sparse_support_default k 3 (by omega) hs hp hk

#print axioms parity_count_default_chromaticIndex
#print axioms prime_support_sum_default
#print axioms sparse_support_default
#print axioms three_sparse_prime_support_default
end CompositeSparseSupportEPG
