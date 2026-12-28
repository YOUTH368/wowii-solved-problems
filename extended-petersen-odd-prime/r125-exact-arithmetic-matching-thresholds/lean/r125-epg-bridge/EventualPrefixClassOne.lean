/- SPDX-License-Identifier: MIT -/
import ThresholdKeyTransfer
import EventualRainbowKey

namespace EventualPrefixClassOne
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open PrimeSupportCounts PrimeExtremal EventualRainbowKey ThresholdKeyTransfer

/-- The large-order threshold is uniform in the radical and connection set.
No supplied-key hypothesis is needed: the prior eventual rainbow-key
theorem supplies it for any literal half of the reduced directions. -/
theorem eventual_class1_of_prefix_test :
    ∃ N:ℕ, ∀ (P:Finset ℕ) (m k:ℕ), N ≤ 4*k+1 →
      (∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) → P.Nonempty →
      prodP P*m=4*k+1 → 2^P.card+1 ≤ m → 5 ≤ m →
      (∀ j∈Icc 1 P.card,prodP (primePrefix P j) <
        2*((prodP (primePrefix P j)).totient-1)) →
      ∀ R:Finset (ZMod (4*k+1)),R⊆positiveLengths (4*k+1) → R.card=k →
        HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_literal_keys
  refine ⟨max N 5,?_⟩
  intro P m k hlarge hP hPn hn hm hm5 ht R hR hc
  have hk0 : 0 < k := by have := (le_max_right N 5).trans hlarge; omega
  obtain ⟨K⟩:=hN k ((le_max_left _ _).trans hlarge) R hR hc
  exact class1_of_prefix_test hP hPn hn hm hm5 hk0 ht K

#print axioms eventual_class1_of_prefix_test
end EventualPrefixClassOne
