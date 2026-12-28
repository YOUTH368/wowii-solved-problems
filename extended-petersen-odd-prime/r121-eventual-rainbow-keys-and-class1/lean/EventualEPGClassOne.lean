/- SPDX-License-Identifier: MIT -/
import EventualRainbowKey
import UniversalKeyModuli

namespace EventualEPGClassOne
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open EventualRainbowKey UniversalKeyModuli
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- The four explicit previously proved Hamilton-layer transfer domains.
This is not a claim that every composite modulus meets the condition. -/
def AdmissibleModulus (k:ℕ) (R:Finset (V k)) : Prop :=
    (4*k+1).Prime ∨
      ((4*k+1).primeFactors.card≤4 ∧ ∀ p∈(4*k+1).primeFactors,5≤p) ∨
      ((4*k+1).primeFactors.card≤3 ∧ LayerCap3 k R) ∨
      (∃ q:ℕ,q.Prime ∧ 7≤q ∧ 4*k+1=3*q)

/-- End-to-end graph theorem. The supplied-set condition is exactly
one half of the reduced cyclic directions, with no additional key
hypothesis. The threshold is independent of the literal layer set. -/
theorem eventual_class1 :
    ∃ N:ℕ,∀ k:ℕ,N≤4*k+1→∀ R:Finset (V k),
      R⊆positiveLengths (4*k+1)→R.card=k→AdmissibleModulus k R→
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_literal_keys
  refine ⟨max N 5,?_⟩
  intro k hk R hR hc hm
  have hk0 : 0<k := by have :=(le_max_right N 5).trans hk;omega
  obtain ⟨K⟩:=hN k ((le_max_left _ _).trans hk) R hR hc
  exact key_class1_of_modulus k hk0 K hm

/-- Every sufficiently large prime modulus of the form 4k+1, with
every literal balanced reduced-direction set. -/
theorem eventual_prime_class1 :
    ∃ N:ℕ,∀ k:ℕ,N≤4*k+1→(4*k+1).Prime→∀ R:Finset (V k),
      R⊆positiveLengths (4*k+1)→R.card=k→
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_class1
  exact ⟨N,fun k hk hp R hR hc=>hN k hk R hR hc (Or.inl hp)⟩

/-- Every sufficiently large modulus with at most four distinct
prime divisors, all at least five. No key or layer-cap assumption. -/
theorem eventual_four_prime_class1 :
    ∃ N:ℕ,∀ k:ℕ,N≤4*k+1→(4*k+1).primeFactors.card≤4→
      (∀ p∈(4*k+1).primeFactors,5≤p)→∀ R:Finset (V k),
      R⊆positiveLengths (4*k+1)→R.card=k→
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_class1
  exact ⟨N,fun k hk hp h5 R hR hc=>hN k hk R hR hc (Or.inr (Or.inl ⟨hp,h5⟩))⟩

/-- The three-prime domain retains its proved population cap on
both complementary direction layers. -/
theorem eventual_three_prime_cap_class1 :
    ∃ N:ℕ,∀ k:ℕ,N≤4*k+1→(4*k+1).primeFactors.card≤3→∀ R:Finset (V k),
      R⊆positiveLengths (4*k+1)→R.card=k→LayerCap3 k R→
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_class1
  exact ⟨N,fun k hk hp R hR hc hcap=>hN k hk R hR hc (Or.inr (Or.inr (Or.inl ⟨hp,hcap⟩)))⟩

/-- The full 3q semiprime domain with prime q≥7, without the cap
that appears in the more general three-prime result. -/
theorem eventual_semiprime_class1 :
    ∃ N:ℕ,∀ k q:ℕ,N≤4*k+1→q.Prime→7≤q→4*k+1=3*q→∀ R:Finset (V k),
      R⊆positiveLengths (4*k+1)→R.card=k→
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_class1
  exact ⟨N,fun k q hk hq h7 hn R hR hc=>hN k hk R hR hc (Or.inr (Or.inr (Or.inr ⟨q,hq,h7,hn⟩)))⟩

#print axioms eventual_class1
#print axioms eventual_prime_class1
#print axioms eventual_four_prime_class1
#print axioms eventual_three_prime_cap_class1
#print axioms eventual_semiprime_class1
end EventualEPGClassOne
