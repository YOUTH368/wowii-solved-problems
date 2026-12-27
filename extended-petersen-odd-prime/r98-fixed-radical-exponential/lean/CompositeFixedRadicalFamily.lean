/- SPDX-License-Identifier: MIT -/
import CompositeFixedRadicalCapacity
import CompositeRadicalRanks

namespace CompositeFixedRadicalFamily
open Finset EPGGraph EPGGeneral EPGHole CompositeScalarReserveFamily
open CompositeFixedRadicalCapacity CompositeRadicalRanks

/-- The half-density condition depends only on prime support, not the
positive exponents of the prime factors. -/
theorem radical_density_iff (n : ℕ) (hn : 0<n) :
    n < 2*n.totient ↔ radical n < 2*totientRadical n := by
  have he := radical_totient n
  have hp := radical_pos n
  constructor
  · intro h
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    have h1 := Nat.mul_lt_mul_of_pos_right h hp
    nlinarith
  · intro h
    apply Nat.lt_of_mul_lt_mul_right (a:=radical n)
    have h1 := Nat.mul_lt_mul_of_pos_left h hn
    nlinarith

/-- Any fixed odd prime support with totient density greater than one
half has an explicit exponential family. The threshold allows arbitrary
prime exponents, and the exponent depends only on the radical. -/
theorem fixed_radical_exponential (k D : ℕ) (hD : D=radical (4*k+1))
    (hk : 32≤k) (hk1 : 16*D≤k) (hk2 : D*D≤k)
    (hdensity : D<2*totientRadical (4*k+1)) :
    ∃ F : Finset (Finset (ZMod (4*k+1))), F.card=2^((4*k+1)/(64*D)) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  have hpos : 0<D := hD ▸ radical_pos _
  have hs : ∀ p∈(4*k+1).primeFactors,p∣D := by
    intro p hp
    rw [hD,radical]
    exact dvd_prod_of_mem _ hp
  have hcap := radical_capacity k D hD hk2 hdensity
  have hc : (radicalRanks D k).card=k/(16*D) := radicalRanks_card D k hpos
  obtain ⟨F,hF,hG⟩ := scalar_reserve_from_set k hk (radicalRanks D k)
      (fun i hi=>radicalRanks_sound k D i hpos hk1 hs hi) (by rwa [hc])
  exact ⟨F,by rw [radical_exponent_eq, ←hc]; exact hF,hG⟩

theorem fixed_prime_support_exponential (S : Finset ℕ) (k : ℕ)
    (hS : (4*k+1).primeFactors=S)
    (hk : 32≤k) (hk1 : 16*(∏p∈S,p)≤k) (hk2 : (∏p∈S,p)^2≤k)
    (hdensity : (∏p∈S,p)<2*(∏p∈S,(p-1))) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^((4*k+1)/(64*(∏p∈S,p))) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  apply fixed_radical_exponential k (∏p∈S,p) (by simp [radical,hS]) hk hk1
  · simpa [pow_two] using hk2
  · simpa [totientRadical,hS] using hdensity

#print axioms radical_density_iff
#print axioms fixed_radical_exponential
#print axioms fixed_prime_support_exponential
end CompositeFixedRadicalFamily
