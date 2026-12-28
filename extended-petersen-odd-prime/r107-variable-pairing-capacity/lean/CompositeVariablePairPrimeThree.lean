/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairGraph
import CompositePrimeSupportBound

namespace CompositeVariablePairPrimeThree
open Finset CompositeVariablePairCapacity CompositeVariablePairGraph
open CompositeBroadSignedFamily CompositeSignedEvenKey CompositeSafeSwapCount
open CompositeIsolatedRankLayers CompositeOddPowerSwapCount EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG

/-- In the admissible positive range, all primes other than 3 meet the pairing cap automatically. -/
theorem nonthree_prime_capacity (k : ℕ) (X : Finset ℕ) (hX : X ⊆ Icc 1 (2*k))
    (hcard : X.card=k) (p : ℕ) (hp : p∈(4*k+1).primeFactors) (hne : p≠3) :
    (X.filter (fun a=>p∣a)).card≤X.card/2 := by
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hodd := (CompositePrimeSupportBound.odd_modulus_prime_factor k p hp).2
  have h2 := hprime.two_le
  have hp5 : 5≤p := by omega
  have hb := CompositeOrdinaryCriterion.divisor_card_bound hX p
  have hd : (2*k)/p ≤ (2*k)/4 := Nat.div_le_div_left (by omega) (by decide)
  rw [hcard]
  omega

theorem prime_capacity_iff_three (k : ℕ) (X : Finset ℕ) (hX : X ⊆ Icc 1 (2*k))
    (hcard : X.card=k) :
    PrimeCapacity (4*k+1) X ↔ (3∣4*k+1 → (X.filter (fun a=>3∣a)).card≤k/2) := by
  constructor
  · intro h hd
    have hp : 3∈(4*k+1).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hd,by omega⟩
    simpa only [hcard] using h 3 hp
  · intro h p hp
    by_cases he : p=3
    · subst p
      exact h ((Nat.mem_primeFactors.mp hp).2.1) |>.trans (by rw [hcard])
    · exact nonthree_prime_capacity k X hX hcard p hp he

theorem grouping_of_three_cap (k : ℕ) (X : Finset ℕ) (hX : X ⊆ Icc 1 (2*k))
    (hcard : X.card=k) (hp : (4*k+1).primeFactors.card≤2)
    (hc : 3∣4*k+1 → (X.filter (fun a=>3∣a)).card≤k/2) :
    CoprimeGrouping (4*k+1) X :=
  two_prime_capacity_sufficient _ (by omega) _ hp ((prime_capacity_iff_three k X hX hcard).mpr hc)

theorem even_actual_of_three_cap (h : ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (ha : admissibleDependent h sw) (hp : (4*(2*h)+1).primeFactors.card≤2)
    (hc : ∀ b,3∣4*(2*h)+1 → ((evenLayerSet h sw b).filter (fun a=>3∣a)).card≤h) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  apply capacity_even_actual h sw hh ha hp
  intro b
  have hX := layerLengths_subset (2*h) _ (signedEvenDiff_positive h sw hh) b
  have hcard := layerLengths_card (2*h) _ (signedEvenDiff_injective h sw hh) b
  apply (prime_capacity_iff_three (2*h) _ hX hcard).mpr
  intro hd
  have he := hc b hd
  change ((evenLayerSet h sw b).filter (fun a=>3∣a)).card ≤ (2*h)/2
  omega

theorem odd_actual_of_three_cap (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (h0 : 0∉T) (hS : ∀ i∈T,oddAllowed k (i:ℤ))
    (hp : (4*k+1).primeFactors.card≤2)
    (hc : ∀ b,3∣4*k+1 → ((oddLayerSet k T b).filter (fun a=>3∣a)).card≤k/2) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) := by
  apply capacity_odd_actual k hk hodd T h0 hS hp
  intro b
  have hX : oddLayerSet k T b ⊆ Icc 1 (2*k) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact switched_mem k T b i hi
  have hcard : (oddLayerSet k T b).card=k := by
    unfold oddLayerSet
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj he
      have hi1 : i ∈ Set.Ici 1 := (mem_Icc.mp hi).1
      have hj1 : j ∈ Set.Ici 1 := (mem_Icc.mp hj).1
      exact switched_inj T b hi1 hj1 he
  exact (prime_capacity_iff_three k _ hX hcard).mpr (hc b)

theorem even_actual_no_three (h : ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (ha : admissibleDependent h sw) (hp : (4*(2*h)+1).primeFactors.card≤2)
    (hn3 : ¬3∣4*(2*h)+1) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) :=
  even_actual_of_three_cap h sw hh ha hp (fun _ hd=>False.elim (hn3 hd))

theorem odd_actual_no_three (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (h0 : 0∉T) (hS : ∀ i∈T,oddAllowed k (i:ℤ))
    (hp : (4*k+1).primeFactors.card≤2) (hn3 : ¬3∣4*k+1) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) :=
  odd_actual_of_three_cap k hk hodd T h0 hS hp (fun _ hd=>False.elim (hn3 hd))

#print axioms nonthree_prime_capacity
#print axioms prime_capacity_iff_three
#print axioms grouping_of_three_cap
#print axioms even_actual_of_three_cap
#print axioms odd_actual_of_three_cap
#print axioms even_actual_no_three
#print axioms odd_actual_no_three
end CompositeVariablePairPrimeThree
