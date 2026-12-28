/- SPDX-License-Identifier: MIT -/
import ActualMatchingKey
import ThreePrimeCapOnly
import CompositeOddBFMActual

namespace UniversalKeyModuli
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open CompositeKeyedLayer CompositeVariablePairGraph AllKeyedLayerTransfer ActualMatchingKey
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- At prime order each nonzero reduced direction itself gives a
Hamilton cycle containing every edge of its own orbit. -/
theorem prime_all_keyed (k : ℕ) (hp : (4*k+1).Prime) : AllKeyed k := by
  intro X hX _ key
  have he : X.biUnion (fun a=>({a}:Finset ℕ))=X := by
    ext a
    simp
  have hpart := keyed_biUnion X (fun a=>({a}:Finset ℕ)) key
    (fun a ha=>singleton_subset_iff.mpr (hX ha))
    (fun a _ b _ hne=>by simp [hne])
    (fun a ha=>keyed_singleton key (hX ha) (hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have ha' := mem_Icc.mp (hX ha)
      have := Nat.le_of_dvd (by omega : 0<a) hd
      omega)))
  rwa [he] at hpart

/-- The four-prime local result is unconditional because the BFM
Hamilton-pair theorem was already actually constructed at every odd order. -/
theorem four_prime_all_keyed (k : ℕ) (hk : 0<k) (hp : (4*k+1).primeFactors.card≤4)
    (h5 : ∀ p∈(4*k+1).primeFactors,5≤p) : AllKeyed k := by
  intro X hX hcard key
  exact keyed_layer_four_prime k hk X hX hcard hp h5 (CompositeOddBFMActual.bfm_actual k hk) key

/-- The population cap is an intrinsic condition on both reduced
direction layers of the graph. If 3 does not divide the modulus
it is vacuous. -/
def LayerCap3 (k : ℕ) (R : Finset (V k)) : Prop :=
  ∀ b,3∣4*k+1 → ((sideLengths R b).filter (fun a=>3∣a.val)).card≤k/2

theorem three_prime_cap_local (k : ℕ) (hk : 0<k) {R : Finset (V k)}
    (K : Key k R) (hp : (4*k+1).primeFactors.card≤3) (hc : LayerCap3 k R) :
    ∀ b key,KeyedLayer k (layerNat K b) key := by
  intro b key
  have hG := (ThreePrimeCapOnly.cap_only_three_primes k (layerNat K b)
    (layerNat_card K b) (layerNat_subset K b) hp).mpr (by
      intro h3
      rw [layerNat_threes K b]
      exact hc b h3)
  exact keyed_layer_of_grouping k hk (layerNat K b) (layerNat_subset K b) hG key

/-- All conclusions below remain explicitly conditional on a supplied
actual equal-support rainbow key for the specified literal graph. -/
theorem prime_key_class1 (k : ℕ) {R : Finset (V k)} (hp : (4*k+1).Prime)
    (K : Key k R) : HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  have hn := hp.two_le
  exact class1_of_allKeyed (by omega) K (prime_all_keyed k hp)

theorem four_prime_key_class1 (k : ℕ) (hk : 0<k) {R : Finset (V k)}
    (hp : (4*k+1).primeFactors.card≤4)
    (h5 : ∀ p∈(4*k+1).primeFactors,5≤p) (K : Key k R) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) :=
  class1_of_allKeyed hk K (four_prime_all_keyed k hk hp h5)

theorem three_prime_cap_key_class1 (k : ℕ) (hk : 0<k) {R : Finset (V k)}
    (hp : (4*k+1).primeFactors.card≤3) (hc : LayerCap3 k R) (K : Key k R) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) :=
  class1_of_local hk K (three_prime_cap_local k hk K hp hc)

theorem semiprime_key_class1 (k q : ℕ) {R : Finset (V k)} (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (K : Key k R) : HasChromaticIndex (extendedPetersen R) (2*k+1) :=
  class1_of_allKeyed (by omega) K (SemiprimeKeyedGraph.semiprime_all_keyed k q hq hq7 hn)

/-- Unified admissible-modulus criterion. This theorem is a graph
transfer and does not assert that an actual key exists for every R. -/
theorem key_class1_of_modulus (k : ℕ) (hk : 0<k) {R : Finset (V k)} (K : Key k R)
    (hmod : (4*k+1).Prime ∨
      ((4*k+1).primeFactors.card≤4 ∧ ∀ p∈(4*k+1).primeFactors,5≤p) ∨
      ((4*k+1).primeFactors.card≤3 ∧ LayerCap3 k R) ∨
      (∃ q : ℕ,q.Prime ∧ 7≤q ∧ 4*k+1=3*q)) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  rcases hmod with hp|⟨hp,h5⟩|⟨hp,hc⟩|⟨q,hq,hq7,hn⟩
  · exact prime_key_class1 k hp K
  · exact four_prime_key_class1 k hk hp h5 K
  · exact three_prime_cap_key_class1 k hk hp hc K
  · exact semiprime_key_class1 k q hq hq7 hn K

#print axioms prime_all_keyed
#print axioms four_prime_all_keyed
#print axioms three_prime_cap_local
#print axioms prime_key_class1
#print axioms four_prime_key_class1
#print axioms three_prime_cap_key_class1
#print axioms semiprime_key_class1
#print axioms key_class1_of_modulus
end UniversalKeyModuli
