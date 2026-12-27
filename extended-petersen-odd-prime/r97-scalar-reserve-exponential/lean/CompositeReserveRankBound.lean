/- SPDX-License-Identifier: MIT -/
import CompositePrimeSupportBound
import Mathlib.Data.Nat.ModEq

namespace CompositeReserveRankBound
open Finset CompositePrimeSupportBound

/-- The high rank interval has exactly floor(k/8) consecutive ranks. -/
def bandRank (k j : ℕ) : ℕ := k-k/8+1+j

def bandLength (b : Bool) (k j : ℕ) : ℕ :=
  if b then 2*bandRank k j else 2*bandRank k j-1

def badOffsets (k p : ℕ) (b : Bool) : Finset ℕ :=
  (range (k/8)).filter (fun j => p∣bandLength b k j)

def safeOffsets (k : ℕ) : Finset ℕ :=
  (range (k/8)).filter (fun j =>
    (4*k+1).Coprime (bandLength false k j)  ∧  (4*k+1).Coprime (bandLength true k j))

def safeRanks (k : ℕ) : Finset ℕ := (safeOffsets k).image (bandRank k)

theorem bandRank_injective (k : ℕ) : Function.Injective (bandRank k) := by
  intro i j h
  unfold bandRank at h
  omega

theorem bandRank_bounds (k j : ℕ) (hj : j < k/8) :
    1 ≤ bandRank k j  ∧  bandRank k j ≤ k  ∧  7*k < 8*bandRank k j := by
  unfold bandRank
  omega

theorem bandLength_modEq (k p j : ℕ) (b : Bool)
    (h : p∣bandLength b k j) :
    2*bandRank k j ≡ (if b then 0 else 1) [MOD p] := by
  cases b
  · have hh : (2*bandRank k j-1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h
    have he := hh.add_right 1
    have hn : 2*bandRank k j-1+1=2*bandRank k j := by unfold bandRank; omega
    rw [hn,zero_add] at he
    exact he
  · exact Nat.modEq_zero_iff_dvd.mpr h

/-- Within a consecutive band, the offsets divisible in one chosen
odd/even adjacent length lie in a single residue class modulo p. -/
theorem badOffsets_card (k p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (b : Bool) :
    (badOffsets k p b).card ≤ (k/8)/p+1 := by
  classical
  have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun hd=>not_le_of_gt hp2 (Nat.le_of_dvd (by decide) hd))
  have hc : (badOffsets k p b).card ≤ (range ((k/8)/p+1)).card := by
    apply card_le_card_of_injOn (fun j=>j/p)
    · intro j hj
      have hj' := mem_range.mp (mem_filter.mp hj).1
      apply mem_range.mpr
      change j/p < (k/8)/p+1
      have hle := Nat.div_le_div_right (c:=p) (by omega : j ≤ k/8)
      omega
    · intro i hi j hj he
      change i/p=j/p at he
      have h1 := bandLength_modEq k p i b (mem_filter.mp hi).2
      have h2 := bandLength_modEq k p j b (mem_filter.mp hj).2
      have hEq : bandRank k i ≡ bandRank k j [MOD p] :=
        Nat.ModEq.cancel_left_of_coprime hcop (h1.trans h2.symm)
      have hmod : i≡j [MOD p] := Nat.ModEq.add_left_cancel' (k-k/8+1) hEq
      change i%p=j%p at hmod
      have hi' := Nat.mod_add_div i p
      have hj' := Nat.mod_add_div j p
      rw [hmod,he,hj'] at hi'
      exact hi'.symm
  simpa only [card_range] using hc

/-- The union bound on bad adjacent pairs is valid on any factorization
of n; prime powers require no separate treatment. -/
theorem safeRanks_card_lower (k : ℕ) :
    (k/8) ≤ (safeRanks k).card+2*(∑ p∈(4*k+1).primeFactors,((k/8)/p+1)) := by
  classical
  let S := range (k/8)
  let P := (4*k+1).primeFactors
  let B := P.biUnion (fun p=>badOffsets k p false ∪ badOffsets k p true)
  let U := safeOffsets k
  have hsub : (S.filter (fun j=>¬((4*k+1).Coprime (bandLength false k j)  ∧ 
      (4*k+1).Coprime (bandLength true k j))))⊆B := by
    intro j hj
    obtain ⟨hj,hnu⟩ := mem_filter.mp hj
    have hh : ¬(4*k+1).Coprime (bandLength false k j)  ∨  ¬(4*k+1).Coprime (bandLength true k j) := by
      tauto
    rcases hh with hn|hn
    · obtain ⟨p,hp,hd⟩ := nonunit_prime_factor (4*k+1) _ (by omega) hn
      exact mem_biUnion.mpr ⟨p,hp,mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj,hd⟩))⟩
    · obtain ⟨p,hp,hd⟩ := nonunit_prime_factor (4*k+1) _ (by omega) hn
      exact mem_biUnion.mpr ⟨p,hp,mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,hd⟩))⟩
  have hB : B.card ≤ 2*(∑ p∈P,((k/8)/p+1)) := by
    calc
      _ ≤ ∑ p∈P,(badOffsets k p false ∪ badOffsets k p true).card := card_biUnion_le
      _ ≤ ∑ p∈P, 2*((k/8)/p+1) := by
        apply sum_le_sum
        intro p hp
        have hp' := (Nat.mem_primeFactors.mp hp).1
        have hp2 : 2 < p := by
          have hodd := (odd_modulus_prime_factor k p hp).2
          have h := hp'.two_le
          omega
        have hcard0 := badOffsets_card k p hp' hp2 false
        have hcard1 := badOffsets_card k p hp' hp2 true
        have hu := card_union_le (badOffsets k p false) (badOffsets k p true)
        omega
      _=_ := by rw [Finset.mul_sum]
  have hsplit := card_filter_add_card_filter_not (s:=S)
    (p:=fun j=> (4*k+1).Coprime (bandLength false k j)  ∧  (4*k+1).Coprime (bandLength true k j))
  have hbad := card_le_card hsub
  have hu : (safeRanks k).card=U.card := card_image_of_injective _ (bandRank_injective k)
  change U.card+(S.filter (fun j=>¬((4*k+1).Coprime (bandLength false k j) ∧ (4*k+1).Coprime (bandLength true k j)))).card=S.card at hsplit
  have hs : S.card=k/8 := card_range _
  change B.card ≤ 2*(∑ p∈(4*k+1).primeFactors,((k/8)/p+1)) at hB
  omega

theorem safeRanks_upper (k : ℕ) : (safeRanks k).card ≤ k/8 := by
  unfold safeRanks
  rw [card_image_of_injective _ (bandRank_injective k)]
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem safeRanks_sound (k i : ℕ) (hi : i∈safeRanks k) :
    1 ≤ i  ∧  i ≤ k  ∧  7*k < 8*i  ∧  (4*k+1).Coprime (2*i-1)  ∧  (4*k+1).Coprime (2*i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hjr,hc⟩ := mem_filter.mp hj
  obtain ⟨ha,hb,hc'⟩ := bandRank_bounds k j (mem_range.mp hjr)
  exact ⟨ha,hb,hc',hc⟩

/-- A clean support-only numerical bound on the sum. -/
theorem support_sum_at_least_four (x s : ℕ) (P : Finset ℕ)
    (hs : P.card ≤ s) (hp : ∀ p∈P,4*s+1 ≤ p) :
    4*(∑ p∈P,(x/p+1)) ≤ x+4*s := by
  let D := 4*s+1
  let q := x/D
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDq : D*q ≤ x := by simpa [q,mul_comm] using Nat.div_mul_le_self x D
  have hsum : (∑ p∈P,(x/p+1)) ≤ P.card*(q+1) := by
    calc
      _ ≤ ∑ _p∈P,(q+1) := by
        apply sum_le_sum
        intro p hp'
        have hDp : D ≤ p := hp p hp'
        have hle : x/p ≤ q := Nat.div_le_div_left hDp hDpos
        exact Nat.add_le_add_right hle 1
      _=_ := by simp
  have hmul : P.card*(q+1) ≤ s*(q+1) := Nat.mul_le_mul_right _ hs
  have h4 : 4*(s*(q+1)) ≤ D*q+4*s := by
    dsimp [D]
    calc
      _=4*s*q+4*s := by ring
      _ ≤ (4*s*q+q)+4*s := Nat.add_le_add_right (Nat.le_add_right _ _) _
      _=(4*s+1)*q+4*s := by ring
  exact (Nat.mul_le_mul_left 4 (hsum.trans hmul)).trans (h4.trans (Nat.add_le_add_right hDq _))

/-- A linear lower bound on the number of unprotected eligible ranks
for arbitrary prime support with primes at least 4s+1. -/
theorem safeRanks_sparse_linear (k s : ℕ)
    (hs : (4*k+1).primeFactors.card ≤ s)
    (hp : ∀ p∈(4*k+1).primeFactors,4*s+1 ≤ p)
    (hk : 128*(s+1) ≤ k) :
    k/32 ≤ (safeRanks k).card := by
  have hcard := safeRanks_card_lower k
  have hsum := support_sum_at_least_four (k/8) s _ hs hp
  omega

theorem safeRanks_sparse_supply (k s b : ℕ)
    (hs : (4*k+1).primeFactors.card ≤ s)
    (hp : ∀ p∈(4*k+1).primeFactors,4*s+1 ≤ p)
    (hk : 128*(s+1) ≤ k) :
    2*(parityBad k b).card+(safeRanks k).card ≤ k := by
  have hbad := parity_bad_support_bound k b
  have hsum := support_sum_at_least_four k s _ hs hp
  have hU := safeRanks_upper k
  omega

#print axioms bandRank_injective
#print axioms bandRank_bounds
#print axioms bandLength_modEq
#print axioms badOffsets_card
#print axioms safeRanks_card_lower
#print axioms safeRanks_upper
#print axioms safeRanks_sound
#print axioms support_sum_at_least_four
#print axioms safeRanks_sparse_linear
#print axioms safeRanks_sparse_supply
end CompositeReserveRankBound
