/- SPDX-License-Identifier: MIT -/
import SemiprimeTripleDirections
import CompositeVariablePairCapacity

namespace SemiprimeTripleInventory
open Finset SemiprimeTripleBuckets SemiprimeTripleDirections CompositeVariablePairCapacity

theorem prime_support (k q : ℕ) (hq : q.Prime) (hn : 4*k+1=3*q) :
    (4*k+1).primeFactors⊆({3,q}:Finset ℕ) := by
  intro p hp
  have hpr := Nat.mem_primeFactors.mp hp
  have hd : p∣3*q := hn ▸ hpr.2.1
  rcases hpr.1.dvd_mul.mp hd with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 (by decide : Nat.Prime 3)).mp h
    simp [he]
  · have he := (Nat.prime_dvd_prime_iff_eq hpr.1 hq).mp h
    simp [he]

theorem no_overload_capacity (k q : ℕ) (X : Finset ℕ) (hq : q.Prime)
    (hq7 : 7≤q) (hn : 4*k+1=3*q) (hX : X⊆Icc 1 (2*k))
    (hcard : X.card=k) (hcap : (threes X).card≤(others X).card) :
    PrimeCapacity (4*k+1) X := by
  have hsum := card_filter_add_card_filter_not (s:=X) (fun a=>3∣a)
  rw [hcard] at hsum
  change (threes X).card+(others X).card=k at hsum
  intro p hp
  have hp' := prime_support k q hq hn hp
  simp only [mem_insert,mem_singleton] at hp'
  rcases hp' with h|h
  · subst p
    change (threes X).card≤X.card/2
    omega
  · subst p
    have hbound := divisor_count k q X hX
    have hqle : 2*k/q<2 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by omega)
    omega

/-- In the non-overload regime the established pair/singleton method
covers all folded directions, without a condition on the individual key edges. -/
theorem no_overload_grouping (k q : ℕ) (X : Finset ℕ) (hq : q.Prime)
    (hq7 : 7≤q) (hn : 4*k+1=3*q) (hX : X⊆Icc 1 (2*k))
    (hcard : X.card=k) (hcap : (threes X).card≤(others X).card) :
    CoprimeGrouping (4*k+1) X := by
  apply two_prime_capacity_sufficient _ (by omega) _
  · calc
      _ ≤ ({3,q}:Finset ℕ).card := card_le_card (prime_support k q hq hn)
      _ ≤ ({q}:Finset ℕ).card+1 := card_insert_le _ _
      _ = 2 := by simp
  · exact no_overload_capacity k q X hq hq7 hn hX hcard hcap

theorem threes_others_disjoint (X : Finset ℕ) : Disjoint (threes X) (others X) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact (mem_filter.mp hb).2 (mem_filter.mp ha).2

theorem threes_others_union (X : Finset ℕ) : threes X∪others X=X := by
  ext a
  simp only [threes,others,mem_union,mem_filter]
  tauto

/-- Any equally sized subbuckets on opposite sides of the 3-divisibility
split admit a coprime bijection. The reserve is empty. -/
theorem balanced_residual (k q : ℕ) (X L R : Finset ℕ) (hq : q.Prime)
    (hn : 4*k+1=3*q) (hX : X⊆Icc 1 (2*k))
    (hL : L⊆threes X) (hR : R⊆others X) (hc : L.card=R.card) :
    CoprimeGrouping (4*k+1) (L∪R) := by
  classical
  have hd : Disjoint L R := (threes_others_disjoint X).mono hL hR
  let e : L≃R := Finset.equivOfCardEq hc
  refine ⟨∅,L,R,empty_subset _,?_,by simp,by simp,hd,e,?_⟩
  · rw [card_empty,card_union_of_disjoint hd,hc]
    omega
  · intro a
    have ha := mem_filter.mp (hL a.property)
    have hb := mem_filter.mp (hR (e a).property)
    exact (threes_others_coprime k q a.val (e a).val hq hn (hX ha.1) ha.2 hb.2).gcd_eq_one

#print axioms prime_support
#print axioms no_overload_capacity
#print axioms no_overload_grouping
#print axioms threes_others_disjoint
#print axioms threes_others_union
#print axioms balanced_residual
end SemiprimeTripleInventory
