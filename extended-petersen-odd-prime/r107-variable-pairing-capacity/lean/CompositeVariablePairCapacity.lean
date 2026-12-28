/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairDefinitions
import CompositeOrdinaryCriterion

namespace CompositeVariablePairCapacity
open Finset CompositeSupportBridge CompositeReserveCompletion
open scoped BigOperators

theorem support_incidence_eq (P X : Finset ℕ) :
    (∑ a∈X,(support P a).card)=∑ p∈P,(X.filter (fun a=>p∣a)).card := by
  calc
    ∑ a∈X,(support P a).card =
        ∑ a∈X,∑ p∈P,if p∣a then 1 else 0 := by
      apply sum_congr rfl
      intro a _
      simp only [support,card_eq_sum_ones,sum_filter]
    _ = ∑ p∈P,∑ a∈X,if p∣a then 1 else 0 := sum_comm
    _ = ∑ p∈P,(X.filter (fun a=>p∣a)).card := by
      apply sum_congr rfl
      intro p _
      simp only [card_eq_sum_ones,sum_filter]

theorem multi_full_support (P : Finset ℕ) (hp : P.card≤2) (a : ℕ)
    (ha : 2≤(support P a).card) : support P a=P := by
  exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)

/-- The two-prime capacity bound yields sufficient unit reserve to pair
every multiply supported direction with a unit. -/
theorem two_support_unit_surplus (P X : Finset ℕ) (hp : P.card≤2)
    (hc : ∀ p∈P,(X.filter (fun a=>p∣a)).card≤X.card/2) :
    (multis (support P) X).card+X.card%2≤(units (support P) X).card := by
  let U := units (support P) X
  let M := multis (support P) X
  have hu : U=X.filter (fun a=>¬0<(support P a).card) := by
    ext a
    simp [U,units]
  have hcard : (X.filter (fun a=>0<(support P a).card)).card+U.card=X.card := by
    rw [hu]
    exact card_filter_add_card_filter_not (s:=X) _
  have hl : (X.filter (fun a=>0<(support P a).card)).card+M.card≤∑ a∈X,(support P a).card := by
    calc
      _ = ∑ a∈X,((if 0<(support P a).card then 1 else 0)+(if 2≤(support P a).card then 1 else 0)) := by
        simp only [M,multis,card_eq_sum_ones,sum_filter,sum_add_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        split <;> split <;> omega
  have hinc : (∑ a∈X,(support P a).card)≤2*(X.card/2) := by
    rw [support_incidence_eq]
    calc
      _ ≤ ∑ _p∈P,X.card/2 := sum_le_sum hc
      _ = P.card*(X.card/2) := by simp
      _ ≤ 2*(X.card/2) := Nat.mul_le_mul_right _ hp
  change M.card+X.card%2≤U.card
  omega

theorem two_support_class_cap (P X : Finset ℕ) (hp : P.card≤2)
    (hc : ∀ p∈P,(X.filter (fun a=>p∣a)).card≤X.card/2) :
    ∀ p : ℕ,2*((X.filter (fun a=>support P a={p})).card+(multis (support P) X).card)≤X.card-X.card%2 := by
  let M := multis (support P) X
  have hM (p : ℕ) (hpP : p∈P) : M⊆X.filter (fun a=>p∣a) := by
    intro a ha
    obtain ⟨haX,haM⟩ := mem_filter.mp ha
    have hsup := multi_full_support P hp a haM
    have hpS : p∈support P a := by rw [hsup]; exact hpP
    exact mem_filter.mpr ⟨haX,(mem_filter.mp hpS).2⟩
  have hMhalf : M.card≤X.card/2 := by
    by_cases hne : M.Nonempty
    · obtain ⟨a,ha⟩ := hne
      have hsup := multi_full_support P hp a (mem_filter.mp ha).2
      have hcP := (mem_filter.mp ha).2
      rw [hsup] at hcP
      obtain ⟨p,hpP⟩ := card_pos.mp (show 0<P.card by omega)
      exact (card_le_card (hM p hpP)).trans (hc p hpP)
    · have he : M=∅ := not_nonempty_iff_eq_empty.mp hne
      simp [he]
  intro p
  let L := X.filter (fun a=>support P a={p})
  have hd : Disjoint L M := by
    apply disjoint_left.mpr
    intro a ha hb
    have hl := (mem_filter.mp ha).2
    have hm := (mem_filter.mp hb).2
    rw [hl,card_singleton] at hm
    omega
  by_cases hpP : p∈P
  · have hL : L⊆X.filter (fun a=>p∣a) := by
      intro a ha
      obtain ⟨haX,he⟩ := mem_filter.mp ha
      have hpS : p∈support P a := by rw [he]; simp
      exact mem_filter.mpr ⟨haX,(mem_filter.mp hpS).2⟩
    have hs := card_le_card (union_subset hL (hM p hpP))
    rw [card_union_of_disjoint hd] at hs
    have hcap := hc p hpP
    change 2*(L.card+M.card)≤X.card-X.card%2
    omega
  · have hL : L=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have he := (mem_filter.mp ha).2
      have hpS : p∈support P a := by rw [he];simp
      exact hpP (mem_filter.mp hpS).1
    change 2*(L.card+M.card)≤X.card-X.card%2
    rw [hL,card_empty,zero_add]
    omega

theorem two_support_grouping (P X : Finset ℕ) (hp : P.card≤2)
    (hc : ∀ p∈P,(X.filter (fun a=>p∣a)).card≤X.card/2) :
    Grouping (support P) X (X.card%2) := by
  have hu := two_support_unit_surplus P X hp hc
  have hcap := two_support_class_cap P X hp hc
  have hreserve : X.card%2≤(units (support P) X).card := by omega
  have hr : (multis (support P) X).card-2*0≤(units (support P) X).card-X.card%2 := by omega
  have ht : ∃ t : ℕ,X.card=2*t+X.card%2 := ⟨X.card/2,by omega⟩
  exact complete_from_repair (support P) X ∅ ∅ (X.card%2) 0
    (empty_subset _) (empty_subset _) (by simp) (by simp) (by simp)
    (Equiv.refl (↑(∅:Finset ℕ))) (by intro a; exact (notMem_empty _ a.property).elim)
    hreserve hr ht hcap

/-- Exact capacity sufficiency for an arbitrary finite direction set
when the modulus has at most two distinct prime divisors. -/
theorem two_prime_capacity_sufficient (n : ℕ) (hn : n≠0) (X : Finset ℕ)
    (hp : n.primeFactors.card≤2) (hc : PrimeCapacity n X) :
    CoprimeGrouping n X := by
  obtain ⟨R,hRX,hRc,hUnit,A,B,hAB,hdis,e,he⟩ :=
    two_support_grouping n.primeFactors X hp hc
  have hP : ∀p,p∈n.primeFactors↔p.Prime∧p∣n := fun _=>Nat.mem_primeFactors_of_ne_zero hn
  exact ⟨R,A,B,hRX,hRc,fun a ha=>(coprime_iff_empty _ hP).mpr (hUnit a ha),
    hAB,hdis,e,fun a=>(gcd_eq_one_iff_disjoint _ hP).mpr (he a)⟩

#print axioms support_incidence_eq
#print axioms multi_full_support
#print axioms two_support_unit_surplus
#print axioms two_support_class_cap
#print axioms two_support_grouping
#print axioms two_prime_capacity_sufficient
end CompositeVariablePairCapacity
