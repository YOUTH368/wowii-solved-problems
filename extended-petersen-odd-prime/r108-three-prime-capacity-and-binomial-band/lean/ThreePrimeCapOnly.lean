/- SPDX-License-Identifier: MIT -/
import ThreePrimeReserveArithmetic
import CompositeVariablePairNecessity
import CompositeVariablePairPrimeThree

namespace ThreePrimeCapOnly
open Finset CompositeVariablePairCapacity CompositeSupportBridge
  ThreeSupportPeel CompositeReserveCompletion ThreePrimeReserveArithmetic
  CompositePrimeSupportBound CompositeFourPrimeDischarge

/-- Under the single mod-three population cap, the unit reservation bound
is automatic on the reduced half-range for exactly three distinct primes. -/
theorem unit_reserve_of_three_cap (k p q : ℕ) (X : Finset ℕ)
    (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hp5 : 5≤p) (hq7 : 7≤q) (hpq : p≠q)
    (hP : (4*k+1).primeFactors=({3,p,q}:Finset ℕ))
    (hcap : (X.filter (fun a=>3∣a)).card≤k/2) :
    (cls (support (4*k+1).primeFactors) X (4*k+1).primeFactors).card + X.card%2
      ≤(units (support (4*k+1).primeFactors) X).card := by
  let n := 4*k+1
  let P := n.primeFactors
  let U := units (support P) X
  let G := cls (support P) X P
  let N := X.filter (fun a=>¬3∣a)
  let Fp := X.filter (fun a=>p∣a ∧ ¬3∣a)
  let Fq := X.filter (fun a=>q∣a ∧ ¬3∣a)
  have h3P : 3∈P := by change 3∈(4*k+1).primeFactors; rw [hP]; simp
  have hpP : p∈P := by change p∈(4*k+1).primeFactors; rw [hP]; simp
  have hqP : q∈P := by change q∈(4*k+1).primeFactors; rw [hP]; simp
  have hp := (Nat.mem_primeFactors.mp hpP).1
  have hq := (Nat.mem_primeFactors.mp hqP).1
  have h3p := distinct_prime_coprime 3 p (by decide) hp (by omega)
  have h3q := distinct_prime_coprime 3 q (by decide) hq (by omega)
  have hpc := distinct_prime_coprime p q hp hq hpq
  have hprod (a : ℕ) (h3 : 3∣a) (hp' : p∣a) (hq' : q∣a) : 3*(p*q)∣a :=
    (Nat.Coprime.mul_right h3p h3q).mul_dvd_of_dvd_of_dvd h3
      (hpc.mul_dvd_of_dvd_of_dvd hp' hq')
  have hPpq : 105≤3*(p*q) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hp5 hq7)
  have hndvd : 3*(p*q)∣n :=
    hprod _ (Nat.mem_primeFactors.mp h3P).2.1 (Nat.mem_primeFactors.mp hpP).2.1
      (Nat.mem_primeFactors.mp hqP).2.1
  have hn105 := hPpq.trans (Nat.le_of_dvd (show 0<n by dsimp [n]; omega) hndvd)
  have hk26 : 26≤k := by dsimp [n] at hn105; omega
  have hGp : G⊆X.filter (fun a=>3*(p*q)∣a) := by
    intro a ha
    obtain ⟨haX,hG⟩ := mem_filter.mp ha
    have h3 : 3∈support P a := hG.symm ▸ h3P
    have hp' : p∈support P a := hG.symm ▸ hpP
    have hq' : q∈support P a := hG.symm ▸ hqP
    exact mem_filter.mpr ⟨haX,hprod a (mem_filter.mp h3).2 (mem_filter.mp hp').2 (mem_filter.mp hq').2⟩
  have hGcard : G.card≤(2*k)/105 :=
    (card_le_card hGp).trans ((CompositeOrdinaryCriterion.divisor_card_bound hX _).trans
      (Nat.div_le_div_left hPpq (by decide)))
  have hNp : N⊆U∪Fp∪Fq := by
    intro a ha
    obtain ⟨haX,hna⟩ := mem_filter.mp ha
    by_cases hEmpty : support P a=∅
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨haX,hEmpty⟩))
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨hxP,hxd⟩ := mem_filter.mp hx
      change x∈(4*k+1).primeFactors at hxP
      rw [hP] at hxP
      simp only [mem_insert,mem_singleton] at hxP
      rcases hxP with rfl|rfl|rfl
      · exact False.elim (hna hxd)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨haX,hxd,hna⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨haX,hxd,hna⟩)
  have hFpc : Fp.card≤(2*k)/5-((2*k)/5)/3 :=
    nonthree_subset_bound _ _ _ X hX (by decide) hp5 h3p.symm
  have hFqc : Fq.card≤(2*k)/7-((2*k)/7)/3 :=
    nonthree_subset_bound _ _ _ X hX (by decide) hq7 h3q.symm
  have hNcard := card_le_card hNp
  have hN1 := card_union_le U Fp
  have hN2 := card_union_le (U∪Fp) Fq
  have hsplit : (X.filter (fun a=>3∣a)).card+N.card=X.card :=
    card_filter_add_card_filter_not _
  have hfloor := three_floor_reserve k hk26
  rw [hk] at hsplit
  change G.card+X.card%2≤U.card
  rw [hk]
  omega

theorem cap_only_ordered_three (k p q : ℕ) (X : Finset ℕ)
    (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hp5 : 5≤p) (hq7 : 7≤q) (hpq : p≠q)
    (hP : (4*k+1).primeFactors=({3,p,q}:Finset ℕ)) :
    CoprimeGrouping (4*k+1) X ↔ (X.filter (fun a=>3∣a)).card≤k/2 := by
  rw [ThreePrimeGrouping.three_prime_reduced_iff k 3 p q X hk hX (by omega) (by omega) hpq hP]
  have h3 : 3∣4*k+1 := by
    apply (Nat.mem_primeFactors.mp ?_).2.1
    rw [hP]
    simp
  simp only [h3,true_imp_iff]
  exact ⟨And.left,fun hc=>⟨hc,unit_reserve_of_three_cap k p q X hk hX hp5 hq7 hpq hP hc⟩⟩

/-- The previously proved support theorem covers the entire no-three case
(up to three factors), without any new counting assumption. -/
theorem no_three_grouping (k : ℕ) (X : Finset ℕ) (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hP : (4*k+1).primeFactors.card≤3) (h3 : ¬3∣4*k+1) :
    CoprimeGrouping (4*k+1) X := by
  by_cases hh : k=0
  · exact CompositeVariablePairPrimeThree.grouping_of_three_cap k X hX hk
      (by rw [hh]; norm_num [Nat.primeFactors_one]) (fun h=>False.elim (h3 h))
  have h5 (p : ℕ) (hp : p∈(4*k+1).primeFactors) : 5≤p := by
    have hprime := (Nat.mem_primeFactors.mp hp).1.two_le
    have hodd := (odd_modulus_prime_factor k p hp).2
    have hne : p≠3 := fun he=>h3 (he ▸ (Nat.mem_primeFactors.mp hp).2.1)
    omega
  have hg := ordinary_four_prime_grouping (4*k+1).primeFactors X k hk (by omega) hX (by omega)
    (fun p hp=>(Nat.mem_primeFactors.mp hp).1) h5
    (by intro he; rw [he,P4_card] at hP; omega)
  obtain ⟨R,hRX,hRc,hUnit,A,B,hAB,hdis,e,he⟩ := hg
  have hPr : ∀p,p∈(4*k+1).primeFactors↔p.Prime∧p∣4*k+1 :=
    fun _=>Nat.mem_primeFactors_of_ne_zero (by omega)
  refine ⟨R,A,B,hRX,?_,fun a ha=>(coprime_iff_empty _ hPr).mpr (hUnit a ha),hAB,hdis,e,
    fun a=>(gcd_eq_one_iff_disjoint _ hPr).mpr (he a)⟩
  rwa [hk]

/-- Exact coprime grouping criterion throughout the reduced lengths of every
admissible modulus with at most three distinct prime factors. -/
theorem cap_only_three_primes (k : ℕ) (X : Finset ℕ) (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hP : (4*k+1).primeFactors.card≤3) :
    CoprimeGrouping (4*k+1) X ↔ (3∣4*k+1 → (X.filter (fun a=>3∣a)).card≤k/2) := by
  constructor
  · intro h
    exact (CompositeVariablePairPrimeThree.prime_capacity_iff_three k X hX hk).mp (grouping_capacity _ _ h)
  · intro hc
    by_cases h3 : 3∣4*k+1
    · by_cases h2 : (4*k+1).primeFactors.card≤2
      · exact CompositeVariablePairPrimeThree.grouping_of_three_cap k X hX hk h2 hc
      · have hcard : (4*k+1).primeFactors.card=3 := by omega
        have h3P : 3∈(4*k+1).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h3,by omega⟩
        have hErase : ((4*k+1).primeFactors.erase 3).card=2 := by rw [card_erase_of_mem h3P,hcard]
        obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hErase
        have hpE : p∈(4*k+1).primeFactors.erase 3 := by rw [he]; simp
        have hqE : q∈(4*k+1).primeFactors.erase 3 := by rw [he]; simp
        have hpp := (mem_erase.mp hpE).2
        have hqp := (mem_erase.mp hqE).2
        have h3p := (mem_erase.mp hpE).1
        have h3q := (mem_erase.mp hqE).1
        have hpp' := (Nat.mem_primeFactors.mp hpp).1
        have hqp' := (Nat.mem_primeFactors.mp hqp).1
        have hp5 : 5≤p := by
          have hh := hpp'.two_le
          have hh' := (odd_modulus_prime_factor k p hpp).2
          omega
        have hq5 : 5≤q := by
          have hh := hqp'.two_le
          have hh' := (odd_modulus_prime_factor k q hqp).2
          omega
        have hPeq : (4*k+1).primeFactors=({3,p,q}:Finset ℕ) := by
          rw [←he]
          exact (insert_erase h3P).symm
        rcases lt_or_gt_of_ne hpq with hlt|hgt
        · have hq7 : 7≤q := by
            have hh := (odd_modulus_prime_factor k q hqp).2
            omega
          exact (cap_only_ordered_three k p q X hk hX hp5 hq7 hpq hPeq).mpr (hc h3)
        · have hp7 : 7≤p := by
            have hh := (odd_modulus_prime_factor k p hpp).2
            omega
          have hPeq' : (4*k+1).primeFactors=({3,q,p}:Finset ℕ) := by
            rw [hPeq]
            ext a
            simp only [mem_insert,mem_singleton]
            tauto
          exact (cap_only_ordered_three k q p X hk hX hq5 hp7 hpq.symm hPeq').mpr (hc h3)
    · exact no_three_grouping k X hk hX hP h3

#print axioms unit_reserve_of_three_cap
#print axioms cap_only_ordered_three
#print axioms no_three_grouping
#print axioms cap_only_three_primes
end ThreePrimeCapOnly
