/- SPDX-License-Identifier: MIT -/
import CompositeQuarterCount
import Mathlib.RingTheory.Radical.NatInt

namespace CompositeParityCorrectionProduct
open Finset ArithmeticFunction CompositeQuarterCount UniqueFactorizationMonoid
open scoped Moebius

/-- The mod-four character as an arithmetic function on naturals. -/
def chiFourNat : ArithmeticFunction ℤ :=
  ⟨fun n=>ZMod.χ₄ (n:ZMod 4),by decide⟩

theorem chiFourNat_mult : chiFourNat.IsMultiplicative := by
  refine ⟨?_,?_⟩
  · change ZMod.χ₄ (1:ZMod 4)=1
    exact map_one _
  · intro m n _
    change ZMod.χ₄ ((m*n:ℕ):ZMod 4)=ZMod.χ₄ (m:ZMod 4)*ZMod.χ₄ (n:ZMod 4)
    rw [Nat.cast_mul,map_mul]

/-- The Möbius correction is insensitive to prime exponents. -/
theorem correction_radical (n : ℕ) (hn : n≠0) :
    correction n=correction (radical n) := by
  classical
  unfold correction
  calc
    _ = ∑ d∈n.divisors with Squarefree d, μ d*ZMod.χ₄ (d:ZMod 4) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd hn'
      have hs : ¬Squarefree d := fun h => hn' (mem_filter.mpr ⟨hd,h⟩)
      rw [moebius_eq_zero_of_not_squarefree hs,zero_mul]
    _ = ∑ d∈(radical n).divisors with Squarefree d, μ d*ZMod.χ₄ (d:ZMod 4) := by
      rw [Nat.sum_divisors_filter_squarefree hn,Nat.sum_divisors_filter_squarefree radical_ne_zero]
      simp only [Nat.factors_eq]
      change (∑ i∈n.primeFactors.powerset, μ i.val.prod*ZMod.χ₄ (i.val.prod:ZMod 4)) =
        ∑ i∈(radical n).primeFactors.powerset, μ i.val.prod*ZMod.χ₄ (i.val.prod:ZMod 4)
      rw [Nat.primeFactors_radical]
    _ = _ := by rw [Nat.divisors_filter_squarefree_of_squarefree squarefree_radical]

theorem correction_product (n : ℕ) (hn : n≠0) :
    correction n=∏ p∈n.primeFactors,(1-ZMod.χ₄ (p:ZMod 4)) := by
  rw [correction_radical n hn,←Nat.primeFactors_radical n]
  exact (ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
      chiFourNat chiFourNat_mult squarefree_radical).symm

theorem correction_nonneg (n : ℕ) (hn : n≠0) : 0 ≤ correction n := by
  rw [correction_product n hn]
  apply prod_nonneg
  intro p _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split <;> (try split) <;> norm_num

/-- On an odd modulus the correction is zero if a prime is one mod four,
and otherwise exactly two to the number of distinct prime factors. -/
theorem correction_odd_formula (n : ℕ) (hn : n%2=1) :
    correction n=if ∃ p∈n.primeFactors,p%4=1 then 0 else 2^n.primeFactors.card := by
  classical
  rw [correction_product n (by omega)]
  split
  · rename_i h
    obtain ⟨p,hp,hm⟩ := h
    exact prod_eq_zero hp (by rw [ZMod.χ₄_nat_one_mod_four hm]; norm_num)
  · rename_i h
    have he : ∀ p∈n.primeFactors,1-ZMod.χ₄ (p:ZMod 4)=(2:ℤ) := by
      intro p hp
      have h1 : p%4≠1 := fun he => h ⟨p,hp,he⟩
      have hodd : p%2=1 := by
        obtain ⟨a,ha⟩ := Nat.dvd_of_mem_primeFactors hp
        have h0 := congrArg (fun v : ℕ=>v%2) ha
        rw [Nat.mul_mod,hn] at h0
        by_contra! hnot
        have hp0 : p%2=0 := by omega
        rw [hp0,zero_mul,Nat.zero_mod] at h0
        omega
      rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      norm_num
    simp only [prod_congr rfl he,prod_const]

#print axioms chiFourNat_mult
#print axioms correction_radical
#print axioms correction_product
#print axioms correction_nonneg
#print axioms correction_odd_formula
end CompositeParityCorrectionProduct
