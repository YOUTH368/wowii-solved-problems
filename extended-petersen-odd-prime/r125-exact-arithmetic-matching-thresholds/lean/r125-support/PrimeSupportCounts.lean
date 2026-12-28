/- SPDX-License-Identifier: MIT -/
import FoldedClassCount
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
namespace PrimeSupportCounts
open Finset FoldedClassCount

def prodP (A : Finset ℕ) : ℕ := ∏ p ∈ A, p

def weight (P A : Finset ℕ) : ℕ := ∏ p ∈ P \ A, (p-1)

def support (P : Finset ℕ) (a : ℕ) := P.filter (fun p => p ∣ a)

theorem prod_pos {P : Finset ℕ} (hp : ∀ p∈P, p.Prime) : 0<prodP P := by
  apply Finset.prod_pos
  exact fun p h => (hp p h).pos

theorem factors {P : Finset ℕ} (hp : ∀ p∈P, p.Prime) :
    (prodP P).primeFactors=P := Nat.primeFactors_prod hp

theorem product_split {P A : Finset ℕ} (hA : A⊆P) :
    prodP A * prodP (P\A) = prodP P := by
  unfold prodP
  have hd : Disjoint A (P\A) := by
    rw [disjoint_left]
    exact fun p ha hb => (mem_sdiff.mp hb).2 ha
  rw [← Finset.prod_union hd]
  congr 1
  exact union_sdiff_of_subset hA

theorem prod_coprime {P A : Finset ℕ} (hp : ∀ p∈P, p.Prime) (hA : A⊆P) :
    (prodP (P\A)).Coprime (prodP A) := by
  rw [← Nat.disjoint_primeFactors (Nat.ne_of_gt (prod_pos fun p h => hp p (mem_sdiff.mp h).1))
    (Nat.ne_of_gt (prod_pos fun p h => hp p (hA h)))]
  rw [factors (fun p h => hp p (mem_sdiff.mp h).1), factors (fun p h => hp p (hA h))]
  rw [disjoint_left]
  exact fun p h1 h2 => (mem_sdiff.mp h1).2 h2

theorem prod_totient {P : Finset ℕ} (hp : ∀ p∈P, p.Prime) :
    (prodP P).totient=∏ p∈P, (p-1) := by
  induction P using Finset.induction_on with
  | empty => simp [prodP]
  | @insert p P hn ih =>
    have hpp := hp p (mem_insert_self _ _)
    have hP : ∀ q∈P, q.Prime := fun q h => hp q (mem_insert_of_mem h)
    have hc : p.Coprime (prodP P) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (hpp.coprime_iff_not_dvd).mpr (fun hd => hn (((hP q hq).dvd_iff_eq hpp.ne_one).mp hd ▸ hq))
    rw [prodP,prod_insert hn]
    change (p * prodP P).totient = _
    rw [Nat.totient_mul hc,Nat.totient_prime hpp,prod_insert hn,ih hP]

theorem support_iff {P A : Finset ℕ} (hp : ∀ p∈P, p.Prime) (hA : A⊆P)
    {x : ℕ} (hx : x≠0) :
    support P x=A ↔ prodP A ∣ x ∧ (prodP (P\A)).Coprime x := by
  have hpa : ∀ p∈A,p.Prime := fun p h => hp p (hA h)
  have hpq : ∀ p∈P\A,p.Prime := fun p h => hp p (mem_sdiff.mp h).1
  have hd : prodP A ∣ x ↔ A⊆x.primeFactors := by
    have h := Nat.prod_primeFactors_dvd_iff (n:=prodP A) hx
    rw [factors hpa] at h
    exact h
  have hc : (prodP (P\A)).Coprime x ↔ Disjoint (P\A) x.primeFactors := by
    rw [← Nat.disjoint_primeFactors (Nat.ne_of_gt (prod_pos hpq)) hx, factors hpq]
  rw [hd,hc]
  constructor
  · intro h
    constructor
    · intro p ha
      have hm : p∈support P x := h.symm ▸ ha
      exact Nat.mem_primeFactors.mpr ⟨hp p (hA ha), (mem_filter.mp hm).2, hx⟩
    · rw [disjoint_left]
      intro p h1 h2
      have hm : p∈support P x := mem_filter.mpr ⟨(mem_sdiff.mp h1).1,(Nat.mem_primeFactors.mp h2).2.1⟩
      rw [h] at hm
      exact (mem_sdiff.mp h1).2 hm
  · rintro ⟨h1,h2⟩
    ext p
    constructor
    · intro hm
      by_contra h
      exact (disjoint_left.mp h2) (mem_sdiff.mpr ⟨(mem_filter.mp hm).1,h⟩)
        (Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp hm).1,(mem_filter.mp hm).2,hx⟩)
    · intro hm
      exact mem_filter.mpr ⟨hA hm,(Nat.mem_primeFactors.mp (h1 hm)).2.1⟩

theorem exact_support_count {P A : Finset ℕ} (hp : ∀ p∈P,p.Prime) (hA : A⊆P)
    {m : ℕ} (ho : Odd (prodP P*m)) :
    2*((Icc 1 (prodP P*m/2)).filter (fun x => support P x=A)).card =
       m*weight P A - (if A=P then 1 else 0) := by
  have hq : 0<prodP (P\A) := prod_pos fun p h => hp p (mem_sdiff.mp h).1
  have hd : 0<prodP A := prod_pos fun p h => hp p (hA h)
  have hsplit := product_split hA
  have hoq : Odd (prodP (P\A)*m) := by
    rw [← hsplit,mul_assoc] at ho
    exact (Nat.odd_mul.mp ho).2
  have hcard := cls_count hd hq (prod_coprime hp hA) hoq
  have hfactor : prodP (P\A)=1 ↔ A=P := by
    constructor
    · intro h
      have h' := factors (P:=P\A) (fun p h => hp p (mem_sdiff.mp h).1)
      rw [h,Nat.primeFactors_one] at h'
      exact le_antisymm hA (sdiff_eq_empty_iff_subset.mp h'.symm)
    · intro h
      subst A
      simp [prodP]
  rw [prod_totient (fun p h => hp p (mem_sdiff.mp h).1)] at hcard
  simp only [hfactor] at hcard
  have hset : cls (prodP A) (prodP (P\A)) m =
      (Icc 1 (prodP P*m/2)).filter (fun x => support P x=A) := by
    unfold cls
    rw [← mul_assoc,hsplit]
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,(support_iff hp hA (by have := (mem_Icc.mp hx).1; omega)).mpr h⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,(support_iff hp hA (by have := (mem_Icc.mp hx).1; omega)).mp h⟩
  rw [hset] at hcard
  exact hcard

#print axioms prod_pos
#print axioms factors
#print axioms product_split
#print axioms prod_coprime
#print axioms prod_totient
#print axioms support_iff
#print axioms exact_support_count
end PrimeSupportCounts
