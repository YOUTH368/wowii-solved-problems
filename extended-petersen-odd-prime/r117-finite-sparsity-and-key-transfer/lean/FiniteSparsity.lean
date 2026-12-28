/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

namespace FiniteSparsity
open Finset

variable {Ω ι τ : Type*} [Fintype Ω] [DecidableEq Ω]
  [Fintype ι] [DecidableEq ι] [Fintype τ]

def allHit (E : τ→ι→Finset Ω) (t : τ) (J : Finset ι) : Finset Ω :=
    univ.filter (fun w=>∀ i∈J,w∈E t i)

omit [Fintype τ] in
theorem allHit_empty (E : τ→ι→Finset Ω) (t : τ) :
    (allHit E t ∅).card=Fintype.card Ω := by simp [allHit]

/-- Finite exact conditional count bound. No independence is assumed:
each newly imposed hit cuts every previously imposed event by C/L. -/
def Conditional (E : τ→ι→Finset Ω) (C L r : ℕ) : Prop :=
    ∀ t J i, J.card<r → i∉J →
      (allHit E t (insert i J)).card*L ≤ (allHit E t J).card*C

omit [Fintype τ] in
theorem intersection_bound (E : τ→ι→Finset Ω) (C L r : ℕ) (h : Conditional E C L r)
    (t : τ) (J : Finset ι) (hJ : J.card≤r) :
    (allHit E t J).card * L^J.card ≤ Fintype.card Ω * C^J.card := by
  induction J using Finset.induction_on with
  | empty => simp [allHit]
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi] at hJ ⊢
    have hstep := h t J i (by omega) hi
    have hind := ih (by omega)
    calc
      _ = ((allHit E t (insert i J)).card*L)*L^J.card := by rw [pow_succ]; ac_rfl
      _ ≤ ((allHit E t J).card*C)*L^J.card := Nat.mul_le_mul_right _ hstep
      _ = ((allHit E t J).card*L^J.card)*C := by ac_rfl
      _ ≤ (Fintype.card Ω*C^J.card)*C := Nat.mul_le_mul_right _ hind
      _ = _ := by rw [pow_succ]; ac_rfl

def hitSet (E : τ→ι→Finset Ω) (t : τ) (w : Ω) : Finset ι :=
    univ.filter (fun i=>w∈E t i)

def badAt (E : τ→ι→Finset Ω) (t : τ) (r : ℕ) : Finset Ω :=
    ((univ : Finset ι).powersetCard r).biUnion (allHit E t)

def badAny (E : τ→ι→Finset Ω) (r : ℕ) : Finset Ω :=
    (univ : Finset τ).biUnion (fun t=>badAt E t r)

omit [Fintype τ] in
theorem mem_badAt_iff (E : τ→ι→Finset Ω) (t : τ) (w : Ω) (r : ℕ) :
    w∈badAt E t r ↔ r≤(hitSet E t w).card := by
  constructor
  · intro hw
    obtain ⟨J,hJ,h⟩:=mem_biUnion.mp hw
    obtain ⟨_,he⟩:=mem_powersetCard.mp hJ
    rw [← he]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2 i hi⟩
  · intro hw
    obtain ⟨J,hJ,he⟩:=exists_subset_card_eq hw
    refine mem_biUnion.mpr ⟨J,mem_powersetCard.mpr ⟨subset_univ _,he⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,fun i hi=>(mem_filter.mp (hJ hi)).2⟩

omit [Fintype τ] in
theorem badAt_scaled (E : τ→ι→Finset Ω) (C L r : ℕ) (h : Conditional E C L r) (t : τ) :
    (badAt E t r).card * L^r ≤ (Fintype.card ι).choose r * (Fintype.card Ω*C^r) := by
  unfold badAt
  calc
    _ ≤ (∑ J ∈ (univ : Finset ι).powersetCard r,(allHit E t J).card) * L^r :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ J ∈ (univ : Finset ι).powersetCard r,(allHit E t J).card*L^r := by rw [sum_mul]
    _ ≤ ∑ _J ∈ (univ : Finset ι).powersetCard r,Fintype.card Ω*C^r := by
      apply sum_le_sum
      intro J hJ
      have hcard := (mem_powersetCard.mp hJ).2
      simpa only [hcard] using intersection_bound E C L r h t J (by omega)
    _ = _ := by simp [card_powersetCard]

theorem badAny_scaled (E : τ→ι→Finset Ω) (C L r : ℕ) (h : Conditional E C L r) :
    (badAny E r).card * L^r ≤ Fintype.card τ*((Fintype.card ι).choose r*(Fintype.card Ω*C^r)) := by
  unfold badAny
  calc
    _ ≤ (∑ t : τ,(badAt E t r).card)*L^r := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ t : τ,(badAt E t r).card*L^r := by rw [sum_mul]
    _ ≤ ∑ _t : τ,(Fintype.card ι).choose r*(Fintype.card Ω*C^r) := by
      exact sum_le_sum fun t _=>badAt_scaled E C L r h t
    _ = _ := by simp

/-- Sampling-space bad count satisfies factorial tail, in integer-scaled
form; L dominates the number of available block positions. -/
theorem factorial_tail (E : τ→ι→Finset Ω) (C L r : ℕ) (h : Conditional E C L r)
    (hL : 0<L) (hι : Fintype.card ι≤L) :
    (badAny E r).card*r.factorial ≤ Fintype.card Ω*Fintype.card τ*C^r := by
  have hscaled := badAny_scaled E C L r h
  have hchoose : (Fintype.card ι).choose r*r.factorial≤L^r := by
    rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hι _)
  have hh : ((badAny E r).card*r.factorial)*L^r ≤
      (Fintype.card Ω*Fintype.card τ*C^r)*L^r := calc
    _ = ((badAny E r).card*L^r)*r.factorial := by ac_rfl
    _ ≤ (Fintype.card τ*((Fintype.card ι).choose r*(Fintype.card Ω*C^r)))*r.factorial :=
      Nat.mul_le_mul_right _ hscaled
    _ = (Fintype.card Ω*Fintype.card τ*C^r)*((Fintype.card ι).choose r*r.factorial) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hchoose
  exact Nat.le_of_mul_le_mul_right hh (pow_pos hL _)

/-- A strict factorial budget guarantees a sample with fewer than r hits
for every target simultaneously. All assumptions are explicit integer
conditional-count inequalities, not a black-box probabilistic axiom. -/
theorem exists_sparse (E : τ→ι→Finset Ω) (C L r : ℕ) (h : Conditional E C L r)
    (hL : 0<L) (hι : Fintype.card ι≤L) (hΩ : 0<Fintype.card Ω)
    (hbudget : Fintype.card τ*C^r<r.factorial) :
    ∃ w : Ω,∀ t,(hitSet E t w).card<r := by
  have hb := factorial_tail E C L r h hL hι
  have hlt : (badAny E r).card<Fintype.card Ω := by
    by_contra hn
    have hi : Fintype.card Ω≤(badAny E r).card := Nat.le_of_not_gt hn
    have h₁ := Nat.mul_le_mul_right r.factorial hi
    have h₂ := Nat.mul_lt_mul_of_pos_left hbudget hΩ
    rw [← mul_assoc] at h₂
    omega
  have hex : ∃ w : Ω,w∉badAny E r := by
    by_contra hn
    push Not at hn
    have hsub : (univ : Finset Ω)⊆badAny E r := fun x _=>hn x
    have hc:=card_le_card hsub
    rw [card_univ] at hc
    omega
  obtain ⟨w,hw⟩:=hex
  refine ⟨w,?_⟩
  intro t
  by_contra hn
  exact hw (mem_biUnion.mpr ⟨t,mem_univ _,(mem_badAt_iff E t w r).mpr (le_of_not_gt hn)⟩)

#print axioms allHit_empty
#print axioms intersection_bound
#print axioms mem_badAt_iff
#print axioms badAt_scaled
#print axioms badAny_scaled
#print axioms factorial_tail
#print axioms exists_sparse
end FiniteSparsity
