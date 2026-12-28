/- SPDX-License-Identifier: MIT -/
import TranslationDegrees
import MonoPairExposure

namespace DifferenceBudget
open Finset TranslationDegrees MonoPairExposure

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def monoSupport (a b c : G) : Finset G := {0,a,a+b+c,b}

def monoEdges (a b c : G) : Finset G := {a,-a,a+c,-(a+c),b,-b,b+c,-(b+c)}

/-- Every nonzero difference of a mono-pair 4-cycle support is either
one of its four signed edge lengths or one of its two signed diagonals. -/
theorem mono_support_difference (a b c δ : G) (hδ : δ≠0)
    (h : HasDifference (monoSupport a b c) δ) :
    δ∈monoEdges a b c ∨ diagonalHit a b c δ := by
  obtain ⟨x,hx,y,hy,he⟩:=h
  simp only [monoSupport,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> subst δ <;>
    simp [monoEdges,diagonalHit] at *
  all_goals first | contradiction | (abel_nf at *; aesop)

/-- A list of small mono or mixed pools can be covered by at most its
number of blocks; repair creates at most two new tags per invalid block. -/
theorem repair_card {I T : Type*} [DecidableEq I] [DecidableEq T]
    (invalid : Finset I) (replacement : I→Finset T)
    (h : ∀ i∈invalid,(replacement i).card≤2) :
    (invalid.biUnion replacement).card≤2*invalid.card := by
  exact (card_biUnion_le_card_mul _ _ _ h).trans_eq (Nat.mul_comm _ _)

theorem small_pool_bounds (r mono mixed : ℕ)
    (hm : mono<8*r+8) (hn : mixed<8*r+8) :
    mono≤8*r+7 ∧ mixed/2≤4*r+3 := by omega

theorem large_mono_bound (r edge diag : ℕ) (hedge : edge≤1) (hdiag : diag<r) :
    edge+diag≤r := by omega

theorem large_mixed_bound (r good invalid repairs reserve : ℕ) (hgood : good<r)
    (hinvalid : invalid<r) (hrepairs : repairs≤2*invalid) (hreserve : reserve≤1) :
    good+repairs+reserve≤3*r := by omega

/-- Uniform aggregate bound, allowing both small and large alternatives.
The final +1 covers the odd six-cycle absorber. -/
theorem aggregate_bound (r mono mixed odd : ℕ)
    (hm : mono≤8*r+7 ∨ mono≤r)
    (hn : mixed≤4*r+3 ∨ mixed≤3*r)
    (ho : odd≤1) : mono+mixed+odd≤12*r+11 := by
  rcases hm with h|h <;> rcases hn with h'|h' <;> omega

variable {T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

omit [Fintype G] in
/-- Deterministic composition of the per-pool active-count estimates.
The cover hypotheses describe actual block tags, not edge occurrences. -/
theorem active_budget (U : T→Finset G) (δ : G) (r : ℕ)
    (mono mixed odd : Finset T)
    (hcover : active U δ ⊆ mono∪mixed∪odd)
    (hm : mono.card≤8*r+7 ∨ mono.card≤r)
    (hn : mixed.card≤4*r+3 ∨ mixed.card≤3*r)
    (ho : odd.card≤1) :
    (active U δ).card≤12*r+11 := by
  calc
    _ ≤ (mono∪mixed∪odd).card := card_le_card hcover
    _ ≤ (mono∪mixed).card+odd.card := card_union_le _ _
    _ ≤ mono.card+mixed.card+odd.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := aggregate_bound r _ _ _ hm hn ho

/-- Point pair codegree for translated C4/C6/C8 blocks, once the
per-pool support cover is known. No matching theorem is assumed. -/
theorem codegree_budget (U : T→Finset G) (r : ℕ) (hU : ∀ t,(U t).card≤8)
    (x y : G) (mono mixed odd : Finset T)
    (hcover : active U (y-x) ⊆ mono∪mixed∪odd)
    (hm : mono.card≤8*r+7 ∨ mono.card≤r)
    (hn : mixed.card≤4*r+3 ∨ mixed.card≤3*r)
    (ho : odd.card≤1) :
    pointCodegree U x y≤96*r+88 := by
  calc
    _ ≤ 8*(active U (y-x)).card := pointCodegree_le U 8 hU x y
    _ ≤ 8*(12*r+11) := Nat.mul_le_mul_left _ (active_budget U (y-x) r mono mixed odd hcover hm hn ho)
    _ = _ := by omega

#print axioms mono_support_difference
#print axioms repair_card
#print axioms small_pool_bounds
#print axioms large_mono_bound
#print axioms large_mixed_bound
#print axioms aggregate_bound
#print axioms active_budget
#print axioms codegree_budget
end DifferenceBudget
