/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Lean.Elab.Tactic.Omega

namespace ThreeRectanglePositions
open Finset

/-- The four swaps have two nested pairs of disjoint intervals. These
are the eight removed starts of unit edges. -/
def unitStarts (B C : ℕ) : Finset ℕ := {0,B,B+1,2*B+1,1,1+C,B+2,B+2+C}
def largeStarts (B : ℕ) : Finset ℕ := {0,1,B+1,B+2}
def smallStarts (B : ℕ) : Finset ℕ := {1,2,B+2,B+3}

theorem noncrossing (n B C : ℕ) (hc : 0<C) (hBC : C+3≤B)
    (hBn : 2*B+3≤n) :
    0<1 ∧ 1<1+C ∧ 1+C<B ∧ B<B+1 ∧ B+1<B+2 ∧
    B+2<B+2+C ∧ B+2+C<2*B+1 ∧ 2*B+1+1<n := by omega

theorem position_bounds (n B C : ℕ) (hc : 0<C) (hBC : C+3≤B)
    (hBn : 2*B+3≤n) :
    unitStarts B C⊆range n ∧ largeStarts B⊆range n ∧ smallStarts B⊆range n := by
  constructor
  · intro x hx
    simp only [unitStarts,mem_insert,mem_singleton] at hx
    rw [mem_range]
    omega
  constructor
  · intro x hx
    simp only [largeStarts,mem_insert,mem_singleton] at hx
    rw [mem_range]
    omega
  · intro x hx
    simp only [smallStarts,mem_insert,mem_singleton] at hx
    rw [mem_range]
    omega

theorem residue_pairs (B : ℕ) (hb : B%3=0) :
    (0:ℕ)%3=0 ∧ (0+1)%3=1 ∧ (B+1)%3=1 ∧ (B+2)%3=2 ∧
    (1:ℕ)%3=1 ∧ (1+1)%3=2 ∧ (B+2)%3=2 ∧ (B+3)%3=0 := by omega

theorem unit_starts_card (B C : ℕ) (hc : 0<C) (hBC : C+3≤B) :
    (unitStarts B C).card=8 := by
  simp only [unitStarts]
  repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
  simp

theorem large_starts_card (B : ℕ) (hb : 0<B) : (largeStarts B).card=4 := by
  simp only [largeStarts]
  repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
  simp

theorem small_starts_card (B : ℕ) (hb : 0<B) : (smallStarts B).card=4 := by
  simp only [smallStarts]
  repeat' rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
  simp

theorem folded_spacing (n B C : ℕ) (hn : n%3=0) (_hodd : n%2=1)
    (hB : B%3=0) (hC : C%3=0) (_hc : 0<C) (hlt : C<B)
    (hfold : 2*B<n) : C+3≤B ∧ 2*B+3≤n := by omega

#print axioms noncrossing
#print axioms position_bounds
#print axioms residue_pairs
#print axioms unit_starts_card
#print axioms large_starts_card
#print axioms small_starts_card
#print axioms folded_spacing
end ThreeRectanglePositions
