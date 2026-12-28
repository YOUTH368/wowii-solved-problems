/- SPDX-License-Identifier: MIT -/
import ConsecutiveAnchorClosureFamily

namespace ConsecutiveAnchorClosureUnion
open Finset EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral
open ConsecutiveAnchorClosureFamily ConsecutiveAnchorFamily CompositeDependentChoiceCount
open scoped BigOperators
abbrev V (k : ℕ) := ZMod (4*k+1)

def closureUnion (h : ℕ) : Finset (Finset (V (2*h))) :=
  (range (lastClosure h+1)).biUnion (closureFamily h)

theorem closureUnion_card (h : ℕ) (hh : 2≤h) :
    (closureUnion h).card=∑ r∈range (lastClosure h+1),2^(closureRanks h r).card := by
  unfold closureUnion
  rw [card_biUnion]
  · exact sum_congr rfl (fun r hr=>closureFamily_card h r hh (by have := mem_range.mp hr; omega))
  · intro r hr s hs hne
    have hr' : r≤lastClosure h := by have := mem_range.mp hr; omega
    have hs' : s≤lastClosure h := by have := mem_range.mp hs; omega
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact closureFamily_disjoint h r s hh hr' hs' hlt
    · exact (closureFamily_disjoint h s r hh hs' hr' hgt).symm

theorem closureUnion_lower (h : ℕ) (hh : 2≤h) :
    (lastClosure h+1)*2^(2*h-2-(2*h+2)/3)≤(closureUnion h).card := by
  rw [closureUnion_card h hh]
  have hL (r : ℕ) : 2^(2*h-2-(2*h+2)/3)≤2^(closureRanks h r).card := by
    apply Nat.pow_le_pow_right (by decide)
    have hB := closureRanks_card_lower h r
    rw [highRanks_card h hh] at hB
    omega
  calc
    _=∑ r∈range (lastClosure h+1),(2^(2*h-2-(2*h+2)/3):ℕ) := by simp
    _≤_ := sum_le_sum (fun r _=>hL r)

theorem closureUnion_disjoint_old (h : ℕ) (hh : 2≤h) :
    Disjoint (closureUnion h) (dependentChoiceFamily h) := by
  apply disjoint_left.mpr
  intro R hR hOld
  obtain ⟨r,hr,hR⟩ := mem_biUnion.mp hR
  have hr' : r≤lastClosure h := by have := mem_range.mp hr; omega
  exact disjoint_left.mp (closureFamily_avoids_old h r hh hr') hR hOld

theorem closureUnion_class1 (h q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hh : 2≤h) (hn : 4*(2*h)+1=3*q) :
    ∀ R∈closureUnion h,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨r,hr,hR⟩ := mem_biUnion.mp hR
  have hr' : r≤lastClosure h := by have := mem_range.mp hr; omega
  exact closureFamily_class1 h r q hq hq7 hh hn hr' R hR

#print axioms closureUnion_card
#print axioms closureUnion_lower
#print axioms closureUnion_disjoint_old
#print axioms closureUnion_class1
end ConsecutiveAnchorClosureUnion
