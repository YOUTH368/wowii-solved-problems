/- SPDX-License-Identifier: MIT -/
import CompositeCompleteDependentFamily
import DependentClosedProduct

namespace CompositeClosedDependentGraphCount
open Finset EPGHole EPGGraph
open DependentBadInventory DependentRootInventory CompositeCompleteSlotMasks CompositeCompleteDependentFamily

def goodCount (q : ℕ) : ℕ :=
  q-left q-((q+5)/6-(left q+5)/6)-((q+4)/6-(left q+4)/6)
def mixedCount (q : ℕ) : ℕ := if q%6=1 ∧ left q < q then 1 else 0
def doubleCount (q : ℕ) : ℕ := (q+4)/6-(left q+5)/6
def freeLoss (q : ℕ) : ℕ := 2*q/3+1-(q+4)/6

def closedCount (q : ℕ) : ℕ :=
  2^(3*q+1-freeLoss q-(goodCount q+mixedCount q)-2*doubleCount q) *
    3^(goodCount q+mixedCount q) * 5^(doubleCount q)

theorem productCount_three (q : ℕ) : productCount (3*q+1)=closedCount q := by
  unfold productCount closedCount goodCount mixedCount doubleCount freeLoss
  rw [closed_component_product,goodDep_count,mixedDep_count,doubleDep_count,
    EvenFreeSlotMasks.affected_count_three (3*q+1) (by omega)]
  rw [show (3*q+1)/3=q by omega]

/-- Complete family cardinality for every modulus divisible by three, with
explicit powers of 2, 3 and 5 from finite dependency components. -/
theorem closed_dependent_graph_count (q : ℕ) (hq : 1≤q) :
    let h:=3*q+1
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      F.card=closedCount q ∧
      ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  dsimp only
  obtain ⟨F,hF,hC⟩ := complete_dependent_graph_count (3*q+1) (by omega)
  rw [productCount_three q] at hF
  exact ⟨F,hF,hC⟩

#print axioms productCount_three
#print axioms closed_dependent_graph_count
end CompositeClosedDependentGraphCount
