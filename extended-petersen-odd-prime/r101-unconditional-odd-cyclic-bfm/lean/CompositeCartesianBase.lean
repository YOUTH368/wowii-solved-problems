/- SPDX-License-Identifier: MIT -/
import CompositeColoredGrid

namespace CompositeCartesianBase
open CompositeColoredGrid

def cartVerts0 : Fin (3*3) → Vertex 3 3 := ![(0,0),(0,1),(0,2),(1,2),(1,0),(1,1),(2,1),(2,2),(2,0)]
def cartVerts1 : Fin (3*3) → Vertex 3 3 := ![(0,0),(0,2),(2,2),(1,2),(1,1),(0,1),(2,1),(2,0),(1,0)]
def cartTags0 : Fin (3*3) → Tag 3 3 := ![(false,(0,0)),(false,(0,1)),(true,(0,2)),(false,(1,2)),(false,(1,0)),(true,(1,1)),(false,(2,1)),(false,(2,2)),(true,(2,0))]
def cartTags1 : Fin (3*3) → Tag 3 3 := ![(false,(0,2)),(true,(2,2)),(true,(1,2)),(false,(1,1)),(true,(0,1)),(true,(2,1)),(false,(2,0)),(true,(1,0)),(true,(0,0))]

theorem cartVerts0_bijective : Function.Bijective cartVerts0 := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide
theorem cartVerts1_bijective : Function.Bijective cartVerts1 := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide
theorem cartTags0_injective : Function.Injective cartTags0 := by
  unfold Function.Injective
  decide
theorem cartTags1_injective : Function.Injective cartTags1 := by
  unfold Function.Injective
  decide
theorem cartIncidence0 (i : Fin (3*3)) : edgeRep (0:Fin 3) (cartTags0 i)=s(cartVerts0 i,cartVerts0 (nextIndex i)) := by
  fin_cases i <;> decide
theorem cartIncidence1 (i : Fin (3*3)) : edgeRep (0:Fin 3) (cartTags1 i)=s(cartVerts1 i,cartVerts1 (nextIndex i)) := by
  fin_cases i <;> decide

def cartCycle0 : GridCycle 3 3 (0:Fin 3) := ⟨cartVerts0,cartTags0,cartVerts0_bijective,cartTags0_injective,cartIncidence0⟩
def cartCycle1 : GridCycle 3 3 (0:Fin 3) := ⟨cartVerts1,cartTags1,cartVerts1_bijective,cartTags1_injective,cartIncidence1⟩

theorem cartDisjoint : ∀ i j, cartCycle0.tags i ≠ cartCycle1.tags j := by
  decide
theorem cartCover : ∀ e : Tag 3 3, (∃ i,cartCycle0.tags i=e) ∨ (∃ i, cartCycle1.tags i=e) := by
  decide

def cartesianBase : ColoredPair 3 3 (0:Fin 3) := ⟨cartCycle0,cartCycle1,cartDisjoint,cartCover⟩

theorem cartBothSeams : HasHSeam cartesianBase.first ∧ HasHSeam cartesianBase.second ∧ HasVSeam cartesianBase.first ∧ HasVSeam cartesianBase.second := by
  unfold HasHSeam HasVSeam
  decide

#print axioms cartVerts0_bijective
#print axioms cartVerts1_bijective
#print axioms cartTags0_injective
#print axioms cartTags1_injective
#print axioms cartIncidence0
#print axioms cartIncidence1
#print axioms cartDisjoint
#print axioms cartCover
#print axioms cartBothSeams
end CompositeCartesianBase
