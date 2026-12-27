/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold

/-! Exact finite product for disjoint Boolean central groups with independent leaves.
The choice at a center, if enabled, turns on every center and every leaf.
Otherwise all centers are off and the leaf bits are independent. -/
namespace CompositeComponentProduct
open Finset
open scoped BigOperators

variable {I X : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]

def localMasks (C P : Finset X) (en : Bool) : Finset (Finset X) :=
  P.powerset ∪ (if en then {C ∪ P} else ∅)

theorem mem_localMasks_iff (C P S : Finset X) (en : Bool) :
    S ∈ localMasks C P en ↔ S ⊆ P ∨ (en = true ∧ S = C ∪ P) := by
  cases en
  · simp [localMasks]
  · simp [localMasks,or_comm]

theorem localMasks_subset (C P S : Finset X) (en : Bool)
    (hS : S ∈ localMasks C P en) : S ⊆ C ∪ P := by
  rcases (mem_localMasks_iff C P S en).mp hS with h|⟨_,rfl⟩
  · exact h.trans subset_union_right
  · exact subset_rfl

theorem localMasks_card (C P : Finset X) (en : Bool) (hC : C ≠ ∅)
    (hd : Disjoint C P) : (localMasks C P en).card = 2^P.card + if en then 1 else 0 := by
  cases en
  · simp [localMasks,card_powerset]
  · have hn : C ∪ P ∉ P.powerset := by
      intro h
      have hc : C ⊆ P := subset_union_left.trans (mem_powerset.mp h)
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hC
      exact (disjoint_left.mp hd hx (hc hx))
    change (P.powerset ∪ {C ∪ P}).card = 2^P.card+1
    rw [card_union_of_disjoint (disjoint_singleton_right.mpr hn),card_powerset,card_singleton]

abbrev Choice (C P : I → Finset X) (en : I → Bool) :=
  ∀ i, ↑(localMasks (C i) (P i) (en i))

def assemble (C P : I → Finset X) (en : I → Bool) (f : Choice C P en) : Finset X :=
  univ.biUnion (fun i => (f i).val)

def componentMasks (C P : I → Finset X) (en : I → Bool) : Finset (Finset X) := by
  classical
  exact univ.image (assemble C P en)

def Support (C P : I → Finset X) : Finset X := univ.biUnion (fun i=>C i ∪ P i)

omit [DecidableEq I] in
theorem assemble_subset (C P : I → Finset X) (en : I → Bool) (f : Choice C P en) :
    assemble C P en f ⊆ Support C P := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,localMasks_subset _ _ _ _ (f i).property hx⟩

theorem assemble_inter (C P : I → Finset X) (en : I → Bool)
    (hdis : Pairwise fun i j => Disjoint (C i ∪ P i) (C j ∪ P j))
    (f : Choice C P en) (i : I) : (assemble C P en f) ∩ (C i ∪ P i) = (f i).val := by
  ext x
  rw [mem_inter]
  constructor
  · rintro ⟨ha,hx⟩
    obtain ⟨j,_,hxj⟩ := mem_biUnion.mp ha
    by_cases hj : j=i
    · subst j
      exact hxj
    · exact False.elim (disjoint_left.mp (hdis hj) (localMasks_subset _ _ _ _ (f j).property hxj) hx)
  · intro hx
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,localMasks_subset _ _ _ _ (f i).property hx⟩

theorem assemble_injective (C P : I → Finset X) (en : I → Bool)
    (hdis : Pairwise fun i j => Disjoint (C i ∪ P i) (C j ∪ P j)) :
    Function.Injective (assemble C P en) := by
  intro f g h
  funext i
  apply Subtype.ext
  rw [←assemble_inter C P en hdis f i,←assemble_inter C P en hdis g i,h]

/-- Exact product count for the finite family of admissible masks. -/
theorem componentMasks_card (C P : I → Finset X) (en : I → Bool)
    (hC : ∀ i, C i ≠ ∅) (hd : ∀ i, Disjoint (C i) (P i))
    (hdis : Pairwise fun i j => Disjoint (C i ∪ P i) (C j ∪ P j)) :
    (componentMasks C P en).card = ∏ i, (2^(P i).card + if en i then 1 else 0) := by
  classical
  unfold componentMasks
  rw [card_image_of_injective _ (assemble_injective C P en hdis),card_univ,Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_coe,localMasks_card _ _ _ (hC i) (hd i)]

/-- Completeness: every mask satisfying the local state condition occurs. -/
theorem mem_componentMasks_iff (C P : I → Finset X) (en : I → Bool)
    (hdis : Pairwise fun i j => Disjoint (C i ∪ P i) (C j ∪ P j))
    (S : Finset X) : S ∈ componentMasks C P en ↔
      S ⊆ Support C P ∧ ∀ i, S ∩ (C i ∪ P i) ∈ localMasks (C i) (P i) (en i) := by
  classical
  unfold componentMasks
  constructor
  · intro hS
    obtain ⟨f,_,rfl⟩ := mem_image.mp hS
    refine ⟨assemble_subset C P en f,fun i=>?_⟩
    rw [assemble_inter C P en hdis]
    exact (f i).property
  · rintro ⟨hS,hl⟩
    let f : Choice C P en := fun i => ⟨_,hl i⟩
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hi).1
    · intro hx
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (hS hx)
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,hxi⟩⟩

#print axioms mem_localMasks_iff
#print axioms localMasks_subset
#print axioms localMasks_card
#print axioms assemble_subset
#print axioms assemble_inter
#print axioms assemble_injective
#print axioms componentMasks_card
#print axioms mem_componentMasks_iff
end CompositeComponentProduct
