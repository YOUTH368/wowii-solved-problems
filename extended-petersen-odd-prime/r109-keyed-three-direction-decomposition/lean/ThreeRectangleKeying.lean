/- SPDX-License-Identifier: MIT -/
import ThreeRectangleTranslation
import CompositeOddPairPrimitives
import CompositeKeyedLayer

namespace ThreeRectangleKeying
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open ThreeRectanglePositions ThreeRectangleTranslation
abbrev V (k : ℕ) := ZMod (4*k+1)

def castStarts (k : ℕ) (S : Finset ℕ) : Finset (V k) :=
  S.image (fun a:ℕ=>(a:V k))

/-- Construction interface: three vertex-cycle enumerations, exact partition
and preservation of every original direction edge outside the small explicit
sets of removed starts. The latter is stronger than Hamilton decomposition. -/
def RectangleDecomp (k B C : ℕ) : Prop :=
  ∃ A D E : V k→V k, Function.Bijective A ∧ Function.Bijective D ∧ Function.Bijective E ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover E) ∧
    Disjoint (cyclicOrderCover D) (cyclicOrderCover E) ∧
    cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E
      = edgeCover ({1,(B:V k),(C:V k)}:Finset (V k)) ∧
    (∀ x, x∉castStarts k (unitStarts B C) → orbitEdge 1 x∈cyclicOrderCover A) ∧
    (∀ x, x∉castStarts k (largeStarts B) → orbitEdge (B:V k) x∈cyclicOrderCover D) ∧
    (∀ x, x∉castStarts k (smallStarts B) → orbitEdge (C:V k) x∈cyclicOrderCover E)

theorem translated_disjoint {k : ℕ} (A B : V k→V k) (t : V k)
    (h : Disjoint (cyclicOrderCover A) (cyclicOrderCover B)) :
    Disjoint (cyclicOrderCover (fun z=>A z-t)) (cyclicOrderCover (fun z=>B z-t)) := by
  apply disjoint_left.mpr
  intro e
  refine Sym2.ind ?_ e
  intro x y hx hy
  exact disjoint_left.mp h ((translated_cycle_mem A t x y).mp hx)
    ((translated_cycle_mem B t x y).mp hy)

theorem translated_partition {k : ℕ} (A D E : V k→V k) (t : V k)
    (S : Finset (V k)) (h : cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover S) :
    cyclicOrderCover (fun z=>A z-t) ∪ cyclicOrderCover (fun z=>D z-t) ∪
      cyclicOrderCover (fun z=>E z-t)=edgeCover S := by
  ext e
  refine Sym2.ind ?_ e
  intro x y
  simp only [mem_union,translated_cycle_mem]
  rw [←mem_union,←mem_union,h,edgeCover_mem_iff,edgeCover_mem_iff]
  have h1 : y+t-(x+t)=y-x := by abel
  have h2 : x+t-(y+t)=x-y := by abel
  rw [h1,h2]

/-- Once the explicit rectangle decomposition has been constructed, the
small-set avoidance lemma establishes any prescribed three edges. -/
theorem rectangle_keyed_cycles (k B C : ℕ) (hk : 16<4*k+1)
    (hc : 0<C) (hBC : C+3≤B) (h : RectangleDecomp k B C) (x y z : V k) :
    ∃ A D E : V k→V k, Function.Bijective A ∧ Function.Bijective D ∧ Function.Bijective E ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover E) ∧
    Disjoint (cyclicOrderCover D) (cyclicOrderCover E) ∧
    cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E
      = edgeCover ({1,(B:V k),(C:V k)}:Finset (V k)) ∧
    orbitEdge 1 x∈cyclicOrderCover A ∧ orbitEdge (B:V k) y∈cyclicOrderCover D ∧
    orbitEdge (C:V k) z∈cyclicOrderCover E := by
  obtain ⟨A,D,E,hA,hD,hE,hdAD,hdAE,hdDE,hcover,h1,h2,h3⟩ := h
  obtain ⟨t,ht1,ht2,ht3⟩ := actual_rectangle_translation k B C hk x y z hc hBC
  exact ⟨fun w=>A w-t,fun w=>D w-t,fun w=>E w-t,
    translate_cycle_bijective hA t,translate_cycle_bijective hD t,translate_cycle_bijective hE t,
    translated_disjoint A D t hdAD,translated_disjoint A E t hdAE,translated_disjoint D E t hdDE,
    translated_partition A D E t _ hcover,
    (translated_cycle_orbit_mem A t 1 x).mpr (h1 _ ht1),
    (translated_cycle_orbit_mem D t (B:V k) y).mpr (h2 _ ht2),
    (translated_cycle_orbit_mem E t (C:V k) z).mpr (h3 _ ht3)⟩

#print axioms translated_disjoint
#print axioms translated_partition
#print axioms rectangle_keyed_cycles
end ThreeRectangleKeying
