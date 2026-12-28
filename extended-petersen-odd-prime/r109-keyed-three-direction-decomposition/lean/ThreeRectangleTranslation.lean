/- SPDX-License-Identifier: MIT -/
import ThreeRectanglePositions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

namespace ThreeRectangleTranslation
open Finset ThreeRectanglePositions

/-- Each forbidden start in a factor excludes only one translation.
Three factors with at most 8,4,4 forbidden starts leave a common
translation when the vertex group has more than sixteen elements. -/
theorem common_translation {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B C : Finset G) (x y z : G)
    (ha : A.card≤8) (hb : B.card≤4) (hc : C.card≤4) (hG : 16<Fintype.card G) :
    ∃ t : G, x+t∉A ∧ y+t∉B ∧ z+t∉C := by
  let U := A.image (fun a=>a-x) ∪ B.image (fun b=>b-y) ∪ C.image (fun c=>c-z)
  have hA : (A.image (fun a=>a-x)).card≤8 := card_image_le.trans ha
  have hB : (B.image (fun b=>b-y)).card≤4 := card_image_le.trans hb
  have hC : (C.image (fun c=>c-z)).card≤4 := card_image_le.trans hc
  have hU : U.card≤16 := by
    dsimp [U]
    have h₁ := card_union_le (A.image (fun a=>a-x)) (B.image (fun b=>b-y))
    have h₂ := card_union_le (A.image (fun a=>a-x) ∪ B.image (fun b=>b-y)) (C.image (fun c=>c-z))
    omega
  have hne : U ≠ univ := by
    intro he
    rw [he,card_univ] at hU
    omega
  have hex : ∃ t : G,t∉U := by
    by_contra! h
    exact hne (eq_univ_iff_forall.mpr h)
  obtain ⟨t,ht⟩:=hex
  refine ⟨t,?_,?_,?_⟩
  · intro he
    apply ht
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x+t,he,by abel⟩))
  · intro he
    apply ht
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y+t,he,by abel⟩))
  · intro he
    apply ht
    exact mem_union_right _ (mem_image.mpr ⟨z+t,he,by abel⟩)

/-- A common translation for the exact rectangle starts in the actual
cyclic group, for arbitrary prescribed origins. -/
theorem actual_rectangle_translation (k B C : ℕ) (hk : 16<4*k+1)
    (x y z : ZMod (4*k+1)) (hC : 0<C) (hBC : C+3≤B) :
    ∃ t : ZMod (4*k+1),
      x+t∉(unitStarts B C).image (fun a:ℕ=>(a:ZMod (4*k+1))) ∧
      y+t∉(largeStarts B).image (fun a:ℕ=>(a:ZMod (4*k+1))) ∧
      z+t∉(smallStarts B).image (fun a:ℕ=>(a:ZMod (4*k+1))) := by
  apply common_translation
  · exact card_image_le.trans (le_of_eq (unit_starts_card B C hC hBC))
  · exact card_image_le.trans (le_of_eq (large_starts_card B (by omega)))
  · exact card_image_le.trans (le_of_eq (small_starts_card B (by omega)))
  · simpa only [ZMod.card] using hk

#print axioms common_translation
#print axioms actual_rectangle_translation
end ThreeRectangleTranslation
