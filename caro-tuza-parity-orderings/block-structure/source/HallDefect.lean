/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
open Finset
namespace ParityBlock

variable {X Y B : Type*} [Fintype X] [Fintype Y]
  [DecidableEq Y] [DecidableEq B]

/-- Children whose entire cheap mask lies inside J. -/
def confined (mask : X → Finset B) (J : Finset B) : Finset X :=
  univ.filter (fun x => mask x ⊆ J)

/-- Slots belonging to the selected bins J. -/
def slots (bin : Y → B) (J : Finset B) : Finset Y :=
  univ.filter (fun y => bin y ∈ J)

def defect (mask : X → Finset B) (bin : Y → B) (e : X ≃ Y) : ℕ :=
  (univ.filter (fun x => bin (e x) ∉ mask x)).card

/-- Exact budget feasibility criterion for the binary-cost assignment.
The slot multiplicities can be arbitrary; in a clique the bins are the
four signatures of ranks, with the parent's slot removed. -/
theorem assignment_budget_iff (mask : X → Finset B) (bin : Y → B)
    (hc : Fintype.card X = Fintype.card Y) (d : ℕ) :
    (∃ e : X ≃ Y, defect mask bin e ≤ d) ↔
      ∀ J : Finset B, (confined mask J).card ≤ (slots bin J).card + d := by
  classical
  constructor
  · rintro ⟨e, he⟩ J
    let C := confined mask J
    let G := C.filter (fun x => bin (e x) ∈ mask x)
    let D := C.filter (fun x => bin (e x) ∉ mask x)
    have hsum : G.card + D.card = C.card := by
      exact Finset.card_filter_add_card_filter_not (s := C) (fun x => bin (e x) ∈ mask x)
    have hG : G.card ≤ (slots bin J).card := by
      rw [← card_image_of_injective G e.injective]
      apply card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hx' := mem_filter.mp hx
      have hsub : mask x ⊆ J := (mem_filter.mp hx'.1).2
      exact mem_filter.mpr ⟨mem_univ _,hsub hx'.2⟩
    have hD : D.card ≤ d := by
      apply le_trans _ he
      unfold defect
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    change C.card ≤ _
    omega
  · intro h
    let t : X → Finset (Y ⊕ Fin d) := fun x =>
      ((slots bin (mask x)).map Function.Embedding.inl) ∪
        (univ.map Function.Embedding.inr)
    have hh : ∀ S : Finset X, S.card ≤ (S.biUnion t).card := by
      intro S
      by_cases hS : S.Nonempty
      · let J := S.biUnion mask
        have hC : S ⊆ confined mask J := by
          intro x hx
          exact mem_filter.mpr ⟨mem_univ _, fun b hb => mem_biUnion.mpr ⟨x,hx,hb⟩⟩
        have hsub : ((slots bin J).map Function.Embedding.inl ∪
            (univ : Finset (Fin d)).map Function.Embedding.inr) ⊆ S.biUnion t := by
          intro z hz
          rcases mem_union.mp hz with hz | hz
          · obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
            obtain ⟨x,hx,hb⟩ := mem_biUnion.mp (mem_filter.mp hy).2
            exact mem_biUnion.mpr ⟨x,hx,mem_union_left _ (mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩)⟩
          · obtain ⟨x,hx⟩ := hS
            exact mem_biUnion.mpr ⟨x,hx,mem_union_right _ hz⟩
        have hd : Disjoint ((slots bin J).map (Function.Embedding.inl : Y ↪ Y ⊕ Fin d))
            ((univ : Finset (Fin d)).map Function.Embedding.inr) := by
          apply disjoint_left.mpr
          intro z hz1 hz2
          obtain ⟨y,_,rfl⟩ := mem_map.mp hz1
          obtain ⟨j,_,hj⟩ := mem_map.mp hz2
          cases hj
        have hsize := card_le_card hsub
        rw [card_union_of_disjoint hd,card_map,card_map,card_univ,Fintype.card_fin] at hsize
        exact (card_le_card hC).trans ((h J).trans hsize)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
    obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
    let base : X ≃ Y := Classical.choice ((Fintype.card_eq.mp hc))
    let p : X → Y := fun x => (f x).elim id (fun _ => base x)
    let G : Finset X := univ.filter (fun x => ∃ y : Y, f x = Sum.inl y)
    have hp : Set.InjOn p G := by
      intro a ha b hb hab
      obtain ⟨ya,hya⟩ := (mem_filter.mp ha).2
      obtain ⟨yb,hyb⟩ := (mem_filter.mp hb).2
      have hxy : ya = yb := by simpa [p,hya,hyb] using hab
      apply hf
      simp [hya,hyb,hxy]
    obtain ⟨e,he⟩ := Finset.exists_equiv_extend_of_card_eq
      (t := (univ : Finset Y)) (s := G) (f := p) (by simpa using hc)
      (by simp) hp
    let E : X ≃ Y := e.trans (⟨Subtype.val, fun y => ⟨y,mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩ : (univ : Finset Y) ≃ Y)
    have hgood : ∀ x ∈ G, bin (E x) ∈ mask x := by
      intro x hx
      obtain ⟨y,hy⟩ := (mem_filter.mp hx).2
      have hhx := hm x
      rw [hy] at hhx
      have hy_slot : y ∈ slots bin (mask x) := by
        simpa [t] using hhx
      have hex : E x = y := by simpa [E,p,hy] using he x hx
      rw [hex]
      exact (mem_filter.mp hy_slot).2
    let D := univ.filter (fun x => bin (E x) ∉ mask x)
    have hD : D.image f ⊆ (univ : Finset (Fin d)).map Function.Embedding.inr := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      cases hfx : f x with
      | inl y =>
        have hxG : x ∈ G := mem_filter.mpr ⟨mem_univ _,⟨y,hfx⟩⟩
        exact ((mem_filter.mp hx).2 (hgood x hxG)).elim
      | inr j => exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    refine ⟨E,?_⟩
    change D.card ≤ d
    rw [← card_image_of_injective D hf]
    simpa using card_le_card hD

variable [Fintype B]
/-- The maximum Hall deficiency over bin subsets is the attained optimum. -/
noncomputable def hallDeficiency (mask : X → Finset B) (bin : Y → B) : ℕ :=
  (univ : Finset (Finset B)).sup (fun J => (confined mask J).card - (slots bin J).card)

theorem assignment_attained_min (mask : X → Finset B) (bin : Y → B)
    (hc : Fintype.card X = Fintype.card Y) :
    (∃ e : X ≃ Y, defect mask bin e = hallDeficiency mask bin) ∧
      ∀ e : X ≃ Y, hallDeficiency mask bin ≤ defect mask bin e := by
  classical
  have hl : ∀ e : X ≃ Y, hallDeficiency mask bin ≤ defect mask bin e := by
    intro e
    have h := (assignment_budget_iff mask bin hc _).mp ⟨e, le_rfl⟩
    unfold hallDeficiency
    apply Finset.sup_le
    intro J _
    have hJ := h J
    omega
  have hu : ∀ J : Finset B, (confined mask J).card ≤ (slots bin J).card + hallDeficiency mask bin := by
    intro J
    have hJ : (confined mask J).card - (slots bin J).card ≤ hallDeficiency mask bin :=
      Finset.le_sup (f := fun J => (confined mask J).card - (slots bin J).card) (mem_univ J)
    omega
  obtain ⟨e,he⟩ := (assignment_budget_iff mask bin hc _).mpr hu
  exact ⟨⟨e,le_antisymm he (hl e)⟩,hl⟩

#print axioms assignment_budget_iff
#print axioms assignment_attained_min

end ParityBlock
