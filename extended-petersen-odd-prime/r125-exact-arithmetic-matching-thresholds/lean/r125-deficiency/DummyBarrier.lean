/- SPDX-License-Identifier: MIT -/
import UniversalThreshold
import Mathlib.Data.Fintype.Sum
namespace DummyBarrier
open SimpleGraph TutteBarrier UniversalThreshold
noncomputable section
variable {V : Type*} [Finite V]

/-- Add d universal, mutually adjacent vertices. -/
def augment (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := match x,y with
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => a ≠ b
    | _,_ => True
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact h.symm | trivial⟩
  loopless := ⟨by intro x h; cases x <;> first | exact G.loopless.irrefl _ h | exact h rfl⟩

def leftHom (G : SimpleGraph V) (d : ℕ) : G →g augment G d where
  toFun := Sum.inl
  map_rel' := fun h => h

omit [Finite V] in
theorem dummy_universal (G : SimpleGraph V) (d : ℕ) (i : Fin d) :
    (augment G d).IsUniversal (Sum.inr i) := by
  intro z hz
  cases z with
  | inl v => trivial
  | inr j => exact fun h => hz (congrArg Sum.inr h)

def imageIso (G : SimpleGraph V) (d : ℕ) (W : Set V) :
    G.induce W ≃g (augment G d).induce (Sum.inl '' W) where
  toEquiv :=
    { toFun := fun v => ⟨Sum.inl v.val,⟨v.val,v.prop,rfl⟩⟩
      invFun := fun v => ⟨Classical.choose v.prop, (Classical.choose_spec v.prop).1⟩
      left_inv := by intro v; ext; exact Sum.inl.inj (Classical.choose_spec (show Sum.inl v.val∈Sum.inl '' W from ⟨v.val,v.prop,rfl⟩)).2
      right_inv := by intro v; ext; exact (Classical.choose_spec v.prop).2 }
  map_rel_iff' := by rfl

theorem barrier_image (G : SimpleGraph V) (d : ℕ) (W : Set V) :
    barrier (augment G d) (Sum.inl '' W) = barrier G W := by
  unfold barrier
  rw [Set.ncard_image_of_injective _ Sum.inl_injective, ← odd_iso (imageIso G d W)]

theorem augment_card (d : ℕ) : Nat.card (V ⊕ Fin d) = Nat.card V + d := by
  let := Fintype.ofFinite V
  simp [Nat.card_eq_fintype_card]

theorem augment_tutte (G : SimpleGraph V) (d : ℕ) (he : Even (Nat.card V+d)) :
    (∃ M : (augment G d).Subgraph, M.IsPerfectMatching) ↔
      ∀ W : Set V, barrier G W ≤ Nat.card V+d := by
  let := Fintype.ofFinite V
  let H := augment G d
  have hc := augment_card (V:=V) d
  let e : H ≃g H.induce (Set.univ : Set (V ⊕ Fin d)) :=
    { toEquiv :=
        { toFun := fun v => ⟨v,Set.mem_univ v⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := by rfl }
  have hh : (∃ M : H.Subgraph,M.IsPerfectMatching) ↔
      ∃ M : (H.induce Set.univ).Subgraph,M.IsPerfectMatching := by
    constructor <;> rintro ⟨M,hM⟩
    · refine ⟨M.map e.toHom,?_⟩
      rw [Subgraph.isPerfectMatching_iff] at hM ⊢
      intro v
      obtain ⟨w,hw⟩ := hM (e.symm v)
      refine ⟨e w,⟨?_,?_⟩⟩
      · exact ⟨e.symm v,w,hw.1,e.apply_symm_apply v,rfl⟩
      · rintro y ⟨a,b,hab,ha,hb⟩
        have ha' : a=e.symm v := by rw [← ha]; exact (e.symm_apply_apply a).symm
        subst a
        rw [← hb, hw.2 b hab]
        rfl
    · refine ⟨M.map e.symm.toHom,?_⟩
      rw [Subgraph.isPerfectMatching_iff] at hM ⊢
      intro v
      obtain ⟨w,hw⟩ := hM (e v)
      refine ⟨e.symm w,⟨?_,?_⟩⟩
      · exact ⟨e v,w,hw.1,e.symm_apply_apply v,rfl⟩
      · rintro y ⟨a,b,hab,ha,hb⟩
        have ha' : a=e v := by rw [← ha]; exact (e.apply_symm_apply a).symm
        subst a
        rw [← hb, hw.2 b hab]
        rfl
  rw [hh,tutte_induced]
  simp only [Set.subset_univ, true_implies,Set.ncard_univ,hc]
  constructor
  · intro h W
    simpa [H,barrier_image] using h (Sum.inl '' W)
  · intro h W
    by_cases hd : ∃ i : Fin d, Sum.inr i ∈ W
    · obtain ⟨i,hi⟩ := hd
      exact barrier_unit H hi (dummy_universal G d i) he (by rw [← hc, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ W))
    · let X : Set V := Sum.inl ⁻¹' W
      have hx : Sum.inl '' X = W := by
        ext z
        constructor
        · rintro ⟨v,hv,rfl⟩
          exact hv
        · intro hz
          cases z with
          | inl v => exact ⟨v,hz,rfl⟩
          | inr i => exact (hd ⟨i,hz⟩).elim
      rw [← hx]
      simpa [H,barrier_image] using h X

#print axioms barrier_image
#print axioms augment_tutte
end
end DummyBarrier
