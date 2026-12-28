/- SPDX-License-Identifier: MIT -/
import DummyBarrier
namespace DummyRestriction
open SimpleGraph DummyBarrier
noncomputable section
variable {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ}

def restrict (M : (augment G d).Subgraph) : G.Subgraph where
  verts := {v | ∃ w, M.Adj (Sum.inl v) (Sum.inl w)}
  Adj v w := M.Adj (Sum.inl v) (Sum.inl w)
  adj_sub h := M.adj_sub h
  edge_vert h := ⟨_,h⟩
  symm := ⟨fun _ _ h => h.symm⟩

omit [Finite V] in
theorem restrict_matching {M : (augment G d).Subgraph} (hM : M.IsMatching) :
    (restrict M).IsMatching := by
  rintro v ⟨w,hw⟩
  refine ⟨w,hw,?_⟩
  intro y hy
  exact Sum.inl.inj (hM.eq_of_adj_left hy hw)

omit [Finite V] in
theorem restrict_defect {M : (augment G d).Subgraph} (hM : M.IsPerfectMatching) :
    (restrict M).vertsᶜ.ncard ≤ d := by
  let U := (restrict M).vertsᶜ
  have h : ∀ v : U, ∃ i : Fin d, M.Adj (Sum.inl v.val) (Sum.inr i) := by
    intro v
    obtain ⟨z,hz⟩ := Subgraph.isPerfectMatching_iff.mp hM (Sum.inl v.val)
    cases z with
    | inl w => exact (v.prop ⟨w,hz.1⟩).elim
    | inr i => exact ⟨i,hz.1⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact Sum.inl.inj (hM.1.eq_of_adj_right (hf x) (he ▸ hf y))
  have hc := Nat.card_le_card_of_injective f hi
  simpa [U,Nat.card_coe_set_eq] using hc

#print axioms restrict_matching
#print axioms restrict_defect
end
end DummyRestriction
