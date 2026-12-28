/- SPDX-License-Identifier: MIT -/
import DummyExtension
namespace Deficiency
open SimpleGraph DummyBarrier DummyRestriction DummyExtension TutteBarrier UniversalThreshold
noncomputable section

theorem bound_iff {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (he : Even (Nat.card V+d)) :
    (∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ d) ↔
      ∀ W : Set V, barrier G W ≤ Nat.card V+d := by
  rw [← augment_tutte G d he]
  constructor
  · rintro ⟨M,hm,hd⟩
    exact extend_matching G d M hm hd he
  · rintro ⟨M,hm⟩
    exact ⟨restrict M,restrict_matching hm.1,restrict_defect hm⟩

def induceIso {V : Type*} (G : SimpleGraph V) (X : Set V) (W : Set X) :
    (G.induce X).induce W ≃g G.induce (Subtype.val '' W) where
  toEquiv :=
    { toFun := fun w => ⟨w.val.val,⟨w.val,w.prop,rfl⟩⟩
      invFun := fun v => ⟨Classical.choose v.prop,(Classical.choose_spec v.prop).1⟩
      left_inv := by
        intro v
        apply Subtype.ext
        apply Subtype.ext
        exact (Classical.choose_spec (show v.val.val∈Subtype.val '' W from ⟨v.val,v.prop,rfl⟩)).2
      right_inv := by intro v; ext; exact (Classical.choose_spec v.prop).2 }
  map_rel_iff' := by rfl

theorem barrier_induce {V : Type*} [Finite V] (G : SimpleGraph V)
    (X : Set V) (W : Set X) :
    barrier (G.induce X) W = barrier G (Subtype.val '' W) := by
  unfold barrier
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,odd_iso (induceIso G X W)]

theorem induced_bound_iff {V : Type*} [Finite V] (G : SimpleGraph V) (X : Set V)
    (d : ℕ) (he : Even (X.ncard+d)) :
    (∃ M : (G.induce X).Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ d) ↔
      ∀ W⊆X, barrier G W ≤ X.ncard+d := by
  rw [bound_iff (G.induce X) d (by simpa only [Nat.card_coe_set_eq] using he)]
  simp only [Nat.card_coe_set_eq]
  constructor
  · intro h W hW
    let Y : Set X := {x | x.val∈W}
    have hy : Subtype.val '' Y = W := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv
      · intro hz
        exact ⟨⟨z,hW hz⟩,hz,rfl⟩
    have hh := h Y
    rwa [barrier_induce,hy] at hh
  · intro h W
    rw [barrier_induce]
    exact h _ (by rintro _ ⟨v,hv,rfl⟩; exact v.prop)

theorem defect_even_add {V : Type*} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : Even (Nat.card V+M.vertsᶜ.ncard) := by
  classical
  let := Fintype.ofFinite M.verts
  have hh : Even M.verts.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    simpa only [Set.toFinset_card] using hM.even_card
  have hc := Set.ncard_add_ncard_compl M.verts
  obtain ⟨a,ha⟩ := hh
  rw [Nat.even_iff]
  omega

/-- The worst minimum deficiency for induced K-vertex subgraphs is exactly
D-K (truncated), expressed by attainment and a uniform matching bound. -/
theorem worst_deficiency {V : Type*} [Finite V] (G : SimpleGraph V)
    (B : Set V) (D K : ℕ) (hunit : ∀ x∉B,G.IsUniversal x)
    (hupper : ∀ W⊆B, barrier G W≤D) (hatt : ∃ W⊆B,barrier G W=D)
    (hK : Even K) (hBK : B.ncard<K) (hKV : K≤Nat.card V) :
    (∀ X : Set V, X.ncard=K →
      ∃ M : (G.induce X).Subgraph,M.IsMatching ∧ M.vertsᶜ.ncard ≤ D-K) ∧
    (∃ X : Set V, X.ncard=K ∧
      ∀ M : (G.induce X).Subgraph,M.IsMatching → D-K ≤ M.vertsᶜ.ncard) := by
  obtain ⟨W,hW,hwD⟩ := hatt
  have hD : Even D := hwD ▸ barrier_even G W
  have he : Even (K+(D-K)) := by
    obtain ⟨a,ha⟩ := hK
    obtain ⟨b,hb⟩ := hD
    rw [Nat.even_iff]
    omega
  constructor
  · intro X hX
    apply (induced_bound_iff G X (D-K) (hX ▸ he)).mpr
    intro Y hY
    rw [hX]
    by_cases hYB : Y⊆B
    · exact (hupper Y hYB).trans (by omega)
    · obtain ⟨u,hu,hub⟩ := Set.not_subset.mp hYB
      exact (barrier_unit G hu (hunit u hub) hK (hX ▸ Set.ncard_le_ncard hY)).trans (by omega)
  · have hWK : W.ncard≤K := (Set.ncard_le_ncard hW).trans (by omega)
    obtain ⟨X,hWX,_,hX⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ W) hWK (by simpa using hKV)
    refine ⟨X,hX,?_⟩
    intro M hm
    have hh : Even (X.ncard+M.vertsᶜ.ncard) := by
      simpa only [Nat.card_coe_set_eq] using defect_even_add hm
    have hbar := (induced_bound_iff G X M.vertsᶜ.ncard hh).mp ⟨M,hm,le_rfl⟩ W hWX
    omega

#print axioms bound_iff
#print axioms induced_bound_iff
#print axioms defect_even_add
#print axioms worst_deficiency
end
end Deficiency
