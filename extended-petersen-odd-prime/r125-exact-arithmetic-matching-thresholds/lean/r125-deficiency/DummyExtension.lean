/- SPDX-License-Identifier: MIT -/
import DummyRestriction
import Mathlib.Data.Fintype.EquivFin
namespace DummyExtension
open SimpleGraph DummyBarrier
noncomputable section
variable {V : Type*} [Finite V]

theorem extend_matching (G : SimpleGraph V) (d : ℕ) (M : G.Subgraph)
    (hm : M.IsMatching) (hd : M.vertsᶜ.ncard ≤ d) (he : Even (Nat.card V+d)) :
    ∃ N : (augment G d).Subgraph, N.IsPerfectMatching := by
  classical
  let := Fintype.ofFinite V
  let U := M.vertsᶜ
  let := Fintype.ofFinite U
  have hc : Fintype.card U ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let L : Set (V ⊕ Fin d) := Sum.inl '' U
  let R : Set (V ⊕ Fin d) := Set.range (fun v : U => Sum.inr (f v))
  let Q : Set (V ⊕ Fin d) := Sum.inr '' (Set.range f)ᶜ
  let e : L ≃ R := (Equiv.Set.image Sum.inl U Sum.inl_injective).symm.trans
    (Equiv.ofInjective _ (Sum.inr_injective.comp f.injective))
  have hLR : Disjoint L R := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨v,hv,rfl⟩ ⟨u,hu⟩
    cases hu
  have hAdj : ∀ x : L, (augment G d).Adj x (e x) := by
    intro x
    obtain ⟨v,hv,hx⟩ := x.prop
    obtain ⟨u,hu⟩ := (e x).prop
    rw [← hx,← hu]
    trivial
  obtain ⟨P,hP,hPm⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hLR e hAdj
  have hU : U.ncard + M.verts.ncard = Nat.card V := by
    simpa [U,add_comm] using Set.ncard_add_ncard_compl M.verts
  let := Fintype.ofFinite M.verts
  have hMe : Even M.verts.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simpa only [Set.toFinset_card] using hm.even_card
  have hQ : Q.ncard + U.ncard = d := by
    rw [show Q.ncard = (Set.range f)ᶜ.ncard by exact Set.ncard_image_of_injective _ Sum.inr_injective]
    have hr : (Set.range f).ncard = U.ncard := by rw [Set.ncard_range_of_injective f.injective,Nat.card_coe_set_eq]
    rw [← hr,add_comm,Set.ncard_add_ncard_compl]
    simp
  have hQe : Even Q.ncard := by
    obtain ⟨a,ha⟩ := hMe
    obtain ⟨b,hb⟩ := he
    rw [Nat.even_iff]
    omega
  have hclique : (augment G d).IsClique Q := by
    rintro x ⟨i,hi,rfl⟩ y ⟨j,hj,rfl⟩ hne
    exact fun hij => hne (congrArg Sum.inr hij)
  obtain ⟨J,hJ,hJm⟩ := (hclique.even_iff_exists_isMatching (Set.toFinite Q)).mp hQe
  let A := M.map (leftHom G d)
  have hAm : A.IsMatching := hm.map _ Sum.inl_injective
  have hA : A.verts = Sum.inl '' M.verts := rfl
  have hAP : Disjoint A.support P.support := by
    rw [hAm.support_eq_verts,hPm.support_eq_verts,hA,hP]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ (⟨y,hy,hxy⟩ | ⟨y,hy⟩)
    · have heq := Sum.inl.inj hxy
      subst y
      exact hy hx
    · cases hy
  have hAPm := hAm.sup hPm hAP
  have hAPJ : Disjoint (A ⊔ P).support J.support := by
    rw [hAPm.support_eq_verts,hJm.support_eq_verts,Subgraph.verts_sup,hA,hP,hJ]
    apply Set.disjoint_left.mpr
    rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨u,rfl⟩) ⟨i,hi,hz⟩
    · cases hz
    · cases hz
    · have hh := Sum.inr.inj hz
      subst i
      exact hi ⟨u,rfl⟩
  refine ⟨(A ⊔ P) ⊔ J,hAPm.sup hJm hAPJ,?_⟩
  intro z
  rw [Subgraph.verts_sup,Subgraph.verts_sup,hA,hP,hJ]
  cases z with
  | inl v =>
    by_cases hv : v∈M.verts
    · exact Or.inl (Or.inl ⟨v,hv,rfl⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨v,hv,rfl⟩))
  | inr i =>
    by_cases hi : i∈Set.range f
    · obtain ⟨u,hu⟩ := hi
      exact Or.inl (Or.inr (Or.inr ⟨u,congrArg Sum.inr hu⟩))
    · exact Or.inr ⟨i,hi,rfl⟩

#print axioms extend_matching
end
end DummyExtension
