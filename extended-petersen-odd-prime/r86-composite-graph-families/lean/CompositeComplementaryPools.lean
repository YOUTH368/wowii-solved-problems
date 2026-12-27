import Mathlib

namespace CompositeComplementaryPools

/-- Select r elements from each disjoint support-compatible pool, pair them
via an actual finite bijection, and remove exactly 2r elements from the
ambient finite set. The result applies to complementary double-prime
support pools, and also to matching remaining multitypes to units. -/
theorem complementary_pool_pairing {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M A B : Finset α) (support : α → Finset β) (r : ℕ)
    (hA : A ⊆ M) (hB : B ⊆ M) (hAB : Disjoint A B)
    (hcardA : r ≤ A.card) (hcardB : r ≤ B.card)
    (hsupport : ∀ a ∈ A, ∀ b ∈ B, Disjoint (support a) (support b)) :
    ∃ A' B' : Finset α,
      A' ⊆ A ∧ B' ⊆ B ∧ A'.card = r ∧ B'.card = r ∧
      Disjoint A' B' ∧
      (M \ (A' ∪ B')).card = M.card-2*r ∧
      (∃ e : A' ≃ B', ∀ a : A', Disjoint (support a.val) (support (e a).val)) := by
  classical
  obtain ⟨A', hAA', hcA⟩ := Finset.exists_subset_card_eq hcardA
  obtain ⟨B', hBB', hcB⟩ := Finset.exists_subset_card_eq hcardB
  have hdis : Disjoint A' B' := Finset.disjoint_left.mpr (fun _ ha hb =>
    Finset.disjoint_left.mp hAB (hAA' ha) (hBB' hb))
  have hsub : A' ∪ B' ⊆ M := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hb
    · exact hA (hAA' ha)
    · exact hB (hBB' hb)
  have hremove : (M \ (A'∪B')).card = M.card-2*r := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdis, hcA, hcB]
    omega
  let e : A' ≃ B' := Finset.equivOfCardEq (hcA.trans hcB.symm)
  refine ⟨A', B', hAA', hBB', hcA, hcB, hdis, hremove, e, ?_⟩
  intro a
  exact hsupport a.val (hAA' a.property) (e a).val (hBB' (e a).property)

#print axioms complementary_pool_pairing

end CompositeComplementaryPools
