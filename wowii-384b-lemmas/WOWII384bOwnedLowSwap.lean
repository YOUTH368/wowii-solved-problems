import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace Wowii384bLowSwap

variable {V : Type*} [DecidableEq V]

/-- Every vertex outside the retained set has two distinct retained neighbors. -/
def TwoSupport (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∉ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

/-- Retain each selected formerly omitted center, and omit its owned lows.
Ownership says that no other formerly omitted vertex needs such a low.
Every owned low keeps a second neighbor outside all the lows being omitted.
Neither global graph connectivity nor assumptions on edges between centers are needed. -/
theorem simultaneous_owned_low_swap (G : SimpleGraph V) (S X : Finset V)
    (L : V → Finset V)
    (hS : TwoSupport G S)
    (hX : ∀ x ∈ X, x ∉ S)
    (hL : ∀ x ∈ X, L x ⊆ S)
    (hcard : ∀ x ∈ X, 2 ≤ (L x).card)
    (hadj : ∀ x ∈ X, ∀ y ∈ L x, G.Adj y x)
    (howner : ∀ x ∈ X, ∀ y ∈ L x, ∀ z ∉ S, G.Adj z y → z = x)
    (hother : ∀ x ∈ X, ∀ y ∈ L x, ∃ z ∈ S, z ∉ X.biUnion L ∧ G.Adj y z) :
    let S' := (S \ X.biUnion L) ∪ X
    TwoSupport G S' ∧ S'.card + X.card ≤ S.card := by
  let T := X.biUnion L
  let S' := (S \ T) ∪ X
  change TwoSupport G S' ∧ S'.card + X.card ≤ S.card
  have hTS : T ⊆ S := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
    exact hL x hx hyx
  have hdisj : (X : Set V).PairwiseDisjoint L := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hzx hzy
    exact hxy (howner x hx z hzx y (hX y hy) (hadj y hy z hzy).symm).symm
  refine ⟨?_, ?_⟩
  · intro v hv
    have hvX : v ∉ X := fun h => hv (Finset.mem_union.mpr (.inr h))
    by_cases hvS : v ∈ S
    · have hvT : v ∈ T := by
        by_contra hn
        exact hv (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hvS, hn⟩)))
      obtain ⟨x, hx, hvL⟩ := Finset.mem_biUnion.mp hvT
      obtain ⟨z, hzS, hzT, hvz⟩ := hother x hx v hvL
      exact ⟨x, Finset.mem_union.mpr (.inr hx),
        z, Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hzS, hzT⟩)),
        fun e => hX x hx (e.symm ▸ hzS), hadj x hx v hvL, hvz⟩
    · obtain ⟨a, haS, b, hbS, hab, hva, hvb⟩ := hS v hvS
      have hstay (w : V) (hwS : w ∈ S) (hvw : G.Adj v w) : w ∈ S' := by
        apply Finset.mem_union.mpr
        left
        refine Finset.mem_sdiff.mpr ⟨hwS, ?_⟩
        intro hwT
        obtain ⟨x, hx, hwx⟩ := Finset.mem_biUnion.mp hwT
        exact hvX ((howner x hx w hwx v hvS hvw).symm ▸ hx)
      exact ⟨a, hstay a haS hva, b, hstay b hbS hvb, hab, hva, hvb⟩
  · have hTsum : T.card = ∑ x ∈ X, (L x).card := Finset.card_biUnion hdisj
    have hTlarge : 2 * X.card ≤ T.card := by
      rw [hTsum]
      calc
        2 * X.card = ∑ _x ∈ X, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum hcard
    have hSX : Disjoint (S \ T) X := by
      apply Finset.disjoint_left.mpr
      intro x hxs hxx
      exact hX x hxx (Finset.mem_sdiff.mp hxs).1
    have hSD : (S \ T).card + T.card = S.card :=
      Finset.card_sdiff_add_card_eq_card hTS
    change ((S \ T) ∪ X).card + X.card ≤ S.card
    rw [Finset.card_union_of_disjoint hSX]
    omega

end Wowii384bLowSwap

#print axioms Wowii384bLowSwap.simultaneous_owned_low_swap
