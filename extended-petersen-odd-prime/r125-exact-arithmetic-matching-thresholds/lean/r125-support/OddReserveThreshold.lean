/- SPDX-License-Identifier: MIT -/
import UniversalThreshold
namespace OddReserveThreshold
open SimpleGraph TutteBarrier UniversalThreshold
noncomputable section

theorem universal_odd {V : Type*} [Finite V] (G : SimpleGraph V)
    (B : Set V) (D K : ℕ) (hunit : ∀ x∉B,G.IsUniversal x)
    {x : V} (hx : x∈B) (hisol : ∀ y∈B,¬G.Adj x y)
    (hupper : ∀ W⊆B,barrier G W≤D) (hatt : ∃ W⊆B,barrier G W=D)
    (hK : Odd K) (hKN : K≤Nat.card V) :
    (∀ X : Set V, X.ncard=K →
      ∃ u∈X, u∉B ∧ ∃ M : (G.induce (X\{u})).Subgraph, M.IsPerfectMatching)
        ↔ D≤K-1 := by
  have hDB : B.ncard < D := (full_nonunit_barrier G B hx hisol).trans_le (hupper B (by rfl))
  constructor
  · intro h
    by_cases hh : K≤B.ncard
    · obtain ⟨X,hXB,hX⟩ := Set.exists_subset_card_eq hh
      obtain ⟨u,hu,hub,_⟩ := h X hX
      exact False.elim (hub (hXB hu))
    · obtain ⟨W,hW,hD⟩ := hatt
      have hwc : W.ncard≤K := (Set.ncard_le_ncard hW).trans (by omega)
      obtain ⟨X,hWX,_,hX⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ W) hwc (by simpa using hKN)
      obtain ⟨u,hu,hub,M,hM⟩ := h X hX
      have hs : W⊆X\{u} := by
        intro w hw
        exact ⟨hWX hw,fun he => hub (by
          have he' : w=u := he
          exact he' ▸ hW hw)⟩
      have hb := (tutte_induced G (X\{u})).mp ⟨M,hM⟩ W hs
      have hc : (X\{u}).ncard=K-1 := by
        rw [Set.ncard_sdiff_singleton_of_mem hu,hX]
      omega
  · intro h X hX
    have hsub : ¬X⊆B := fun h => by have := Set.ncard_le_ncard h; omega
    obtain ⟨u,hu,hub⟩ := Set.not_subset.mp hsub
    refine ⟨u,hu,hub,?_⟩
    have hE : Even (K-1) := by
      obtain ⟨a,ha⟩ := hK
      exact ⟨a,by omega⟩
    have hEven := (universal_even G B D (K-1) hunit hx hisol hupper hatt hE
      (by omega) (by omega)).mpr h
    apply hEven
    rw [Set.ncard_sdiff_singleton_of_mem hu,hX]

#print axioms universal_odd
end
end OddReserveThreshold
