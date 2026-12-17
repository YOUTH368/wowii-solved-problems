import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Wowii393c

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section
def neighbors (X : Finset V) : Finset V :=
  univ.filter fun v => ∃ w ∈ X, G.Adj v w

def leaves : Finset V := univ.filter fun v => G.degree v = 1

def oneIn (X : Finset V) : Finset V :=
  univ.filter fun v => (X.filter fun w => G.Adj v w).card = 1

def twoDominates (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ 2 ≤ (D.filter fun w => G.Adj v w).card

def witness : Finset V :=
  ((univ \ neighbors G (neighbors G (leaves G))) ∪ neighbors G (leaves G)) ∪
    oneIn G (leaves G ∪ neighbors G (leaves G))

theorem leaf_mem_oneIn {v : V} (hv : v ∈ leaves G) :
    v ∈ oneIn G (leaves G ∪ neighbors G (leaves G)) := by
  classical
  have hvd : G.degree v = 1 := (mem_filter.mp hv).2
  have eq : (leaves G ∪ neighbors G (leaves G)).filter (fun w => G.Adj v w) =
      G.neighborFinset v := by
    ext w
    rw [mem_filter, G.mem_neighborFinset v w]
    constructor
    · exact And.right
    · intro h
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _, v, hv, h.symm⟩), h⟩
  exact mem_filter.mpr ⟨mem_univ _, by rwa [eq, G.card_neighborFinset_eq_degree]⟩

theorem witness_twoDominates : twoDominates G (witness G) := by
  classical
  let P := leaves G
  let S := neighbors G P
  let B := P ∪ S
  have hs : S ⊆ witness G := by
    intro w hw
    exact mem_union_left _ (mem_union_right _ hw)
  have hb : B ⊆ witness G := by
    intro w hw
    rcases mem_union.mp hw with hp | h
    · exact mem_union_right _ (leaf_mem_oneIn G hp)
    · exact hs h
  intro v
  by_cases hv : v ∈ witness G
  · exact Or.inl hv
  right
  have hn : v ∈ neighbors G S := by
    by_contra h
    exact hv (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)))
  obtain ⟨w, hw, ha⟩ := (mem_filter.mp hn).2
  have hp : 0 < (B.filter fun u => G.Adj v u).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_union_right _ hw, ha⟩⟩
  have ho : (B.filter fun u => G.Adj v u).card ≠ 1 := by
    intro h
    exact hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hsub : B.filter (fun u => G.Adj v u) ⊆ (witness G).filter (fun u => G.Adj v u) := by
    intro u hu
    exact mem_filter.mpr ⟨hb (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
  have hh := card_le_card hsub
  omega

/-- WOWII #393c, stated with an explicit two-dominating witness. -/
theorem conjecture393c :
    ∃ D : Finset V, twoDominates G D ∧
      D.card ≤ (univ \ neighbors G (neighbors G (leaves G))).card +
        (neighbors G (leaves G)).card +
        (oneIn G (leaves G ∪ neighbors G (leaves G))).card := by
  classical
  refine ⟨witness G, witness_twoDominates G, ?_⟩
  let A := (univ : Finset V) \ neighbors G (neighbors G (leaves G))
  let S := neighbors G (leaves G)
  let C := oneIn G (leaves G ∪ S)
  change ((A ∪ S) ∪ C).card ≤ A.card + S.card + C.card
  have h1 := card_union_le A S
  have h2 := card_union_le (A ∪ S) C
  omega

#print axioms conjecture393c
end
end Wowii393c
