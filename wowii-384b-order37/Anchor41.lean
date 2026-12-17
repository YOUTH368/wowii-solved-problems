import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
/- SPDX-License-Identifier: MIT -/

open Finset SimpleGraph
namespace Wowii384b.Kernel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Retain precisely the edges lying in a triangle. -/
def triangleKernel (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ s : Finset V, G.IsNClique 3 s ∧ u ∈ s ∧ v ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨s, hs, hu, hv⟩ := h.2
    exact ⟨s, hs, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem triangleKernel_le (G : SimpleGraph V) : triangleKernel G ≤ G :=
  SimpleGraph.le_iff_adj.mpr (fun _ _ h => h.1)

omit [Fintype V] [DecidableEq V] in
theorem triangle_iff_of_sandwich {G H : SimpleGraph V}
    (hL : triangleKernel G ≤ H) (hU : H ≤ G) (s : Finset V) :
    H.IsNClique 3 s ↔ G.IsNClique 3 s := by
  constructor
  · exact IsNClique.mono hU
  · intro hs
    exact ⟨fun u hu v hv huv => hL ⟨hs.isClique hu hv huv, ⟨s, hs, hu, hv⟩⟩,
      hs.card_eq⟩

/-- Number of unordered triangles incident to a vertex. -/
noncomputable def triangleCount (G : SimpleGraph V) (v : V) : ℕ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  ((G.cliqueFinset 3).filter (v ∈ ·)).card

noncomputable def countSet (G : SimpleGraph V) : Finset ℕ :=
  univ.image (triangleCount G)

theorem triangleCount_eq_of_sandwich {G H : SimpleGraph V}
    (hL : triangleKernel G ≤ H) (hU : H ≤ G) (v : V) :
    triangleCount H v = triangleCount G v := by
  classical
  unfold triangleCount
  congr 1
  ext s
  simp only [mem_filter, mem_cliqueFinset_iff, triangle_iff_of_sandwich hL hU]

theorem countSet_eq_of_sandwich {G H : SimpleGraph V}
    (hL : triangleKernel G ≤ H) (hU : H ≤ G) :
    countSet H = countSet G := by
  unfold countSet
  exact image_congr fun v _ => triangleCount_eq_of_sandwich hL hU v

/-- Every omitted vertex still has two distinct neighbors outside the omitted set. -/
def CanOmit (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ a b : V, a ∉ S ∧ b ∉ S ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj v b

omit [Fintype V] [DecidableEq V] in
theorem CanOmit.mono {G H : SimpleGraph V} {S : Finset V}
    (hS : CanOmit G S) (hGH : G ≤ H) : CanOmit H S := by
  intro v hv
  obtain ⟨a,b,ha,hb,hab,hva,hvb⟩ := hS v hv
  exact ⟨a,b,ha,hb,hab,hGH hva,hGH hvb⟩

theorem canOmit_compl_iff (G : SimpleGraph V) (S : Finset V) :
    CanOmit G S ↔ ∀ v ∉ Sᶜ, ∃ a b : V, a ∈ Sᶜ ∧ b ∈ Sᶜ ∧
      a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  simp only [mem_compl, not_not, CanOmit]

theorem target_arithmetic (n t k : ℕ) (hk : k ≤ n) (ht : t ≤ n) :
    (t + 1) / 2 ≤ k ↔ n-k ≤ (2*n-t)/2 := by omega

section Components

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (G : SimpleGraph V) (tag : V → I)

local notation "Fiber" i => {v : V // tag v = i}

noncomputable def liftOmission (i : I) (S : Finset (Fiber i)) : Finset V :=
  S.map (Function.Embedding.subtype (fun v : V => tag v = i))

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem mem_liftOmission {i : I} {S : Finset (Fiber i)} {v : V} :
    v ∈ liftOmission tag i S ↔ ∃ h : tag v = i, (⟨v,h⟩ : Fiber i) ∈ S := by
  unfold liftOmission
  rw [mem_map]
  constructor
  · rintro ⟨⟨w,hw⟩, ha, h⟩
    change w = v at h
    subst w
    exact ⟨hw, ha⟩
  · rintro ⟨hv, h⟩
    exact ⟨⟨v,hv⟩,h,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem canOmit_combineFibers
    (S : ∀ i : I, Finset (Fiber i))
    (hS : ∀ i : I,
      CanOmit (G.induce {v : V | tag v = i}) (S i)) :
    ∃ T : Finset V, CanOmit G T ∧ T.card = ∑ i : I, (S i).card := by
  classical
  let A := fun i : I => liftOmission tag i (S i)
  let T : Finset V := Finset.univ.biUnion A
  have hm (v : V) : v ∈ T ↔ (⟨v,rfl⟩ : Fiber (tag v)) ∈ S (tag v) := by
    simp only [T, mem_biUnion, mem_univ, true_and, A, mem_liftOmission]
    constructor
    · rintro ⟨i, e, h⟩
      subst i
      exact h
    · exact fun h => ⟨tag v, rfl, h⟩
  refine ⟨T, ?_, ?_⟩
  · intro v hv
    obtain ⟨a,b,ha,hb,hab,hva,hvb⟩ := hS (tag v) ⟨v,rfl⟩ ((hm v).1 hv)
    have hnot {i : I} (w : Fiber i) (hw : w ∉ S i) : w.val ∉ T := by
      rcases w with ⟨w,h⟩
      subst i
      exact fun hwT => hw ((hm w).1 hwT)
    exact ⟨a.val,b.val,hnot a ha,hnot b hb,
      fun e => hab (Subtype.ext e),hva,hvb⟩
  · have hp : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint A := by
      intro i hi j hj hij
      refine Finset.disjoint_left.mpr ?_
      intro v hvi hvj
      obtain ⟨e,_⟩ := (mem_liftOmission tag).mp hvi
      obtain ⟨f,_⟩ := (mem_liftOmission tag).mp hvj
      exact hij (e.symm.trans f)
    change (Finset.univ.biUnion A).card = _
    rw [Finset.card_biUnion hp]
    simp [A, liftOmission]

omit [Fintype I] [DecidableEq I] in
theorem halfUp_sum_le (s : Finset I) (a : I → ℕ) :
    ((∑ i ∈ s, a i) + 1) / 2 ≤ ∑ i ∈ s, (a i + 1) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    omega

end Components

section InducedCounts

/-- Inducing on a set containing every triangle through a vertex preserves
its number of incident triangles. -/
theorem triangleCount_induce_eq (G : SimpleGraph V)
    (S : Set V) [Fintype S] (v : S)
    (hS : ∀ t : Finset V, G.IsNClique 3 t → v.val ∈ t → ∀ w ∈ t, w ∈ S) :
    triangleCount (G.induce S) v = triangleCount G v.val := by
  classical
  unfold triangleCount
  let f : S ↪ V := Function.Embedding.subtype _
  apply Finset.card_nbij (fun t => t.map f)
  · intro t ht
    simp only [Finset.mem_coe, mem_filter, mem_cliqueFinset_iff] at ht ⊢
    exact ⟨(isNClique_induce_iff S t 3).1 ht.1, mem_map_of_mem f ht.2⟩
  · intro s hs t ht e
    exact Finset.map_injective f e
  · intro t ht
    simp only [Finset.mem_coe, mem_filter, mem_cliqueFinset_iff] at ht
    have he : (t.subtype (· ∈ S)).map f = t := subtype_map_of_mem (hS t ht.1 ht.2)
    refine ⟨t.subtype (· ∈ S), ?_, he⟩
    simp only [Finset.mem_coe, mem_filter, mem_cliqueFinset_iff]
    refine ⟨(isNClique_induce_iff S _ 3).2 (he.symm ▸ ht.1), ?_⟩
    exact Finset.mem_subtype.2 ht.2

theorem triangleCount_pos_iff (G : SimpleGraph V) (v : V) :
    0 < triangleCount G v ↔ ∃ t : Finset V, G.IsNClique 3 t ∧ v ∈ t := by
  classical
  unfold triangleCount
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, mem_cliqueFinset_iff]

end InducedCounts

section ComponentReduction

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Transfer every global triangle count to a fiber, and combine that
fiber's two-domination witness with the witnesses of the other fibers. -/
theorem omission_of_fiber_witnesses
    (G : SimpleGraph V) (tag : V → I)
    (htags : ∀ u v : V, G.Adj u v → tag u = tag v)
    (hwitness : ∀ i : I, ∃ S : Finset {v : V // tag v = i},
      CanOmit (G.induce {v : V | tag v = i}) S ∧
      ((countSet (G.induce {v : V | tag v = i})).card + 1) / 2 ≤ S.card) :
    ∃ S : Finset V, CanOmit G S ∧ ((countSet G).card + 1) / 2 ≤ S.card := by
  classical
  choose S hCan hCard using hwitness
  obtain ⟨T, hT, hTc⟩ := canOmit_combineFibers G tag S hCan
  let A : I → Finset ℕ := fun i => countSet (G.induce {v : V | tag v = i})
  have hsub : countSet G ⊆ Finset.univ.biUnion A := by
    intro k hk
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_biUnion.mpr ⟨tag v, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨v,rfl⟩, Finset.mem_univ _, ?_⟩
    apply triangleCount_induce_eq G {w : V | tag w = tag v} ⟨v,rfl⟩
    intro t ht hv w hw
    by_cases h : w = v
    · simp [h]
    · exact htags w v (ht.isClique hw hv h)
  have hsum : (countSet G).card ≤ ∑ i : I, (A i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine ⟨T, hT, ?_⟩
  rw [hTc]
  have hceil := halfUp_sum_le (Finset.univ : Finset I) (fun i => (A i).card)
  have hcards : (∑ i : I, ((A i).card + 1) / 2) ≤ ∑ i : I, (S i).card :=
    Finset.sum_le_sum fun i _ => hCard i
  exact ((by omega : ((countSet G).card+1)/2 ≤ ((∑ i : I, (A i).card)+1)/2).trans hceil).trans hcards

end ComponentReduction

section ReducedCounts

/-- Restriction to a vertex set containing all positive-count vertices and at
least one representative of count zero, when it occurs, preserves the global
set of incidence counts, even after discarding nontriangle edges. -/
theorem countSet_induce_eq_of_keptCounts
    {G H : SimpleGraph V}
    (hL : triangleKernel G ≤ H) (hU : H ≤ G) (S : Set V) [Fintype S]
    (hpos : ∀ v : V, 0 < triangleCount G v → v ∈ S)
    (hzero : (∃ v, triangleCount G v = 0) → ∃ v : S, triangleCount G v.val = 0) :
    countSet (H.induce S) = countSet G := by
  classical
  have he (v : S) : triangleCount (H.induce S) v = triangleCount G v.val := by
    rw [← triangleCount_eq_of_sandwich hL hU v.val]
    apply triangleCount_induce_eq H S v
    intro t ht _ w hw
    exact hpos w ((triangleCount_pos_iff G w).2 ⟨t, (triangle_iff_of_sandwich hL hU t).1 ht, hw⟩)
  ext k
  simp only [countSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,(he v).symm⟩
  · rintro ⟨v,rfl⟩
    by_cases hv : triangleCount G v = 0
    · obtain ⟨w,hw⟩ := hzero ⟨v,hv⟩
      exact ⟨w,(he w).trans (hw.trans hv.symm)⟩
    · let w : S := ⟨v,hpos v (Nat.pos_of_ne_zero hv)⟩
      exact ⟨w,he w⟩

end ReducedCounts

section Leaf

theorem exists_crossing_zero_positive {G : SimpleGraph V} (hc : G.Connected)
    (hzero : ∃ v, triangleCount G v = 0) (hpos : ∃ v, 0 < triangleCount G v) :
    ∃ z w : V, triangleCount G z = 0 ∧ 0 < triangleCount G w ∧ G.Adj z w := by
  obtain ⟨v,hv⟩ := hzero
  obtain ⟨w,hw⟩ := hpos
  obtain ⟨p⟩ := hc v w
  have aux {a b : V} (q : G.Walk a b) :
      triangleCount G a = 0 → 0 < triangleCount G b →
      ∃ z x : V, triangleCount G z = 0 ∧ 0 < triangleCount G x ∧ G.Adj z x := by
    induction q with
    | nil =>
      intro e h
      omega
    | @cons a t b e q ih =>
      intro ha hb
      by_cases ht : triangleCount G t = 0
      · exact ih ht hb
      · exact ⟨a,t,ha,Nat.pos_of_ne_zero ht,e⟩
  exact aux p hv hw

theorem no_kernel_adj_of_zero {G : SimpleGraph V} {z : V}
    (hz : triangleCount G z = 0) (v : V) :
    ¬ (triangleKernel G).Adj z v := by
  intro h
  obtain ⟨s,hs,hzs,_⟩ := h.2
  have hpos := (triangleCount_pos_iff G z).2 ⟨s,hs,hzs⟩
  omega

omit [Fintype V] [DecidableEq V] in
theorem addLeaf_sandwich {G : SimpleGraph V} {z w : V} (h : G.Adj z w) :
    triangleKernel G ≤ triangleKernel G ⊔ SimpleGraph.edge z w ∧
      triangleKernel G ⊔ SimpleGraph.edge z w ≤ G :=
  ⟨le_sup_left, sup_le (triangleKernel_le G) ((SimpleGraph.edge_le_iff G).2 (Or.inr h))⟩

theorem only_leaf_neighbor {G : SimpleGraph V} {z w : V}
    (hz : triangleCount G z = 0) (h : G.Adj z w) (v : V) :
    (triangleKernel G ⊔ SimpleGraph.edge z w).Adj z v ↔ v = w := by
  rw [SimpleGraph.sup_adj, or_iff_right (no_kernel_adj_of_zero hz v),
    SimpleGraph.edge_adj]
  constructor
  · rintro ⟨⟨_, e⟩ | ⟨e, _⟩, _⟩
    · exact e
    · exact (h.ne e).elim
  · rintro rfl
    simp [h.ne]

end Leaf

omit [Fintype V] [DecidableEq V] in
/-- An omission witness in an induced subgraph lifts without losing any
vertices, as long as its edges are available in the original graph. -/
theorem canOmit_lift_induced {G H : SimpleGraph V} (hHG : H ≤ G)
    (Q : Set V) (S : Finset Q) (hS : CanOmit (H.induce Q) S) :
    ∃ T : Finset V, CanOmit G T ∧ T.card = S.card := by
  classical
  let f : Q ↪ V := Function.Embedding.subtype _
  refine ⟨S.map f, ?_, Finset.card_map f⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := hS w hw
  have localNot (x : Q) (hx : x ∉ S) : f x ∉ S.map f := by
    intro h
    obtain ⟨y,hy,e⟩ := Finset.mem_map.mp h
    exact hx ((f.injective e) ▸ hy)
  exact ⟨f a,f b,localNot a ha,localNot b hb,fun e => hab (f.injective e),
    hHG hwa,hHG hwb⟩

/-- A reduced induced graph with the same distinct triangle counts must
remain a counterexample if the original graph was one. -/
theorem failure_induce_of_keptCounts {G H : SimpleGraph V}
    (hL : triangleKernel G ≤ H) (hU : H ≤ G) (Q : Set V) [Fintype Q]
    (hpos : ∀ v : V, 0 < triangleCount G v → v ∈ Q)
    (hzero : (∃ v, triangleCount G v = 0) → ∃ v : Q, triangleCount G v.val = 0)
    (hnot : ¬ ∃ S : Finset V, CanOmit G S ∧ ((countSet G).card + 1) / 2 ≤ S.card) :
    ¬ ∃ S : Finset Q, CanOmit (H.induce Q) S ∧
      ((countSet (H.induce Q)).card + 1) / 2 ≤ S.card := by
  rintro ⟨S,hS,hCard⟩
  obtain ⟨T,hT,hEq⟩ := canOmit_lift_induced hU Q S hS
  apply hnot
  refine ⟨T,hT,?_⟩
  rw [countSet_induce_eq_of_keptCounts hL hU Q hpos hzero] at hCard
  exact hEq.symm ▸ hCard

/-- If a graph fails the omission inequality, some connected component also
fails it for its own exact triangle counts. -/
theorem failure_some_component
    (G : SimpleGraph V)
    (hnot : ¬ ∃ S : Finset V, CanOmit G S ∧ ((countSet G).card + 1) / 2 ≤ S.card) :
    letI : DecidableEq G.ConnectedComponent := Classical.decEq _
    ∃ i : G.ConnectedComponent,
      ¬ ∃ S : Finset {v : V // G.connectedComponentMk v = i},
        CanOmit (G.induce {v : V | G.connectedComponentMk v = i}) S ∧
        ((countSet (G.induce {v : V | G.connectedComponentMk v = i})).card + 1) / 2 ≤ S.card := by
  classical
  let cF : Fintype G.ConnectedComponent := Fintype.ofFinite _
  by_contra hn
  apply hnot
  apply @omission_of_fiber_witnesses V _ _ G.ConnectedComponent cF (Classical.decEq _) G
    G.connectedComponentMk (fun _ _ e => ConnectedComponent.connectedComponentMk_eq_of_adj e)
  intro i
  by_contra hi
  exact hn ⟨i,hi⟩

section DeleteZero

/-- Deleting the sole zero-triangle vertex preserves every other vertex's
triangle count, and removes exactly the value zero from the set of counts. -/
theorem countSet_delete_sole_zero (G : SimpleGraph V) (z : V)
    (hz : triangleCount G z = 0)
    (huniq : ∀ v : V, triangleCount G v = 0 → v = z) :
    countSet (G.induce {v : V | v ≠ z}) = (countSet G).erase 0 := by
  classical
  let S : Set V := {v | v ≠ z}
  have hlocal (v : S) : triangleCount (G.induce S) v = triangleCount G v.val := by
    apply triangleCount_induce_eq
    intro t ht hv x hx hxz
    subst x
    have hp := (triangleCount_pos_iff G z).2 ⟨t,ht,hx⟩
    omega
  change countSet (G.induce S) = (countSet G).erase 0
  ext k
  simp only [countSet, mem_image, mem_erase, mem_univ, true_and]
  constructor
  · rintro ⟨v,rfl⟩
    rw [hlocal]
    exact ⟨fun h => v.prop (huniq v.val h), v.val, rfl⟩
  · rintro ⟨h, v, rfl⟩
    have hv : v ≠ z := fun he => h (he.symm ▸ hz)
    exact ⟨⟨v,hv⟩, hlocal ⟨v,hv⟩⟩

theorem ceil_half_delete_sole_zero_even (G : SimpleGraph V) (z : V)
    (hz : triangleCount G z = 0)
    (huniq : ∀ v : V, triangleCount G v = 0 → v = z)
    (heven : Even (countSet G).card) :
    ((countSet (G.induce {v : V | v ≠ z})).card+1)/2 = ((countSet G).card+1)/2 := by
  classical
  have hmem : 0 ∈ countSet G := mem_image.mpr ⟨z,mem_univ _,hz⟩
  rw [countSet_delete_sole_zero G z hz huniq, card_erase_of_mem hmem]
  have ht := Finset.card_pos.mpr ⟨0,hmem⟩
  obtain ⟨k,hk⟩ := heven
  omega

end DeleteZero

section Pruning

/-- Explicit pruning of a counterexample with a triangle. The new graph is
the triangle kernel with at most one extra edge, and the induced vertex set
keeps all positive triangle counts and at most one zero representative.
Connectedness of the whole induced graph is not asserted here. -/
theorem exists_pruned_failure (G : SimpleGraph V) (hc : G.Connected)
    (hpos : ∃ v : V, 0 < triangleCount G v)
    (hnot : ¬ ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card) :
    ∃ (H : SimpleGraph V) (S : Finset V),
      H ≤ G ∧ triangleKernel G ≤ H ∧
      (∀ v : V, 0 < triangleCount G v → v ∈ S) ∧
      ((H = triangleKernel G ∧ ∀ v ∈ S, 0 < triangleCount G v) ∨
        ∃ z ∈ S, ∃ w ∈ S, triangleCount G z = 0 ∧ 0 < triangleCount G w ∧
          G.Adj z w ∧ H = triangleKernel G ⊔ SimpleGraph.edge z w ∧
          (∀ v ∈ S, triangleCount G v = 0 → v = z)) ∧
      countSet (H.induce (S : Set V)) = countSet G ∧
      (¬ ∃ T : Finset (S : Set V), CanOmit (H.induce (S : Set V)) T ∧
        ((countSet (H.induce (S : Set V))).card+1)/2 ≤ T.card) := by
  classical
  let P : Finset V := univ.filter (fun v => 0 < triangleCount G v)
  have hp (v : V) : v ∈ P ↔ 0 < triangleCount G v := by simp [P]
  by_cases hzero : ∃ z : V, triangleCount G z = 0
  · obtain ⟨z,w,hz,hw,he⟩ := exists_crossing_zero_positive hc hzero hpos
    let H := triangleKernel G ⊔ SimpleGraph.edge z w
    let S := insert z P
    have hL : triangleKernel G ≤ H := (addLeaf_sandwich he).1
    have hU : H ≤ G := (addLeaf_sandwich he).2
    have hS (v : V) (hv : 0 < triangleCount G v) : v ∈ S :=
      Finset.mem_insert_of_mem ((hp v).2 hv)
    have hm : (∃ v, triangleCount G v = 0) →
        ∃ v : (S : Set V), triangleCount G v.val = 0 :=
      fun _ => ⟨⟨z, Finset.mem_insert_self _ _⟩, hz⟩
    refine ⟨H,S,hU,hL,hS,Or.inr ⟨z,Finset.mem_insert_self _ _,w,hS w hw,hz,hw,he,rfl,?_⟩,?_,?_⟩
    · intro v hv hv0
      rcases Finset.mem_insert.mp hv with h | h
      · exact h
      · exact ((hp v).1 h).ne' hv0 |>.elim
    · exact countSet_induce_eq_of_keptCounts hL hU (S : Set V) hS hm
    · exact failure_induce_of_keptCounts hL hU (S : Set V) hS hm hnot
  · have hL : triangleKernel G ≤ triangleKernel G := le_rfl
    have hU := triangleKernel_le G
    have hm : (∃ v, triangleCount G v = 0) →
        ∃ v : (P : Set V), triangleCount G v.val = 0 :=
      fun h => (hzero h).elim
    exact ⟨triangleKernel G,P,hU,hL,fun v => (hp v).2,
      Or.inl ⟨rfl, fun v => (hp v).1⟩,
      countSet_induce_eq_of_keptCounts hL hU (P : Set V) (fun v => (hp v).2) hm,
      failure_induce_of_keptCounts hL hU (P : Set V) (fun v => (hp v).2) hm hnot⟩

end Pruning

section DegreeAndComponent

theorem connected_two_neighbors (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 < Fintype.card V) :
    ∃ v a b : V, G.Adj v a ∧ G.Adj v b ∧ a ≠ b := by
  classical
  by_contra hnot
  have huniq {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) : a = b := by
    by_contra hab
    exact hnot ⟨v,a,b,ha,hb,hab⟩
  obtain ⟨s,t,_,hst,_,_⟩ := Fintype.two_lt_card_iff.mp hn
  have e : ∃ a b : V, G.Adj a b := by
    obtain ⟨p⟩ := hc s t
    cases p with
    | nil => exact (hst rfl).elim
    | cons e q => exact ⟨_,_,e⟩
  obtain ⟨a,b,hab⟩ := e
  have hcard : ({a,b} : Finset V).card < (Finset.univ : Finset V).card := by
    simpa [hab.ne] using hn
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hkeep {x y : V} (p : G.Walk x y) : x = a ∨ x = b → y = a ∨ y = b := by
    induction p with
    | nil => exact id
    | @cons x u y h q ih =>
      intro hx
      apply ih
      rcases hx with hx | hx
      · subst x
        exact Or.inr (huniq h hab)
      · subst x
        exact Or.inl (huniq h hab.symm)
  obtain ⟨p⟩ := hc a z
  exact hz (by simpa using hkeep p (Or.inl rfl))

/-- A connected graph with no triangles and at least three vertices meets
the target, using a singleton omission. -/
theorem omission_without_triangles (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 < Fintype.card V) (hzero : ∀ v : V, triangleCount G v = 0) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  obtain ⟨v,a,b,ha,hb,hab⟩ := connected_two_neighbors G hc hn
  have hsub : countSet G ⊆ ({0} : Finset ℕ) := by
    intro k hk
    unfold countSet at hk
    obtain ⟨u,_,rfl⟩ := mem_image.mp hk
    simpa using hzero u
  have ht : (countSet G).card ≤ 1 := by
    simpa using card_le_card hsub
  refine ⟨{v}, ?_, ?_⟩
  · intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨a,b,by simpa using ha.ne.symm,by simpa using hb.ne.symm,hab,ha,hb⟩
  · simp only [card_singleton]
    omega

theorem component_order_of_positive_reachable (G : SimpleGraph V) (v : V)
    (h : ∃ u, G.Reachable v u ∧ 0 < triangleCount G u) :
    letI : DecidableEq G.ConnectedComponent := Classical.decEq _
    2 < Fintype.card {w : V // G.connectedComponentMk w = G.connectedComponentMk v} := by
  classical
  obtain ⟨u,hu,hn⟩ := h
  obtain ⟨T,hT,huT⟩ := (triangleCount_pos_iff G u).mp hn
  have hs (w : V) (hw : w ∈ T) : G.connectedComponentMk w = G.connectedComponentMk v := by
    by_cases hwu : w = u
    · subst w
      exact (ConnectedComponent.sound hu).symm
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (hT.isClique hw huT hwu)).trans
        (ConnectedComponent.sound hu).symm
  have he := Finset.subtype_map_of_mem hs
  have hcard := congrArg Finset.card he
  rw [Finset.card_map, hT.card_eq] at hcard
  have hle := Finset.card_le_univ (T.subtype
    (fun w => G.connectedComponentMk w = G.connectedComponentMk v))
  omega

end DegreeAndComponent

section Canonical
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- Failure of the exact omission inequality for WOWII #384b.
The catalogue requires order greater than two and connectedness separately. -/
def Fails (G : SimpleGraph W) : Prop :=
  ¬ ∃ S : Finset W, CanOmit G S ∧ ((countSet G).card+1)/2 ≤ S.card

noncomputable def edgeCount (G : SimpleGraph W) : ℕ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  G.edgeFinset.card

omit [DecidableEq W] in
theorem edgeCount_lt {G H : SimpleGraph W} (h : G < H) : edgeCount G < edgeCount H := by
  classical
  unfold edgeCount
  exact Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono h)

/-- Shape of a minimum-order, then minimum-edge counterexample.
Each edge is a triangle edge except possibly the unique edge incident to the
sole zero-count vertex, which is a leaf. This is not a numerical order bound. -/
theorem minimum_failure_canonical_shape
    (G : SimpleGraph W) (hc : G.Connected) (hn : 2 < Fintype.card W) (hnot : Fails G)
    (hminOrder :
      ∀ (X : Type u) [Fintype X] [DecidableEq X] (J : SimpleGraph X),
        J.Connected → 2 < Fintype.card X → Fintype.card X < Fintype.card W → ¬ Fails J)
    (hminEdges :
      ∀ H : SimpleGraph W, H.Connected → Fails H → edgeCount G ≤ edgeCount H) :
    (G = triangleKernel G ∧ ∀ v : W, 0 < triangleCount G v) ∨
      ∃ z w : W, triangleCount G z = 0 ∧ 0 < triangleCount G w ∧ G.Adj z w ∧
        G = triangleKernel G ⊔ SimpleGraph.edge z w ∧
        (∀ v : W, triangleCount G v = 0 → v = z) ∧
        (∀ v : W, G.Adj z v ↔ v = w) := by
  classical
  have hpos : ∃ v, 0 < triangleCount G v := by
    by_contra hp
    apply hnot
    refine omission_without_triangles G hc hn fun v => ?_
    by_contra h
    exact hp ⟨v,Nat.pos_of_ne_zero h⟩
  obtain ⟨H,S,hU,hL,hretain,hshape,_,hfailure⟩ := exists_pruned_failure G hc hpos hnot
  let K := H.induce (S : Set W)
  have hLocal (v : (S : Set W)) : triangleCount K v = triangleCount G v.val := by
    rw [← triangleCount_eq_of_sandwich hL hU v.val]
    apply triangleCount_induce_eq H (S : Set W) v
    intro t ht _ w hw
    exact hretain w ((triangleCount_pos_iff G w).2 ⟨t,ht.mono hU,hw⟩)
  have hReach (v : (S : Set W)) : ∃ w, K.Reachable v w ∧ 0 < triangleCount K w := by
    rcases hshape with h | ⟨z,hzS,w,hwS,_,hw,e,hH,hzUn⟩
    · exact ⟨v,.rfl, (hLocal v).symm ▸ h.2 v.val v.prop⟩
    · by_cases hv : triangleCount G v.val = 0
      · let w' : (S : Set W) := ⟨w,hwS⟩
        have hA : K.Adj v w' := by
          change H.Adj v.val w
          rw [hzUn v.val v.prop hv, hH, SimpleGraph.sup_adj]
          exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,e.ne⟩)
        exact ⟨w',hA.reachable,(hLocal w').symm ▸ hw⟩
      · exact ⟨v,.rfl,(hLocal v).symm ▸ Nat.pos_of_ne_zero hv⟩
  obtain ⟨c,hcFail⟩ := failure_some_component K hfailure
  obtain ⟨v,rfl⟩ := c.exists_rep
  let Q := {x : (S : Set W) // K.connectedComponentMk x = K.connectedComponentMk v}
  let J : SimpleGraph Q := K.induce {x : (S : Set W) |
    K.connectedComponentMk x = K.connectedComponentMk v}
  have hJ : J.Connected := (K.connectedComponentMk v).connected_toSimpleGraph
  have hlarge : 2 < Fintype.card Q :=
    component_order_of_positive_reachable K v (hReach v)
  have hQS : Fintype.card Q ≤ Fintype.card (S : Set W) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hSW : Fintype.card (S : Set W) ≤ Fintype.card W :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hbig : Fintype.card W ≤ Fintype.card Q := by
    by_contra h
    exact (hminOrder Q J hJ hlarge (by omega)) hcFail
  have hsurjQ : Function.Surjective (fun x : Q => x.val) := by
    by_contra hh
    have hlt : Fintype.card Q < Fintype.card (S : Set W) :=
      Fintype.card_lt_of_injective_not_surjective (fun x : Q => x.val) Subtype.val_injective hh
    omega
  have hsurjS : Function.Surjective (fun x : (S : Set W) => x.val) := by
    by_contra hh
    have hlt : Fintype.card (S : Set W) < Fintype.card W :=
      Fintype.card_lt_of_injective_not_surjective (fun x : (S : Set W) => x.val)
        Subtype.val_injective hh
    omega
  have hK : K.Connected := by
    refine (SimpleGraph.connected_iff K).mpr ⟨?_,⟨v⟩⟩
    intro a b
    obtain ⟨a',rfl⟩ := hsurjQ a
    obtain ⟨b',rfl⟩ := hsurjQ b
    exact ConnectedComponent.exact (a'.prop.trans b'.prop.symm)
  let j : K →g H := ⟨Subtype.val,id⟩
  have hH : H.Connected := hK.map j hsurjS
  have hHnot : Fails H := by
    rintro ⟨T,hT,hCard⟩
    apply hnot
    refine ⟨T,hT.mono hU,?_⟩
    rwa [countSet_eq_of_sandwich hL hU] at hCard
  have heq : H = G := by
    by_contra h
    exact (not_lt_of_ge (hminEdges H hH hHnot)) (edgeCount_lt (lt_of_le_of_ne hU h))
  subst H
  have hmem (x : W) : x ∈ S := by
    obtain ⟨y,rfl⟩ := hsurjS x
    exact y.prop
  rcases hshape with ⟨he,hAll⟩ | ⟨z,_,w,_,hz,hw,e,he,huniq⟩
  · exact Or.inl ⟨he, fun x => hAll x (hmem x)⟩
  · refine Or.inr ⟨z,w,hz,hw,e,he,fun x => huniq x (hmem x),?_⟩
    intro x
    conv_lhs => rw [he]
    exact only_leaf_neighbor hz e x

end Canonical

section MaxCut

noncomputable def cutNbrs (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact univ.filter (G.Adj v)

omit [DecidableEq V] in
theorem mem_cutNbrs {G : SimpleGraph V} {u v : V} : v ∈ cutNbrs G u ↔ G.Adj u v := by
  classical
  simp [cutNbrs]

noncomputable def crossNbrs (G : SimpleGraph V) (c : V → Bool) (u : V) : Finset V := by
  classical
  exact univ.filter (fun v => G.Adj u v ∧ c u ≠ c v)

noncomputable def crossCost (G : SimpleGraph V) (c : V → Bool) (u v : V) : ℕ := by
  classical
  exact if G.Adj u v ∧ c u ≠ c v then 1 else 0

noncomputable def rowCost (G : SimpleGraph V) (c : V → Bool) (u : V) : ℕ :=
  ∑ v : V, crossCost G c u v

noncomputable def cutScore (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  ∑ u : V, rowCost G c u

omit [DecidableEq V] in
theorem rowCost_eq_card (G : SimpleGraph V) (c : V → Bool) (u : V) :
    rowCost G c u = (crossNbrs G c u).card := by
  classical
  simp [rowCost,crossNbrs,crossCost]

omit [DecidableEq V] in
theorem mem_crossNbrs {G : SimpleGraph V} {c : V → Bool} {u v : V} :
    v ∈ crossNbrs G c u ↔ G.Adj u v ∧ c u ≠ c v := by
  classical
  simp [crossNbrs]

omit [Fintype V] [DecidableEq V] in
theorem crossCost_symm (G : SimpleGraph V) (c : V → Bool) (u v : V) :
    crossCost G c u v = crossCost G c v u := by
  classical
  simp only [crossCost]
  apply if_congr
  · exact and_congr (G.adj_comm u v) ne_comm
  · rfl
  · rfl

theorem cutScore_split (G : SimpleGraph V) (c : V → Bool) (u : V) :
    cutScore G c =
      (∑ a ∈ (Finset.univ.erase u), ∑ b ∈ (Finset.univ.erase u), crossCost G c a b) +
        2 * rowCost G c u := by
  classical
  let R := (Finset.univ : Finset V).erase u
  have hrow (a : V) :
      (∑ b ∈ R, crossCost G c a b) + crossCost G c a u = rowCost G c a :=
    Finset.sum_erase_add _ _ (mem_univ u)
  have col : (∑ a ∈ R, crossCost G c a u) = rowCost G c u := by
    calc
      (∑ a ∈ R, crossCost G c a u) = ∑ a ∈ R, crossCost G c u a :=
        sum_congr rfl fun a _ => crossCost_symm G c a u
      _ = rowCost G c u := by
        have hself : crossCost G c u u = 0 := by simp [crossCost]
        simpa only [hself,add_zero] using hrow u
  calc
    cutScore G c = (∑ a ∈ R, rowCost G c a) + rowCost G c u :=
      (Finset.sum_erase_add _ _ (mem_univ u)).symm
    _ = (∑ a ∈ R, ((∑ b ∈ R, crossCost G c a b) + crossCost G c a u)) + rowCost G c u := by
      simp_rw [hrow]
    _ = _ := by
      rw [Finset.sum_add_distrib, col]
      change (∑ a ∈ R, ∑ b ∈ R, crossCost G c a b) + rowCost G c u + rowCost G c u =
        (∑ a ∈ R, ∑ b ∈ R, crossCost G c a b) + 2 * rowCost G c u
      omega

theorem flip_row_sum (G : SimpleGraph V) (c : V → Bool) (u : V) :
    rowCost G c u + rowCost G (Function.update c u (! c u)) u = (cutNbrs G u).card := by
  classical
  let flip := Function.update c u (! c u)
  have term (v : V) :
      crossCost G c u v + crossCost G flip u v = if G.Adj u v then 1 else 0 := by
    by_cases h : G.Adj u v
    · have hn := h.ne.symm
      simp only [crossCost, h, true_and, if_true, flip, Function.update_self,
        Function.update_of_ne hn]
      cases c u <;> cases c v <;> simp
    · simp [crossCost,h]
  change (∑ v : V, crossCost G c u v) + (∑ v : V, crossCost G flip u v) = _
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ v : V, if G.Adj u v then 1 else 0 := sum_congr rfl fun v _ => term v
    _ = _ := by simp [cutNbrs]

theorem exists_stable_cut (G : SimpleGraph V) :
    ∃ c : V → Bool, ∀ u : V, (cutNbrs G u).card ≤ 2 * (crossNbrs G c u).card := by
  classical
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image (univ : Finset (V → Bool)) (cutScore G)
    ⟨fun _ => false, mem_univ _⟩
  refine ⟨c, fun u => ?_⟩
  let f := Function.update c u (! c u)
  have hmax := hc f (mem_univ _)
  rw [cutScore_split G c u, cutScore_split G f u] at hmax
  have hbase : (∑ a ∈ (Finset.univ.erase u), ∑ b ∈ (Finset.univ.erase u), crossCost G f a b) =
      ∑ a ∈ (Finset.univ.erase u), ∑ b ∈ (Finset.univ.erase u), crossCost G c a b := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    have hau := (mem_erase.mp ha).1
    have hbu := (mem_erase.mp hb).1
    simp [crossCost,f,Function.update_of_ne hau,Function.update_of_ne hbu]
  rw [hbase] at hmax
  have hr := flip_row_sum G c u
  change rowCost G c u + rowCost G f u = _ at hr
  rw [← rowCost_eq_card]
  omega

theorem triangleCount_le_choose_cutNbrs (G : SimpleGraph V) (u : V) :
    triangleCount G u ≤ ((cutNbrs G u).card).choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  unfold triangleCount
  apply Finset.card_le_card_of_injOn (fun t => t.erase u)
  · intro t ht
    simp only [Finset.mem_coe, mem_filter, mem_cliqueFinset_iff] at ht
    apply mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hwu,hwt⟩ := mem_erase.mp hw
      exact mem_cutNbrs.mpr (ht.1.isClique ht.2 hwt hwu.symm)
    · rw [card_erase_of_mem ht.2,ht.1.card_eq]
  · intro a ha b hb h
    simp only [Finset.mem_coe, mem_filter, mem_cliqueFinset_iff] at ha hb
    calc
      a = insert u (a.erase u) := (insert_erase ha.2).symm
      _ = insert u (b.erase u) := congrArg (insert u) h
      _ = b := insert_erase hb.2

end MaxCut

section PositiveParity

noncomputable def highVertices (G : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter (fun u => 3 ≤ (cutNbrs G u).card)

omit [DecidableEq V] in
theorem mem_highVertices {G : SimpleGraph V} {v : V} :
    v ∈ highVertices G ↔ 3 ≤ (cutNbrs G v).card := by
  classical
  simp [highVertices]

theorem countSet_le_high_add_one (G : SimpleGraph V)
    (hpos : ∀ v, 0 < triangleCount G v) :
    (countSet G).card ≤ (highVertices G).card+1 := by
  classical
  let H := highVertices G
  have hs : countSet G ⊆ insert 1 (H.image (triangleCount G)) := by
    intro k hk
    unfold countSet at hk
    obtain ⟨v,_,rfl⟩ := mem_image.mp hk
    by_cases hv : v ∈ H
    · exact mem_insert_of_mem (mem_image.mpr ⟨v,hv,rfl⟩)
    · have hd : (cutNbrs G v).card ≤ 2 := by
        have hh := mt mem_highVertices.mpr hv
        omega
      have hc := triangleCount_le_choose_cutNbrs G v
      have h2 := Nat.choose_le_choose 2 hd
      have hvp := hpos v
      have hc1 : triangleCount G v = 1 := by
        have h22 : (2 : ℕ).choose 2 = 1 := by decide
        rw [h22] at h2
        omega
      simp [hc1]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))

noncomputable def highSide (G : SimpleGraph V) (c : V → Bool) (b : Bool) : Finset V := by
  classical
  exact (highVertices G).filter (fun v => c v = b)

omit [DecidableEq V] in
theorem canOmit_highSide (G : SimpleGraph V) (c : V → Bool) (b : Bool)
    (hstable : ∀ u, (cutNbrs G u).card ≤ 2*(crossNbrs G c u).card) :
    CanOmit G (highSide G c b) := by
  classical
  intro v hv
  simp only [highSide,mem_filter,mem_highVertices] at hv
  have hs := hstable v
  have hs2 : 1 < (crossNbrs G c v).card := by omega
  obtain ⟨a,ha,d,hd,had⟩ := (Finset.one_lt_card_iff_nontrivial.mp hs2)
  have ha' := mem_crossNbrs.mp (show a ∈ crossNbrs G c v from ha)
  have hd' := mem_crossNbrs.mp (show d ∈ crossNbrs G c v from hd)
  have hnot {x : V} (hx : c v ≠ c x) : x ∉ highSide G c b := by
    intro hm
    simp only [highSide,mem_filter] at hm
    exact hx (hv.2.trans hm.2.symm)
  exact ⟨a,d,hnot ha'.2,hnot hd'.2,had,ha'.1,hd'.1⟩

omit [DecidableEq V] in
theorem highSide_card_sum (G : SimpleGraph V) (c : V → Bool) :
    (highSide G c true).card + (highSide G c false).card = (highVertices G).card := by
  classical
  simpa [highSide] using card_filter_add_card_filter_not (s := highVertices G) (p := fun v => c v = true)

/-- An all-positive graph having an even number of distinct triangle counts
satisfies #384b, by the maximum cut applied only to high-degree omissions. -/
theorem omission_of_positive_even (G : SimpleGraph V)
    (hpos : ∀ v, 0 < triangleCount G v) (heven : Even (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  obtain ⟨c,hc⟩ := exists_stable_cut G
  have hs := highSide_card_sum G c
  have ht := countSet_le_high_add_one G hpos
  obtain ⟨k,hk⟩ := heven
  by_cases h : ((countSet G).card+1)/2 ≤ (highSide G c true).card
  · exact ⟨_,canOmit_highSide G c true hc,h⟩
  · exact ⟨_,canOmit_highSide G c false hc,by omega⟩

end PositiveParity

section OddWithLeaf

universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem odd_of_minimal_failure_with_zero_leaf
    (G : SimpleGraph W) (hc : G.Connected) (hnot : Fails G)
    (hminOrder : ∀ (X : Type u) [Fintype X] [DecidableEq X] (J : SimpleGraph X),
      J.Connected → 2 < Fintype.card X → Fintype.card X < Fintype.card W → ¬ Fails J)
    (z w : W) (hz : triangleCount G z = 0) (hw : 0 < triangleCount G w)
    (huniq : ∀ v : W, triangleCount G v = 0 → v = z)
    (hNbr : ∀ v : W, G.Adj z v ↔ v = w) :
    Odd (countSet G).card := by
  classical
  apply Nat.not_even_iff_odd.1
  intro hEven
  let S : Set W := {v | v ≠ z}
  have hdeg : G.degree z = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨w,(hNbr w).2 rfl,fun v e => (hNbr v).1 e⟩
  have hConn : (G.induce S).Connected :=
    hc.induce_compl_singleton_of_degree_eq_one hdeg
  obtain ⟨T,hT,_⟩ := (triangleCount_pos_iff G w).mp hw
  have hAll (v : W) (hv : v ∈ T) : v ≠ z := by
    intro he
    subst v
    have hp := (triangleCount_pos_iff G z).2 ⟨T,hT,hv⟩
    omega
  have hx := congrArg Finset.card (Finset.subtype_map_of_mem hAll)
  rw [Finset.card_map, hT.card_eq] at hx
  have hle := Finset.card_le_univ (T.subtype (· ≠ z))
  have hlarge : 2 < Fintype.card S := by
    change 2 < Fintype.card {v : W // v ≠ z}
    omega
  have hsmall : Fintype.card S < Fintype.card W :=
    Fintype.card_lt_of_injective_not_surjective (fun v : S => v.val) Subtype.val_injective
      (by
        intro h
        obtain ⟨a,ha⟩ := h z
        exact a.prop ha)
  obtain ⟨A,hA,hcard⟩ := not_not.mp (hminOrder S (G.induce S) hConn hlarge hsmall)
  obtain ⟨B,hB,hBc⟩ := canOmit_lift_induced (G := G) le_rfl S A hA
  exact hnot ⟨B,hB,by
    rw [hBc, ← ceil_half_delete_sole_zero_even G z hz huniq hEven]
    exact hcard⟩

theorem minimum_failure_canonical_odd
    (G : SimpleGraph W) (hc : G.Connected) (hn : 2 < Fintype.card W) (hnot : Fails G)
    (hminOrder : ∀ (X : Type u) [Fintype X] [DecidableEq X] (J : SimpleGraph X),
      J.Connected → 2 < Fintype.card X → Fintype.card X < Fintype.card W → ¬ Fails J)
    (hminEdges : ∀ H : SimpleGraph W, H.Connected → Fails H → edgeCount G ≤ edgeCount H) :
    Odd (countSet G).card := by
  rcases minimum_failure_canonical_shape G hc hn hnot hminOrder hminEdges with
    ⟨_,hpos⟩ | ⟨z,w,hz,hw,_,_,huniq,hNbr⟩
  · apply Nat.not_even_iff_odd.1
    exact fun h => hnot (omission_of_positive_even G hpos h)
  · exact odd_of_minimal_failure_with_zero_leaf G hc hnot hminOrder z w hz hw huniq hNbr

end OddWithLeaf

section ExistenceOfMinima

universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- Actual triangle-kernel shape of a witness, with at most one zero leaf. -/
def CanonicalShape (G : SimpleGraph W) : Prop :=
    (G = triangleKernel G ∧ ∀ v : W, 0 < triangleCount G v) ∨
      ∃ z w : W, triangleCount G z = 0 ∧ 0 < triangleCount G w ∧ G.Adj z w ∧
        G = triangleKernel G ⊔ SimpleGraph.edge z w ∧
        (∀ v : W, triangleCount G v = 0 → v = z) ∧
        (∀ v : W, G.Adj z v ↔ v = w)

/-- If the stated #384b inequality fails at all, there exists a counterexample
no larger than the given one, in canonical triangle-kernel shape, with an odd
number of distinct triangle counts. No minimality hypothesis is required. -/
theorem exists_canonical_odd_failure_of_failure
    (G : SimpleGraph W) (hc : G.Connected) (hn : 2 < Fintype.card W) (hnot : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  classical
  let P (n : ℕ) := ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
    2 < @Fintype.card X fX ∧ @Fintype.card X fX = n ∧ J.Connected ∧ @Fails X fX dX J
  have hk : P (Fintype.card W) := ⟨W,inferInstance,inferInstance,G,hn,rfl,hc,hnot⟩
  have hE : ∃ n, P n := ⟨Fintype.card W,hk⟩
  let n := Nat.find hE
  have hn_le : n ≤ Fintype.card W := Nat.find_min' hE hk
  obtain ⟨X,fX,dX,J,hXlarge,hXeq,hJcon,hJfail⟩ := Nat.find_spec hE
  let R (m : ℕ) := ∃ H : SimpleGraph X, H.Connected ∧ @Fails X fX dX H ∧ @edgeCount X fX H = m
  have hR : ∃ m, R m := ⟨@edgeCount X fX J,J,hJcon,hJfail,rfl⟩
  obtain ⟨H,hHc,hHfail,hHe⟩ := Nat.find_spec hR
  have hOrder :
      ∀ (Y : Type u) [fY : Fintype Y] [dY : DecidableEq Y] (L : SimpleGraph Y),
        L.Connected → 2 < Fintype.card Y → Fintype.card Y < @Fintype.card X fX → ¬ Fails L := by
    intro Y fY dY L hL hYL hLess hLfail
    have hP : P (@Fintype.card Y fY) := ⟨Y,fY,dY,L,hYL,rfl,hL,hLfail⟩
    exact (not_lt_of_ge (Nat.find_min' hE hP)) (hXeq ▸ hLess)
  have hEdges (K : SimpleGraph X) (hKc : K.Connected) (hKfail : @Fails X fX dX K) :
      @edgeCount X fX H ≤ @edgeCount X fX K := by
    rw [hHe]
    exact Nat.find_min' hR ⟨K,hKc,hKfail,rfl⟩
  exact ⟨X,fX,dX,H,hXlarge, hXeq ▸ hn_le, hHc,hHfail,
    @minimum_failure_canonical_shape X fX dX H hHc hXlarge hHfail hOrder hEdges,
    @minimum_failure_canonical_odd X fX dX H hHc hXlarge hHfail hOrder hEdges⟩

end ExistenceOfMinima

end Wowii384b.Kernel


/- SPDX-License-Identifier: MIT -/

open Finset
namespace Wowii384b.Marking

variable {V : Type*} [DecidableEq V]

/-- Exact double count of omitted vertex–mark pairs. No probability or
external numerical certificate is used. -/
theorem incidence_sum_eq
    (pool : Finset V) (family : Finset (Finset V)) (O : Finset V → Finset V)
    (hsub : ∀ K ∈ family, O K ⊆ pool) :
    (∑ v ∈ pool, (family.filter fun K => v ∈ O K).card) =
      ∑ K ∈ family, (O K).card := by
  classical
  calc
    _ = ∑ v ∈ pool, ∑ K ∈ family, if v ∈ O K then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      exact (Finset.sum_boole (R := ℕ) (fun K => v ∈ O K) family).symm
    _ = ∑ K ∈ family, ∑ v ∈ pool, if v ∈ O K then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro K hK
      exact (Finset.card_eq_sum_ite (hsub K hK)).symm

/-- An integer incidence sum strictly above the largest possible sum for
omissions of size at most b supplies an actual mark with a larger omission. -/
theorem exists_omission_gt_of_lower_bounds
    (pool : Finset V) (family : Finset (Finset V)) (O : Finset V → Finset V)
    (hsub : ∀ K ∈ family, O K ⊆ pool) (b : ℕ) (L : V → ℕ)
    (hL : ∀ v ∈ pool, L v ≤ (family.filter fun K => v ∈ O K).card)
    (hnum : family.card * b < ∑ v ∈ pool, L v) :
    ∃ K ∈ family, b < (O K).card := by
  classical
  by_contra! hh
  have hsum := incidence_sum_eq pool family O hsub
  have hlow : (∑ v ∈ pool, L v) ≤ ∑ v ∈ pool, (family.filter fun K => v ∈ O K).card :=
    Finset.sum_le_sum hL
  rw [hsum] at hlow
  have hbound : (∑ K ∈ family, (O K).card) ≤ ∑ _K ∈ family, b := Finset.sum_le_sum hh
  simp only [sum_const, nsmul_eq_mul] at hbound
  exact (not_lt_of_ge (hlow.trans hbound)) hnum

/-- Marked vertices qualify for omission only if they have two unmarked
neighbors. Every chosen witness really uses retained vertices. -/
def omitMarked (N : V → Finset V) (K : Finset V) : Finset V :=
  K.filter (fun v => 2 ≤ (N v \ K).card)

theorem omitMarked_subset (N : V → Finset V) (K : Finset V) : omitMarked N K ⊆ K :=
  filter_subset _ _

theorem omitMarked_sound (N : V → Finset V) (K : Finset V) :
    ∀ v ∈ omitMarked N K,
      ∃ a b : V, a ∈ N v ∧ b ∈ N v ∧ a ≠ b ∧ a ∉ omitMarked N K ∧ b ∉ omitMarked N K := by
  intro v hv
  have h₁ : 1 < (N v \ K).card := lt_of_lt_of_le (by decide) (mem_filter.mp hv).2
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card_iff_nontrivial.mp h₁
  have ha' := mem_sdiff.mp (show a ∈ N v \ K from ha)
  have hb' := mem_sdiff.mp (show b ∈ N v \ K from hb)
  exact ⟨a,b,ha'.1,hb'.1,hab,fun hx => ha'.2 (omitMarked_subset N K hx),
    fun hx => hb'.2 (omitMarked_subset N K hx)⟩

/-- Number of k-subsets of P that include every element of A and avoid B,
with exact guard for an impossible negative residual cardinality. -/
theorem card_forced_present_absent (P A B : Finset V) (k : ℕ)
    (hA : A ⊆ P) (hAB : Disjoint A B) :
    ((P.powersetCard k).filter (fun K => A ⊆ K ∧ Disjoint K B)).card =
      if A.card ≤ k then ((P \ (A ∪ B)).card).choose (k-A.card) else 0 := by
  classical
  let M := (P.powersetCard k).filter (fun K => A ⊆ K ∧ Disjoint K B)
  let R := P \ (A ∪ B)
  by_cases hk : A.card ≤ k
  · rw [if_pos hk, ← Finset.card_powersetCard]
    change M.card = (R.powersetCard (k-A.card)).card
    have hM (K : Finset V) (hK : K ∈ M) : K ⊆ P ∧ K.card = k ∧ A ⊆ K ∧ Disjoint K B := by
      unfold M at hK
      simp only [mem_filter,mem_powersetCard] at hK
      exact ⟨hK.1.1,hK.1.2,hK.2.1,hK.2.2⟩
    have havoid (T : Finset V) (hT : T ∈ R.powersetCard (k-A.card)) :
        T ⊆ P ∧ T.card = k-A.card ∧ Disjoint A T ∧ Disjoint T B := by
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
      refine ⟨hs.trans sdiff_subset,hc,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
      · intro x hxA hxT
        exact (mem_sdiff.mp (hs hxT)).2 (mem_union_left B hxA)
      · intro x hxT hxB
        exact (mem_sdiff.mp (hs hxT)).2 (mem_union_right A hxB)
    refine Finset.card_nbij' (fun K => K \ A) (A ∪ ·) ?_ ?_ ?_ ?_
    · intro K hK
      obtain ⟨hKP,hkc,hAK,hKB⟩ := hM K hK
      apply mem_powersetCard.mpr
      refine ⟨?_,by rw [card_sdiff_of_subset hAK,hkc]⟩
      intro x hx
      obtain ⟨hxK,hxA⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hKP hxK, fun h =>
        (mem_union.mp h).elim hxA ((Finset.disjoint_left.mp hKB) hxK)⟩
    · intro T hT
      obtain ⟨hTP,hTc,hAT,hTB⟩ := havoid T hT
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨union_subset hA hTP,?_⟩,
        subset_union_left,Finset.disjoint_union_left.mpr ⟨hAB,hTB⟩⟩
      rw [card_union_of_disjoint hAT,hTc]
      omega
    · intro K hK
      exact union_sdiff_of_subset (hM K hK).2.2.1
    · intro T hT
      exact union_sdiff_cancel_left (havoid T hT).2.2.1
  · rw [if_neg hk]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro K hK
    obtain ⟨hK',hAK,_⟩ := mem_filter.mp hK
    have hkc := (mem_powersetCard.mp hK').2
    exact hk (hkc ▸ card_le_card hAK)

section Nominal

def guardedChoose (n k r : ℕ) : ℕ :=
  if r ≤ k then n.choose (k-r) else 0

noncomputable def forced (P A B : Finset V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact (P.powersetCard k).filter (fun K => A ⊆ K ∧ Disjoint K B)

theorem mem_forced {P A B K : Finset V} {k : ℕ} :
    K ∈ forced P A B k ↔ K ∈ P.powersetCard k ∧ A ⊆ K ∧ Disjoint K B := by
  classical
  simp [forced]

theorem forced_card (P A B : Finset V) (k : ℕ)
    (hA : A ⊆ P) (hAB : Disjoint A B) :
    (forced P A B k).card = guardedChoose (P \ (A ∪ B)).card k A.card := by
  classical
  exact card_forced_present_absent P A B k hA hAB

/-- A specified nominal neighbor y is the unique unmarked one exactly when
all others and the sponsor are marked, while y itself is not marked. -/
theorem mem_forced_one_missing {P N K : Finset V} {w y : V} {k : ℕ}
    (hy : y ∈ N) :
    K ∈ forced P (insert w (N.erase y)) {y} k ↔
      K ∈ P.powersetCard k ∧ w ∈ K ∧ N \ K = {y} := by
  classical
  constructor
  · intro h
    obtain ⟨hP,hA,hD⟩ := mem_forced.mp h
    refine ⟨hP,hA (mem_insert_self _ _),?_⟩
    ext v
    simp only [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hv,hvK⟩
      by_contra hne
      exact hvK (hA (mem_insert_of_mem (mem_erase.mpr ⟨hne,hv⟩)))
    · rintro rfl
      exact ⟨hy,fun hK => (Finset.disjoint_left.mp hD) hK (mem_singleton_self _)⟩
  · rintro ⟨hP,hw,hd⟩
    have hyK : y ∉ K := (mem_sdiff.mp (hd.symm ▸ mem_singleton_self y)).2
    refine mem_forced.mpr ⟨hP,?_ ,Finset.disjoint_left.mpr ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hw
      · obtain ⟨hvY,hvN⟩ := mem_erase.mp hv
        by_contra h
        exact hvY (mem_singleton.mp (hd ▸ mem_sdiff.mpr ⟨hvN,h⟩))
    · intro v hvK hv
      obtain rfl := mem_singleton.mp hv
      exact hyK hvK

/-- Exact cardinality of a nominal high-vertex success event: the sponsor is
marked and at least two of its d nominal pool neighbors are unmarked. The
three terms count all sponsor-marked outcomes, then subtract zero- and
one-unmarked outcomes. Guards are valid even at k=0 or impossible sizes. -/
theorem card_nominal_success
    (P N : Finset V) (w : V) (k : ℕ)
    (hw : w ∈ P) (hN : N ⊆ P) (hwN : w ∉ N) :
    ((P.powersetCard k).filter (fun K => w ∈ K ∧ 2 ≤ (N \ K).card)).card =
      guardedChoose (P.card-1) k 1 -
        guardedChoose (P.card-(N.card+1)) k (N.card+1) -
        N.card * guardedChoose (P.card-(N.card+1)) k N.card := by
  classical
  let M := forced P {w} ∅ k
  let Z := forced P (insert w N) ∅ k
  let E := fun y => forced P (insert w (N.erase y)) {y} k
  let O := N.biUnion E
  let A := (P.powersetCard k).filter (fun K => w ∈ K ∧ 2 ≤ (N \ K).card)
  have memM {K : Finset V} : K ∈ M ↔ K ∈ P.powersetCard k ∧ w ∈ K := by
    simp [M, mem_forced]
  have memZ {K : Finset V} : K ∈ Z ↔
      K ∈ P.powersetCard k ∧ w ∈ K ∧ N \ K = ∅ := by
    simp [Z, mem_forced, sdiff_eq_empty_iff_subset,insert_subset_iff]
  have memO {K : Finset V} : K ∈ O ↔ K ∈ P.powersetCard k ∧ w ∈ K ∧ (N \ K).card = 1 := by
    constructor
    · intro hh
      obtain ⟨y,hy,hKy⟩ := mem_biUnion.mp hh
      obtain ⟨hP,hw',he⟩ := (mem_forced_one_missing hy).mp hKy
      exact ⟨hP,hw',by simp [he]⟩
    · rintro ⟨hP,hw',hcard⟩
      obtain ⟨y,hy⟩ := card_eq_one.mp hcard
      have hyMem : y ∈ N \ K := hy.symm ▸ mem_singleton_self y
      have hy' : y ∈ N := (mem_sdiff.mp hyMem).1
      exact mem_biUnion.mpr ⟨y,hy',(mem_forced_one_missing hy').2 ⟨hP,hw',hy⟩⟩
  have memA {K : Finset V} : K ∈ A ↔ K ∈ P.powersetCard k ∧ w ∈ K ∧ 2 ≤ (N \ K).card :=
    mem_filter
  have hu : M = (Z ∪ O) ∪ A := by
    ext K
    simp only [memM,mem_union,memZ,memO,memA,← card_eq_zero]
    constructor
    · rintro ⟨hP,hw'⟩
      rcases Nat.eq_zero_or_pos (N \ K).card with h | h
      · exact Or.inl (Or.inl ⟨hP,hw',h⟩)
      · by_cases hh : (N \ K).card = 1
        · exact Or.inl (Or.inr ⟨hP,hw',hh⟩)
        · exact Or.inr ⟨hP,hw',by omega⟩
    · rintro ((⟨hP,hw',_⟩ | ⟨hP,hw',_⟩) | ⟨hP,hw',_⟩)
      all_goals exact ⟨hP,hw'⟩
  have dZO : Disjoint Z O := by
    apply Finset.disjoint_left.mpr
    intro K hZ hO
    have hz := (memZ.mp hZ).2.2
    have ho := (memO.mp hO).2.2
    simp [hz] at ho
  have dA : Disjoint (Z ∪ O) A := by
    apply Finset.disjoint_left.mpr
    intro K hz ha
    have hge := (memA.mp ha).2.2
    rcases mem_union.mp hz with hz | ho
    · simp [(memZ.mp hz).2.2] at hge
    · have h := (memO.mp ho).2.2
      omega
  have hMcard : M.card = guardedChoose (P.card-1) k 1 := by
    rw [show M = forced P {w} ∅ k from rfl, forced_card _ _ _ _ (singleton_subset_iff.mpr hw) (by simp)]
    rw [union_empty, card_sdiff_of_subset (singleton_subset_iff.mpr hw), card_singleton]
  have hi : insert w N ⊆ P := insert_subset hw hN
  have hZcard : Z.card = guardedChoose (P.card-(N.card+1)) k (N.card+1) := by
    rw [show Z = forced P (insert w N) ∅ k from rfl,forced_card _ _ _ _ hi (by simp)]
    rw [union_empty,card_sdiff_of_subset hi,card_insert_of_notMem hwN]
  have hOcard : O.card = N.card * guardedChoose (P.card-(N.card+1)) k N.card := by
    have hp : (N : Set V).PairwiseDisjoint E := by
      intro y hy z hz hyz
      apply Finset.disjoint_left.mpr
      intro K hyK hzK
      have hy' := (mem_forced_one_missing hy).mp hyK
      have hz' := (mem_forced_one_missing hz).mp hzK
      exact hyz (Finset.singleton_injective (hy'.2.2.symm.trans hz'.2.2))
    change (N.biUnion E).card = _
    rw [card_biUnion hp]
    calc
      _ = ∑ y ∈ N, guardedChoose (P.card-(N.card+1)) k N.card := by
        apply sum_congr rfl
        intro y hy
        have hAy : insert w (N.erase y) ⊆ P :=
          insert_subset hw ((erase_subset _ _).trans hN)
        have hAyD : Disjoint (insert w (N.erase y)) {y} := by
          apply Finset.disjoint_left.mpr
          intro a ha e
          have eq := mem_singleton.mp e
          subst a
          rcases mem_insert.mp ha with e | e
          · exact hwN (e ▸ hy)
          · exact notMem_erase _ _ e
        have hE : insert w (N.erase y) ∪ {y} = insert w N := by
          ext a
          by_cases h : a = y
          · subst a
            simp [hy]
          · simp [h]
        have hcard : (insert w (N.erase y)).card = N.card := by
          rw [card_insert_of_notMem (fun h => hwN (erase_subset _ _ h)),
            card_erase_of_mem hy]
          have nh := Finset.card_pos.mpr ⟨y,hy⟩
          omega
        change (forced P (insert w (N.erase y)) {y} k).card = _
        rw [forced_card _ _ _ _ hAy hAyD,hE,card_sdiff_of_subset hi,card_insert_of_notMem hwN,hcard]
      _ = _ := by simp
  have hsum : M.card = Z.card + O.card + A.card := by
    rw [hu, card_union_of_disjoint dA, card_union_of_disjoint dZO]
  change A.card = _
  rw [hMcard,hZcard,hOcard] at hsum
  omega

end Nominal

section Padding

/-- Nominal slots can be chosen before marking. Keep every sampled actual
neighbor already in the pool, and replace off-pool actual neighbors by unused
pool slots. For every mark K contained in P, the nominal number of unmarked
neighbors is no larger than the actual one. -/
theorem exists_nominal_neighbor_slots
    (P A : Finset V) (w : V) (hw : w ∈ P) (hwA : w ∉ A)
    (hcap : A.card ≤ P.card-1) :
    ∃ Q : Finset V, Q ⊆ P ∧ w ∉ Q ∧ Q.card = A.card ∧
      ∀ K : Finset V, K ⊆ P → (Q \ K).card ≤ (A \ K).card := by
  classical
  let C := A ∩ P
  let L := A \ P
  let R := P \ insert w C
  have hCA : C ⊆ A := inter_subset_left
  have hCP : C ⊆ P := inter_subset_right
  have hwC : w ∉ C := fun h => hwA (hCA h)
  have hD : C.card + L.card = A.card := card_inter_add_card_sdiff A P
  have hRc : R.card = P.card - (C.card+1) := by
    change (P \ insert w C).card = _
    rw [card_sdiff_of_subset (insert_subset hw hCP),card_insert_of_notMem hwC]
  obtain ⟨E,hER,hEc⟩ := exists_subset_card_eq (s := R) (n := L.card) (by omega)
  have hEP : E ⊆ P := hER.trans sdiff_subset
  have hwE : w ∉ E := fun h => (mem_sdiff.mp (hER h)).2 (mem_insert_self _ _)
  have hCE : Disjoint C E := Finset.disjoint_left.mpr
    fun _ hc he => (mem_sdiff.mp (hER he)).2 (mem_insert_of_mem hc)
  refine ⟨C ∪ E,union_subset hCP hEP,?_ ,?_ ,?_⟩
  · exact fun h => (mem_union.mp h).elim hwC hwE
  · rw [card_union_of_disjoint hCE,hEc,hD]
  · intro K hKP
    have hCL : Disjoint (C \ K) L := Finset.disjoint_left.mpr
      fun _ hc hl => (mem_sdiff.mp hl).2 (hCP (mem_sdiff.mp hc).1)
    have hSub : (C \ K) ∪ L ⊆ A \ K := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_sdiff.mpr ⟨hCA (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun hh => (mem_sdiff.mp hx).2 (hKP hh)⟩
    calc
      _ = ((C \ K) ∪ (E \ K)).card := by rw [union_sdiff_distrib]
      _ ≤ (C \ K).card + (E \ K).card := card_union_le _ _
      _ ≤ (C \ K).card + E.card := Nat.add_le_add_left (card_le_card sdiff_subset) _
      _ = ((C \ K) ∪ L).card := by rw [hEc,card_union_of_disjoint hCL]
      _ ≤ (A \ K).card := card_le_card hSub

def nominalNumerator (p d k : ℕ) : ℕ :=
  guardedChoose (p-1) k 1 -
    guardedChoose (p-(d+1)) k (d+1) -
      d * guardedChoose (p-(d+1)) k d

/-- The guarded nominal numerator is a lower bound for actual qualifying
marks, even when some actual neighbors were never in the marked pool. -/
theorem actual_degree_baseline
    (P : Finset V) (N : V → Finset V) (w : V) (d k : ℕ)
    (hw : w ∈ P) (hwN : w ∉ N w)
    (hd : d ≤ (N w).card) (hcap : d ≤ P.card-1) :
    nominalNumerator P.card d k ≤ ((P.powersetCard k).filter
      (fun K => w ∈ omitMarked N K)).card := by
  classical
  obtain ⟨A,hAN,hAc⟩ := exists_subset_card_eq hd
  obtain ⟨Q,hQP,hwQ,hQc,hPadding⟩ := exists_nominal_neighbor_slots P A w hw
    (fun h => hwN (hAN h)) (hAc.symm ▸ hcap)
  have hcard := card_nominal_success P Q w k hw hQP hwQ
  rw [hQc,hAc] at hcard
  change _ = nominalNumerator P.card d k at hcard
  rw [← hcard]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨hKc,hwK,hQ⟩ := mem_filter.mp hK
  have hR : (A \ K).card ≤ ((N w) \ K).card := by
    apply Finset.card_le_card
    intro x hx
    exact mem_sdiff.mpr ⟨hAN (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hKp := (mem_powersetCard.mp hKc).1
  exact mem_filter.mpr ⟨hKc,mem_filter.mpr ⟨hwK,hQ.trans ((hPadding K hKp).trans hR)⟩⟩

/-- Complete baseline first-moment certificate: proved integer positivity
over the checked nominal numerators supplies a concrete k-subset of the pool
and a qualifying omission of size greater than b. -/
theorem exists_marking_of_nominal_sum
    (P : Finset V) (N : V → Finset V) (d : V → ℕ) (k b : ℕ)
    (hself : ∀ v ∈ P, v ∉ N v)
    (hd : ∀ v ∈ P, d v ≤ (N v).card)
    (hcap : ∀ v ∈ P, d v ≤ P.card-1)
    (hnum : P.card.choose k * b < ∑ v ∈ P, nominalNumerator P.card (d v) k) :
    ∃ K ∈ P.powersetCard k, b < (omitMarked N K).card := by
  apply exists_omission_gt_of_lower_bounds P (P.powersetCard k) (omitMarked N)
  · intro K hK
    exact (omitMarked_subset N K).trans (mem_powersetCard.mp hK).1
  · intro v hv
    exact actual_degree_baseline P N v (d v) k hv (hself v hv) (hd v hv) (hcap v hv)
  · simpa only [card_powersetCard] using hnum

end Padding

section LowBonus

/-- Unmarked low vertices can also be omitted when they have at least two
neighbors and no neighbor was marked. -/
def omitLow (N : V → Finset V) (L K : Finset V) : Finset V :=
  L.filter (fun v => Disjoint (N v) K ∧ 2 ≤ (N v).card)

def augmentOmit (N : V → Finset V) (L K : Finset V) : Finset V :=
  omitMarked N K ∪ omitLow N L K

theorem omitMarked_sound_unmarked (N : V → Finset V) (K : Finset V) :
    ∀ v ∈ omitMarked N K,
      ∃ a b : V, a ∈ N v ∧ b ∈ N v ∧ a ≠ b ∧ a ∉ K ∧ b ∉ K := by
  intro v hv
  have h₁ : 1 < (N v \ K).card := lt_of_lt_of_le (by decide) (mem_filter.mp hv).2
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card_iff_nontrivial.mp h₁
  have ha' := mem_sdiff.mp (show a ∈ N v \ K from ha)
  have hb' := mem_sdiff.mp (show b ∈ N v \ K from hb)
  exact ⟨a,b,ha'.1,hb'.1,hab,ha'.2,hb'.2⟩

theorem augmentOmit_sound (N : V → Finset V) (L K : Finset V)
    (hsym : ∀ a b : V, a ∈ N b → b ∈ N a)
    (hInd : ∀ a ∈ L, ∀ b ∈ L, a ∉ N b) :
    ∀ v ∈ augmentOmit N L K,
      ∃ a b : V, a ∈ N v ∧ b ∈ N v ∧ a ≠ b ∧
        a ∉ augmentOmit N L K ∧ b ∉ augmentOmit N L K := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨a,b,ha,hb,hab,haK,hbK⟩ := omitMarked_sound_unmarked N K v h
    have hkeep {x : V} (hxN : x ∈ N v) (hxK : x ∉ K) : x ∉ augmentOmit N L K := by
      intro hx
      rcases mem_union.mp hx with t | t
      · exact hxK (omitMarked_subset N K t)
      · exact (Finset.disjoint_left.mp (mem_filter.mp t).2.1) (hsym x v hxN)
          (omitMarked_subset N K h)
    exact ⟨a,b,ha,hb,hab,hkeep ha haK,hkeep hb hbK⟩
  · obtain ⟨hvL,hDK,hcard⟩ := mem_filter.mp h
    have htwo : 1 < (N v).card := lt_of_lt_of_le (by decide) hcard
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card_iff_nontrivial.mp htwo
    have hkeep {x : V} (hx : x ∈ N v) : x ∉ augmentOmit N L K := by
      intro hxO
      rcases mem_union.mp hxO with t | t
      · exact (Finset.disjoint_left.mp hDK) hx (omitMarked_subset N K t)
      · exact hInd x (mem_filter.mp t).1 v hvL hx
    exact ⟨a,b,ha,hb,hab,hkeep ha,hkeep hb⟩

/-- Exact low-vertex incidence: avoiding all actual neighbors among marks is a
single forced-absent event so only the pool neighbors reduce the numerator. -/
theorem card_omitLow (P L : Finset V) (N : V → Finset V) (v : V) (k : ℕ)
    (hv : v ∈ L) (hd : 2 ≤ (N v).card) :
    ((P.powersetCard k).filter (fun K => v ∈ omitLow N L K)).card =
      (P \ N v).card.choose k := by
  classical
  have he : (P.powersetCard k).filter (fun K => v ∈ omitLow N L K) = forced P ∅ (N v) k := by
    ext K
    simp only [mem_filter,omitLow,hv,hd,and_true,true_and,mem_forced,empty_subset]
    rw [disjoint_comm]
  rw [he,forced_card _ _ _ _ (empty_subset _) (by simp)]
  simp [guardedChoose]

theorem low_nominal_lower (P L : Finset V) (N : V → Finset V) (v : V) (k bound : ℕ)
    (hv : v ∈ L) (hd : 2 ≤ (N v).card)
    (hb : (P ∩ N v).card ≤ bound) :
    (P.card-bound).choose k ≤ ((P.powersetCard k).filter
      (fun K => v ∈ augmentOmit N L K)).card := by
  classical
  have hcount := card_inter_add_card_sdiff P (N v)
  have hdiff : P.card-bound ≤ (P \ N v).card := by omega
  refine (Nat.choose_le_choose k hdiff).trans ?_
  rw [← card_omitLow P L N v k hv hd]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨hK',hO⟩ := mem_filter.mp hK
  exact mem_filter.mpr ⟨hK',mem_union_right _ hO⟩

/-- First-moment certificate with both baseline high vertices and independent
low vertices. The second summand can cover degree-two singletons using bound
2 or a prescribed endpoint of a low pair using bound 1, so long as the
selected low set itself is independent. -/
theorem exists_augmented_omission_of_sum
    (P L : Finset V) (N : V → Finset V) (d r : V → ℕ) (k b : ℕ)
    (hPL : Disjoint P L)
    (hself : ∀ v ∈ P, v ∉ N v)
    (hd : ∀ v ∈ P, d v ≤ (N v).card)
    (hcap : ∀ v ∈ P, d v ≤ P.card-1)
    (hLow : ∀ v ∈ L, 2 ≤ (N v).card)
    (hNlow : ∀ v ∈ L, (P ∩ N v).card ≤ r v)
    (hnum : P.card.choose k * b <
      (∑ v ∈ P, nominalNumerator P.card (d v) k) + ∑ v ∈ L, (P.card-r v).choose k) :
    ∃ K ∈ P.powersetCard k, b < (augmentOmit N L K).card := by
  classical
  let B (v : V) := if v ∈ P then nominalNumerator P.card (d v) k else (P.card-r v).choose k
  refine exists_omission_gt_of_lower_bounds (P ∪ L) (P.powersetCard k) (augmentOmit N L) ?_ b B ?_ ?_
  · intro K hk x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ ((mem_powersetCard.mp hk).1 (omitMarked_subset N K hx))
    · exact mem_union_right _ (mem_filter.mp hx).1
  · intro v hv
    rcases mem_union.mp hv with hp | hl
    · rw [show B v = nominalNumerator P.card (d v) k by simp [B,hp]]
      refine (actual_degree_baseline P N v (d v) k hp (hself v hp) (hd v hp) (hcap v hp)).trans ?_
      apply Finset.card_le_card
      intro K hK
      obtain ⟨hK',hO⟩ := mem_filter.mp hK
      exact mem_filter.mpr ⟨hK',mem_union_left _ hO⟩
    · have hp : v ∉ P := fun hp => (Finset.disjoint_left.mp hPL) hp hl
      rw [show B v = (P.card-r v).choose k by simp [B,hp]]
      exact low_nominal_lower P L N v k (r v) hl (hLow v hl) (hNlow v hl)
  · rw [card_powersetCard,Finset.sum_union hPL]
    have eh : (∑ v ∈ P, B v) = ∑ v ∈ P, nominalNumerator P.card (d v) k :=
      sum_congr rfl fun _ hv => if_pos hv
    have el : (∑ v ∈ L, B v) = ∑ v ∈ L, (P.card-r v).choose k :=
      sum_congr rfl fun _ hv => if_neg (fun hp => (Finset.disjoint_left.mp hPL) hp hv)
    rwa [eh,el]

end LowBonus

section CheckedRange

/-- Finite nominal degrees sufficient for ranked triangle incidences 2..50. -/
def rankDegree (i : ℕ) : ℕ :=
  if i ≤ 3 then 3 else if i ≤ 6 then 4 else if i ≤ 10 then 5 else if i ≤ 15 then 6 else
  if i ≤ 21 then 7 else if i ≤ 28 then 8 else if i ≤ 36 then 9 else if i ≤ 45 then 10 else 11

/-- Deterministic k picked for the finite range, then exact arithmetic
verification of all cases below. -/
def baselineK (h : ℕ) : ℕ :=
  if h = 43 then 27 else if 41 ≤ h then (3*h+4)/5 else (3*h)/5

def baselineScore (t h n k : ℕ) : ℕ :=
  ((List.range (t-2)).map (fun i => nominalNumerator h (rankDegree (i+2)) k)).sum +
    (h-(t-2)) * nominalNumerator h 3 k +
    (n-h-1) * (h-2).choose k

/-- A factorial evaluator for binomials. Its equality to Nat.choose lets the
kernel check finite arithmetic without recursively expanding Pascal's full tree. -/
def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  unfold fastChoose
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.choose_eq_factorial_div_factorial h]
  · rw [if_neg h,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

def fastGuarded (n k r : ℕ) : ℕ :=
  if r ≤ k then fastChoose n (k-r) else 0

theorem fastGuarded_eq (n k r : ℕ) : fastGuarded n k r = guardedChoose n k r := by
  simp [fastGuarded,guardedChoose,fastChoose_eq]

def fastNominal (p d k : ℕ) : ℕ :=
  fastGuarded (p-1) k 1 -
    fastGuarded (p-(d+1)) k (d+1) -
      d * fastGuarded (p-(d+1)) k d

theorem fastNominal_eq (p d k : ℕ) : fastNominal p d k = nominalNumerator p d k := by
  simp [fastNominal,nominalNumerator,fastGuarded_eq]

def fastBaseline (t h n k : ℕ) : ℕ :=
  ((List.range (t-2)).map (fun i => fastNominal h (rankDegree (i+2)) k)).sum +
    (h-(t-2)) * fastNominal h 3 k +
    (n-h-1) * fastChoose (h-2) k

theorem fastBaseline_eq (t h n k : ℕ) : fastBaseline t h n k = baselineScore t h n k := by
  simp [fastBaseline,baselineScore,fastNominal_eq,fastChoose_eq]

def baselineH (t : ℕ) (extra : Bool) : ℕ :=
  t-2 + if extra then 1 else 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- All 68 allowed t,h pairs are individually decided by the Lean kernel.
There is no trusted native evaluator or external certificate. -/
theorem baselineFastTable :
    ∀ (t : Fin 52) (extra : Bool), 7 ≤ t.val → (extra = false ∨ t.val % 2 = 1) →
    let h := baselineH t.val extra
    let k := baselineK h
    k ≤ h ∧ h-1 ≤ 2*k ∧
    fastChoose h k * (((t.val+1)/2)-1) < fastBaseline t.val h (max 44 t.val) k := by
  decide +kernel

theorem baseline_checked_range (t h n : ℕ)
    (h7 : 7 ≤ t) (h52 : t < 52) (hn : max 44 t ≤ n)
    (hh : h = t-2 ∨ (t % 2 = 1 ∧ h = t-1)) :
    let k := baselineK h
    k ≤ h ∧ h-1 ≤ 2*k ∧
      h.choose k * (((t+1)/2)-1) < baselineScore t h n k := by
  have haux (b : Bool) (hb : b = false ∨ t % 2 = 1) (he : baselineH t b = h) :
      baselineK h ≤ h ∧ h-1 ≤ 2*baselineK h ∧
        h.choose (baselineK h) * (((t+1)/2)-1) <
          baselineScore t h (max 44 t) (baselineK h) := by
    have q := baselineFastTable ⟨t,h52⟩ b h7 hb
    dsimp only at q
    simpa only [he,fastChoose_eq,fastBaseline_eq] using q
  have q := hh.elim (fun h => haux false (Or.inl rfl) (by simp [baselineH,h]))
    (fun h => haux true (Or.inr h.1) (by unfold baselineH; simp only [if_true]; omega))
  refine ⟨q.1,q.2.1,q.2.2.trans_le ?_⟩
  unfold baselineScore
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

end CheckedRange

section AppliedRange

theorem pair_bonus_dominates (h k : ℕ) (hh : 2 ≤ h) (hk : h-1 ≤ 2*k) :
    2*(h-2).choose k ≤ (h-1).choose k := by
  by_cases hx : k ≤ h-2
  · have hkpos : 0 < k := by omega
    have hs : k-1+1 = k := by omega
    have H := Nat.choose_succ_right_eq (h-2) (k-1)
    rw [hs] at H
    have hmul : (h-2).choose k * k ≤ (h-2).choose (k-1) * k := by
      rw [H]
      exact Nat.mul_le_mul_left _ (by omega)
    have hmiddle := Nat.le_of_mul_le_mul_right hmul hkpos
    have hr := Nat.choose_succ_succ (h-2) (k-1)
    rw [show (k-1).succ = k by omega, show (h-2).succ = h-1 by omega] at hr
    omega
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hx)]
    simp

def profileDegree (t i : ℕ) : ℕ :=
  if i < t-2 then rankDegree (i+2) else 3

theorem sum_profileDegree (t h k : ℕ) (hh : t-2 ≤ h) :
    (∑ i : Fin h, nominalNumerator h (profileDegree t i.val) k) =
      ((List.range (t-2)).map (fun i => nominalNumerator h (rankDegree (i+2)) k)).sum +
        (h-(t-2))*nominalNumerator h 3 k := by
  rw [← Finset.sum_range (fun i : ℕ => nominalNumerator h (profileDegree t i) k)]
  have hn : h = (t-2)+(h-(t-2)) := by omega
  have hstep := Finset.sum_range_add
    (fun i => nominalNumerator h (profileDegree t i) k) (t-2) (h-(t-2))
  rw [← hn] at hstep
  rw [hstep]
  congr 1
  · have hsum : (∑ i ∈ range (t-2), nominalNumerator h (profileDegree t i) k) =
        ∑ i ∈ range (t-2), nominalNumerator h (rankDegree (i+2)) k := by
      apply sum_congr rfl
      intro i hi
      rw [profileDegree,if_pos (mem_range.mp hi)]
    rw [hsum]
    generalize t-2 = m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact (List.sum_range_succ (fun i => nominalNumerator h (rankDegree (i+2)) k) n).symm
  · have hsum : (∑ i ∈ range (h-(t-2)), nominalNumerator h (profileDegree t (t-2+i)) k) =
        ∑ i ∈ range (h-(t-2)), nominalNumerator h 3 k := by
      apply sum_congr rfl
      intro i _
      rw [profileDegree,if_neg (by omega)]
    rw [hsum]
    simp

/-- Apply the checked arithmetic range to concrete finite neighborhood data.
P is the high marking pool, e identifies it with its rank profile. L1 counts
selected singleton lows with at most two neighbors in P; L2 counts selected
pair endpoints with at most one neighbor in P. The selected low vertices
must be independent; this is an explicitly checked hypothesis, not a claim
that the construction is available in every graph automatically. -/
theorem exists_omission_in_checked_profile
    (P L1 L2 : Finset V) (N : V → Finset V) (t n : ℕ) (e : Fin P.card ≃ P)
    (ht7 : 7 ≤ t) (ht52 : t < 52) (hn : max 44 t ≤ n)
    (hh : P.card = t-2 ∨ (t%2=1 ∧ P.card=t-1))
    (hPL : Disjoint P (L1 ∪ L2)) (h12 : Disjoint L1 L2)
    (hself : ∀ v ∈ P, v ∉ N v)
    (hDeg : ∀ i : Fin P.card, profileDegree t i.val ≤ (N (e i).val).card)
    (hCap : ∀ i : Fin P.card, profileDegree t i.val ≤ P.card-1)
    (hLow : ∀ v ∈ L1 ∪ L2, 2 ≤ (N v).card)
    (h1 : ∀ v ∈ L1, (P ∩ N v).card ≤ 2)
    (h2 : ∀ v ∈ L2, (P ∩ N v).card ≤ 1)
    (hCover : n-P.card-1 ≤ L1.card + 2*L2.card) :
    ∃ K ∈ P.powersetCard (baselineK P.card),
      (t+1)/2 ≤ (augmentOmit N (L1∪L2) K).card := by
  classical
  let h := P.card
  let k := baselineK h
  let d (v : V) := if hv : v ∈ P then profileDegree t (e.symm ⟨v,hv⟩).val else 0
  let r (v : V) := if v ∈ L1 then 2 else 1
  have qt := baseline_checked_range t h n ht7 ht52 hn hh
  have hge : t-2 ≤ h := hh.elim (fun he => by omega) (fun he => by omega)
  have hh2 : 2 ≤ h := by omega
  have hsumHigh : (∑ v ∈ P, nominalNumerator h (d v) k) =
      ((List.range (t-2)).map (fun i => nominalNumerator h (rankDegree (i+2)) k)).sum +
        (h-(t-2))*nominalNumerator h 3 k := by
    rw [← Finset.sum_coe_sort, ← sum_profileDegree t h k hge]
    apply Fintype.sum_equiv e.symm
    intro v
    simp [d,v.prop]
  have hsumLow :
      (n-h-1)*(h-2).choose k ≤ ∑ v ∈ L1 ∪ L2, (h-r v).choose k := by
    rw [Finset.sum_union h12]
    have hL1 : (∑ v ∈ L1, (h-r v).choose k) = L1.card*((h-2).choose k) := by
      calc
      _ = ∑ _v ∈ L1, (h-2).choose k := sum_congr rfl (fun v hv => by simp [r,hv])
      _ = _ := by simp
    have hL2 : (∑ v ∈ L2, (h-r v).choose k) = L2.card*((h-1).choose k) := by
      calc
      _ = ∑ _v ∈ L2, (h-1).choose k := sum_congr rfl (fun v hv => by
        have hnL : v ∉ L1 := fun hl => (Finset.disjoint_left.mp h12) hl hv
        simp [r,hnL])
      _ = _ := by simp
    rw [hL1,hL2]
    calc
      _ ≤ (L1.card+2*L2.card)*(h-2).choose k := Nat.mul_le_mul_right _ hCover
      _ = L1.card*(h-2).choose k + L2.card*(2*(h-2).choose k) := by
        simp only [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm 2 L2.card]
      _ ≤ _ := Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (pair_bonus_dominates h k hh2 qt.2.1)) _
  have hbound : h.choose k * (((t+1)/2)-1) <
      (∑ v ∈ P, nominalNumerator h (d v) k) + ∑ v ∈ L1 ∪ L2, (h-r v).choose k := by
    refine qt.2.2.trans_le ?_
    rw [hsumHigh]
    unfold baselineScore
    exact Nat.add_le_add_left hsumLow _
  obtain ⟨K,hK,hgt⟩ := exists_augmented_omission_of_sum P (L1∪L2) N d r k (((t+1)/2)-1)
    hPL hself (fun v hv => by simpa [d,hv] using hDeg (e.symm ⟨v,hv⟩))
    (fun v hv => by simpa [d,hv] using hCap (e.symm ⟨v,hv⟩)) hLow
    (fun v hv => by
      by_cases hv1 : v ∈ L1
      · simpa [r,hv1] using h1 v hv1
      · simpa [r,hv1] using h2 v ((mem_union.mp hv).resolve_left hv1))
    hbound
  exact ⟨K,hK,by omega⟩

end AppliedRange

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph
open Wowii384b.Marking

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem finset_sorted_rank_ge (s : Finset ℕ) (i : ℕ) (hi : i < s.card) :
    i ≤ s.orderEmbOfFin rfl ⟨i,hi⟩ := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hp : i < s.card := by omega
    have hsm := (s.orderEmbOfFin rfl).strictMono
      (show (⟨i,hp⟩ : Fin s.card) < ⟨i+1,hi⟩ from Fin.lt_def.mpr (Nat.lt_succ_self i))
    have H := ih hp
    omega

theorem two_triangle_count_is_high (G : SimpleGraph V) (v : V)
    (hv : 2 ≤ triangleCount G v) : v ∈ highVertices G := by
  apply mem_highVertices.mpr
  by_contra h
  have hn : (cutNbrs G v).card ≤ 2 := by omega
  have hb := triangleCount_le_choose_cutNbrs G v
  have hb2 := Nat.choose_le_choose 2 hn
  have h22 : (2 : ℕ).choose 2 = 1 := by decide
  rw [h22] at hb2
  omega

theorem exists_ranked_high_embedding (G : SimpleGraph V) :
    ∃ r : Fin ((countSet G).card-2) ↪ (highVertices G : Set V),
      ∀ i, i.val+2 ≤ triangleCount G (r i).val := by
  classical
  let T := countSet G
  let get (i : Fin (T.card-2)) : Fin T.card := ⟨i.val+2, by have := i.isLt; omega⟩
  let s (i : Fin (T.card-2)) : ℕ := T.orderEmbOfFin rfl (get i)
  have hs (i : Fin (T.card-2)) : i.val+2 ≤ s i := finset_sorted_rank_ge T _ _
  have hm (i : Fin (T.card-2)) : ∃ v : V, triangleCount G v = s i := by
    have q : s i ∈ T := T.orderEmbOfFin_mem rfl (get i)
    change s i ∈ Finset.univ.image (triangleCount G) at q
    obtain ⟨v,_,e⟩ := mem_image.mp q
    exact ⟨v,e⟩
  choose f hf using hm
  let r (i : Fin (T.card-2)) : (highVertices G : Set V) :=
    ⟨f i, two_triangle_count_is_high G (f i) (by rw [hf]; exact (by omega : 2 ≤ i.val+2).trans (hs i))⟩
  have hir : Function.Injective r := by
    intro i j h
    have h₁ := congrArg (fun v : (highVertices G : Set V) => triangleCount G v.val) h
    change triangleCount G (f i) = triangleCount G (f j) at h₁
    rw [hf,hf] at h₁
    have e := (T.orderEmbOfFin rfl).injective h₁
    have ev := congrArg Fin.val e
    change i.val+2 = j.val+2 at ev
    exact Fin.ext (by omega)
  exact ⟨⟨r,hir⟩, by intro i; change i.val+2 ≤ triangleCount G (f i); rw [hf]; exact hs i⟩

theorem highVertices_card_ge_countSet_sub_two (G : SimpleGraph V) :
    (countSet G).card-2 ≤ (highVertices G).card := by
  obtain ⟨r,_⟩ := exists_ranked_high_embedding G
  have h := Fintype.card_le_of_injective r r.injective
  rw [Fintype.card_fin, ← Set.toFinset_card, Finset.toFinset_coe] at h
  exact h

set_option maxRecDepth 12000 in
theorem rank_degree_lower_small :
    ∀ (i : Fin 52) (d : Fin 11), 3 ≤ d.val → i.val ≤ d.val.choose 2 →
      rankDegree i.val ≤ d.val := by decide +kernel

theorem rank_degree_lower (i d : ℕ) (hi : i < 52) (hd : 3 ≤ d) (hchoose : i ≤ d.choose 2) :
    rankDegree i ≤ d := by
  by_cases h : d < 11
  · exact rank_degree_lower_small ⟨i,hi⟩ ⟨d,h⟩ hd hchoose
  · have hb : ∀ j : Fin 52, rankDegree j.val ≤ 11 := by decide +kernel
    exact (hb ⟨i,hi⟩).trans (by omega)

set_option maxRecDepth 12000 in
theorem rank_degree_cap_small :
    ∀ (t i : Fin 52), 7 ≤ t.val → i.val < t.val-2 → rankDegree (i.val+2) ≤ t.val-3 := by
  decide +kernel

theorem exists_rank_profile_equiv (G : SimpleGraph V)
    (h7 : 7 ≤ (countSet G).card) (h52 : (countSet G).card < 52) :
    ∃ e : Fin (highVertices G).card ≃ (highVertices G : Set V),
      (∀ i : Fin (highVertices G).card, profileDegree (countSet G).card i.val ≤ (cutNbrs G (e i).val).card) ∧
      (∀ i : Fin (highVertices G).card, profileDegree (countSet G).card i.val ≤ (highVertices G).card-1) := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  let h := P.card
  obtain ⟨r,hr⟩ := exists_ranked_high_embedding G
  have hth : t-2 ≤ h := highVertices_card_ge_countSet_sub_two G
  let base : Fin h ≃ (P : Set V) := (Fintype.equivFinOfCardEq (by
    rw [← Set.toFinset_card, Finset.toFinset_coe])).symm
  let f : Fin (t-2) ↪ Fin h := Fin.castLEEmb hth
  let g : Fin (t-2) → Fin h := fun i => base.symm (r i)
  obtain ⟨perm,hperm⟩ := Equiv.Perm.exists_extending_pair f g f.injective
    (base.symm.injective.comp r.injective)
  let e := perm.trans base
  have he (i : Fin (t-2)) : e (f i) = r i := by
    change base (perm (f i)) = _
    rw [hperm]
    exact base.apply_symm_apply (r i)
  refine ⟨e,?_ ,?_⟩
  · intro i
    by_cases hi : i.val < t-2
    · let j : Fin (t-2) := ⟨i.val,hi⟩
      have hji : f j = i := Fin.ext rfl
      have hre := hr j
      have hChoose := triangleCount_le_choose_cutNbrs G (r j).val
      have hd := mem_highVertices.mp (r j).prop
      change profileDegree t i.val ≤ (cutNbrs G (e i).val).card
      rw [profileDegree,if_pos hi,← hji,he]
      exact rank_degree_lower (i.val+2) _ (by omega) hd (hre.trans hChoose)
    · have hD := mem_highVertices.mp (e i).prop
      change profileDegree t i.val ≤ _
      simpa [profileDegree,hi] using hD
  · intro i
    change profileDegree t i.val ≤ h-1
    by_cases hi : i.val < t-2
    · have hcap : rankDegree (i.val+2) ≤ t-3 := rank_degree_cap_small ⟨t,h52⟩ ⟨i.val,by omega⟩ h7 hi
      rw [profileDegree,if_pos hi]
      exact hcap.trans (by omega)
    · rw [profileDegree,if_neg hi]
      omega

end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

variable {V : Type*} [DecidableEq V]

/-- A finite induced graph of maximum degree one splits into isolated
vertices and pairs. Retain the isolated vertices and one endpoint per pair
as an independent set; the selected endpoints each have a low partner. -/
theorem select_low_singletons_and_pairs (N : V → Finset V) (D : Finset V)
    (key : V → ℕ) (hk : Function.Injective key)
    (hsym : ∀ a b : V, a ∈ N b → b ∈ N a)
    (hself : ∀ a : V, a ∉ N a)
    (hone : ∀ v ∈ D, ∀ a ∈ D, ∀ b ∈ D, a ∈ N v → b ∈ N v → a = b) :
    ∃ L1 L2 : Finset V, Disjoint L1 L2 ∧ (L1 ∪ L2) ⊆ D ∧
      D.card = L1.card + 2*L2.card ∧
      (∀ a ∈ L1 ∪ L2, ∀ b ∈ L1 ∪ L2, a ∉ N b) ∧
      (∀ a ∈ L2, ∃ b ∈ D, b ∈ N a) := by
  classical
  let R (a : V) := ∃ b ∈ D, b ∈ N a
  let L1 := D.filter (fun a => ¬R a)
  let Lo := D.filter (fun a => ∃ b ∈ D, b ∈ N a ∧ key a < key b)
  let Hi := D.filter (fun a => ∃ b ∈ D, b ∈ N a ∧ key b < key a)
  have h1 (a : V) : a ∈ L1 ↔ a ∈ D ∧ ¬ R a := mem_filter
  have h2 (a : V) : a ∈ Lo ↔ a ∈ D ∧ ∃ b ∈ D, b ∈ N a ∧ key a < key b := mem_filter
  have h3 (a : V) : a ∈ Hi ↔ a ∈ D ∧ ∃ b ∈ D, b ∈ N a ∧ key b < key a := mem_filter
  have hdis1 : Disjoint L1 Lo := Finset.disjoint_left.mpr (by
    intro a ha hb
    obtain ⟨b,hbD,hbN,_⟩ := ((h2 a).1 hb).2
    exact ((h1 a).1 ha).2 ⟨b,hbD,hbN⟩)
  have hdis13 : Disjoint L1 Hi := Finset.disjoint_left.mpr (by
    intro a ha hb
    obtain ⟨b,hbD,hbN,_⟩ := ((h3 a).1 hb).2
    exact ((h1 a).1 ha).2 ⟨b,hbD,hbN⟩)
  have hdis23 : Disjoint Lo Hi := Finset.disjoint_left.mpr (by
    intro a ha hb
    obtain ⟨l,hlD,hlN,hl⟩ := ((h2 a).1 ha).2
    obtain ⟨u,huD,huN,hu⟩ := ((h3 a).1 hb).2
    have he := hone a ((h2 a).1 ha).1 l hlD u huD hlN huN
    rw [he] at hl
    omega)
  have hpart : D = L1 ∪ Lo ∪ Hi := by
    ext a
    constructor
    · intro ha
      by_cases h : R a
      · obtain ⟨b,hbD,hbN⟩ := h
        have hne : key a ≠ key b := fun h => hself a ((hk h).symm ▸ hbN)
        by_cases ho : key a < key b
        · exact mem_union_left _ (mem_union_right _ ((h2 a).2 ⟨ha,b,hbD,hbN,ho⟩))
        · exact mem_union_right _ ((h3 a).2 ⟨ha,b,hbD,hbN,by omega⟩)
      · exact mem_union_left _ (mem_union_left _ ((h1 a).2 ⟨ha,h⟩))
    · intro ha
      rcases mem_union.mp ha with ha | ha
      · rcases mem_union.mp ha with ha | ha
        · exact ((h1 a).1 ha).1
        · exact ((h2 a).1 ha).1
      · exact ((h3 a).1 ha).1
  have hEq : Lo.card = Hi.card := by
    let p (a : V) (ha : a ∈ Lo) : V := Classical.choose ((h2 a).1 ha).2
    have hp (a : V) (ha : a ∈ Lo) : p a ha ∈ D ∧ p a ha ∈ N a ∧ key a < key (p a ha) :=
      Classical.choose_spec ((h2 a).1 ha).2
    apply card_bij p
    · intro a ha
      obtain ⟨hbD,hbN,he⟩ := hp a ha
      exact (h3 _).2 ⟨hbD,a,((h2 _).1 ha).1,hsym _ _ hbN,he⟩
    · intro a ha b hb he
      have hba := hsym _ _ (hp a ha).2.1
      have hbb := hsym _ _ (hp b hb).2.1
      rw [← he] at hbb
      exact hone _ (hp a ha).1 a ((h2 _).1 ha).1 b ((h2 _).1 hb).1 hba hbb
    · intro b hb
      obtain ⟨a,haD,haN,ha⟩ := ((h3 b).1 hb).2
      have hba := hsym _ _ haN
      have hLo : a ∈ Lo := (h2 _).2 ⟨haD,b,((h3 _).1 hb).1,hba,ha⟩
      exact ⟨a,hLo,hone a haD _ (hp a hLo).1 b ((h3 _).1 hb).1 (hp a hLo).2.1 hba⟩
  refine ⟨L1,Lo,hdis1,?_ ,?_ ,?_ ,?_⟩
  · exact union_subset (filter_subset _ _) (filter_subset _ _)
  · rw [hpart,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis13,hdis23⟩),
      card_union_of_disjoint hdis1,← hEq]
    omega
  · intro a ha b hb hNba
    rcases mem_union.mp ha with ha | ha
    · have hbD : b ∈ D := union_subset (filter_subset _ _) (filter_subset _ _) hb
      exact ((h1 a).1 ha).2 ⟨b,hbD,hsym _ _ hNba⟩
    · rcases mem_union.mp hb with hb | hb
      · exact ((h1 b).1 hb).2 ⟨a,((h2 a).1 ha).1,hNba⟩
      · obtain ⟨x,hxD,hxN,hx⟩ := ((h2 a).1 ha).2
        obtain ⟨y,hyD,hyN,hy⟩ := ((h2 b).1 hb).2
        have heX := hone _ ((h2 a).1 ha).1 x hxD b ((h2 b).1 hb).1 hxN (hsym _ _ hNba)
        have heY := hone _ ((h2 b).1 hb).1 y hyD a ((h2 a).1 ha).1 hyN hNba
        rw [heX] at hx
        rw [heY] at hy
        omega
  · intro a ha
    obtain ⟨b,hbD,hbN,_⟩ := ((h2 a).1 ha).2
    exact ⟨b,hbD,hbN⟩

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph
open Wowii384b.Marking

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def lowTwo (G : SimpleGraph V) : Finset V :=
  univ.filter (fun v => (cutNbrs G v).card = 2)

omit [DecidableEq V] in
theorem mem_lowTwo {G : SimpleGraph V} {v : V} :
    v ∈ lowTwo G ↔ (cutNbrs G v).card = 2 := by simp [lowTwo]

theorem pos_triangle_degree_ge_two (G : SimpleGraph V) (v : V)
    (hv : 0 < triangleCount G v) : 2 ≤ (cutNbrs G v).card := by
  by_contra hn
  have hn' : (cutNbrs G v).card < 2 := by omega
  have h := triangleCount_le_choose_cutNbrs G v
  rw [Nat.choose_eq_zero_of_lt hn'] at h
  omega

theorem lowTwo_pos_of_canonical (G : SimpleGraph V) (h : CanonicalShape G)
    {v : V} (hv : v ∈ lowTwo G) : 0 < triangleCount G v := by
  rcases h with ⟨_,hp⟩ | ⟨z,w,_,_,_,_,huniq,hNbr⟩
  · exact hp v
  · by_contra hh
    have he : v = z := huniq v (by omega)
    have hSet : cutNbrs G z = {w} := by
      ext u
      rw [mem_cutNbrs,mem_singleton,hNbr]
    have hzC := mem_lowTwo.1 hv
    rw [he,hSet,card_singleton] at hzC
    omega

theorem high_low_cover_of_canonical (G : SimpleGraph V) (h : CanonicalShape G) :
    Fintype.card V - (highVertices G).card - 1 ≤ (lowTwo G).card := by
  classical
  let P := highVertices G
  let D := lowTwo G
  have ha (x : V) (hx : 0 < triangleCount G x) : x ∈ P ∪ D := by
    have hd := pos_triangle_degree_ge_two G x hx
    by_cases hd' : 3 ≤ (cutNbrs G x).card
    · exact mem_union_left _ (mem_highVertices.2 hd')
    · exact mem_union_right _ (mem_lowTwo.2 (by omega))
  rcases h with ⟨_,hp⟩ | ⟨z,_,_,_,_,_,huniq,_⟩
  · have hSub : (Finset.univ : Finset V) ⊆ P ∪ D := fun x _ => ha x (hp x)
    have hN := card_le_card hSub
    rw [card_univ] at hN
    have hU := card_union_le P D
    change Fintype.card V - P.card - 1 ≤ D.card
    omega
  · have hSub : (Finset.univ : Finset V) ⊆ (P ∪ D) ∪ {z} := by
      intro x _
      by_cases hz : triangleCount G x = 0
      · exact mem_union_right _ (mem_singleton.2 (huniq x hz))
      · exact mem_union_left _ (ha x (Nat.pos_of_ne_zero hz))
    have hN := card_le_card hSub
    rw [card_univ] at hN
    have hU := card_union_le P D
    have hU' := card_union_le (P∪D) ({z} : Finset V)
    rw [card_singleton] at hU'
    change Fintype.card V - P.card - 1 ≤ D.card
    omega

theorem adjacent_of_two_neighbors_in_low_triangle (G : SimpleGraph V)
    {v a b : V} (hv : v ∈ lowTwo G) (ht : 0 < triangleCount G v)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) : G.Adj a b := by
  classical
  obtain ⟨T,hT,hvT⟩ := (triangleCount_pos_iff G v).1 ht
  have hs : T.erase v ⊆ cutNbrs G v := by
    intro x hx
    obtain ⟨hne,hxT⟩ := mem_erase.mp hx
    exact mem_cutNbrs.2 (hT.isClique hvT hxT hne.symm)
  have he : T.erase v = cutNbrs G v := by
    apply eq_of_subset_of_card_le hs
    rw [mem_lowTwo.1 hv,card_erase_of_mem hvT,hT.card_eq]
  have haT : a ∈ T := (mem_erase.mp (he.symm ▸ mem_cutNbrs.2 ha)).2
  have hbT : b ∈ T := (mem_erase.mp (he.symm ▸ mem_cutNbrs.2 hb)).2
  exact hT.isClique haT hbT hab

theorem lowTwo_at_most_one_low_neighbor
    (G : SimpleGraph V) (hc : G.Connected) (hn : 3 < Fintype.card V)
    (hshape : CanonicalShape G) :
    ∀ v ∈ lowTwo G, ∀ a ∈ lowTwo G, ∀ b ∈ lowTwo G,
      a ∈ cutNbrs G v → b ∈ cutNbrs G v → a = b := by
  classical
  intro v hv a ha b hb hva hvb
  by_contra hab
  have eVa := mem_cutNbrs.1 hva
  have eVb := mem_cutNbrs.1 hvb
  have eAb := adjacent_of_two_neighbors_in_low_triangle G hv
    (lowTwo_pos_of_canonical G hshape hv) eVa eVb hab
  let T : Finset V := {v,a,b}
  have ht : G.IsNClique 3 T := is3Clique_triple_iff.2 ⟨eVa,eVb,eAb⟩
  have hTd : T ⊆ lowTwo G := by
    intro x hx
    simp only [T,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv
    · exact ha
    · exact hb
  have hclose {x y : V} (hx : x ∈ T) (he : G.Adj x y) : y ∈ T := by
    have hsub : T.erase x ⊆ cutNbrs G x := by
      intro z hz
      obtain ⟨hzx,hzT⟩ := mem_erase.mp hz
      exact mem_cutNbrs.2 (ht.isClique hx hzT hzx.symm)
    have hEq : T.erase x = cutNbrs G x := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [mem_lowTwo.1 (hTd hx),card_erase_of_mem hx,ht.card_eq]
    exact (mem_erase.mp (hEq.symm ▸ mem_cutNbrs.2 he)).2
  have hKeep {x y : V} (p : G.Walk x y) : x ∈ T → y ∈ T := by
    induction p with
    | nil => exact id
    | cons e p ih => exact fun hx => ih (hclose hx e)
  have hAll : (univ : Finset V) ⊆ T := by
    intro y _
    obtain ⟨p⟩ := hc v y
    exact hKeep p (mem_insert_self _ _)
  have hC := Finset.card_le_card hAll
  rw [card_univ,ht.card_eq] at hC
  omega

theorem exists_low_cover_of_canonical (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 < Fintype.card V) (hshape : CanonicalShape G) :
    ∃ L1 L2 : Finset V,
      Disjoint L1 L2 ∧ Disjoint (highVertices G) (L1 ∪ L2) ∧
      (∀ a ∈ L1 ∪ L2, ∀ b ∈ L1 ∪ L2, a ∉ cutNbrs G b) ∧
      (∀ v ∈ L1 ∪ L2, 2 ≤ (cutNbrs G v).card) ∧
      (∀ v ∈ L1, ((highVertices G) ∩ cutNbrs G v).card ≤ 2) ∧
      (∀ v ∈ L2, ((highVertices G) ∩ cutNbrs G v).card ≤ 1) ∧
      Fintype.card V - (highVertices G).card - 1 ≤ L1.card + 2*L2.card := by
  classical
  let e := Fintype.equivFin V
  obtain ⟨L1,L2,hd,hsub,hcard,hind,hpartner⟩ :=
    select_low_singletons_and_pairs (cutNbrs G) (lowTwo G) (fun v => (e v).val)
      (Fin.val_injective.comp e.injective)
      (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm)
      (fun v h => G.irrefl (mem_cutNbrs.1 h))
      (lowTwo_at_most_one_low_neighbor G hc hn hshape)
  have hD : Disjoint (highVertices G) (lowTwo G) := Finset.disjoint_left.mpr (by
    intro v hP hTwo
    have hp := mem_highVertices.1 hP
    rw [mem_lowTwo.1 hTwo] at hp
    omega)
  refine ⟨L1,L2,hd,Finset.disjoint_left.mpr (fun _ hP hL => (Finset.disjoint_left.mp hD) hP (hsub hL)),
    hind,fun _ hv => (mem_lowTwo.1 (hsub hv)).symm ▸ le_rfl,?_ ,?_ ,?_⟩
  · intro v hv
    have hcv := mem_lowTwo.1 (hsub (mem_union_left _ hv))
    exact (card_le_card inter_subset_right).trans hcv.le
  · intro v hv
    obtain ⟨w,hwD,hwN⟩ := hpartner v hv
    have hNotP : w ∉ highVertices G := fun hp => (Finset.disjoint_left.mp hD) hp hwD
    have hS : (highVertices G) ∩ cutNbrs G v ⊆ (cutNbrs G v).erase w := by
      intro x hx
      obtain ⟨hxP,hxN⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => hNotP (h ▸ hxP),hxN⟩
    have hcard₁ := Finset.card_le_card hS
    rw [card_erase_of_mem hwN,mem_lowTwo.1 (hsub (mem_union_right _ hv))] at hcard₁
    exact hcard₁
  · exact (high_low_cover_of_canonical G hshape).trans_eq hcard

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
open Wowii384b.Marking

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem omission_of_high_enough (G : SimpleGraph V)
    (ht : (countSet G).card ≤ (highVertices G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  obtain ⟨c,hc⟩ := exists_stable_cut G
  have hs := highSide_card_sum G c
  by_cases h : ((countSet G).card+1)/2 ≤ (highSide G c true).card
  · exact ⟨_,canOmit_highSide G c true hc,h⟩
  · exact ⟨_,canOmit_highSide G c false hc,by omega⟩

/-- End-to-end case exclusion over actual connected canonical graphs:
order at least 44 and odd distinct-count size 7..51 cannot fail #384b. -/
theorem canonical_omission_of_checked_range (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : 44 ≤ Fintype.card V)
    (h7 : 7 ≤ (countSet G).card) (h52 : (countSet G).card < 52)
    (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  by_cases hBig : t ≤ P.card
  · exact omission_of_high_enough G hBig
  · have hge : t-2 ≤ P.card := highVertices_card_ge_countSet_sub_two G
    have hmod : t%2 = 1 := by
      obtain ⟨k,hk⟩ := hOdd
      change t = 2*k+1 at hk
      omega
    have htP : P.card = t-2 ∨ (t%2=1 ∧ P.card=t-1) := by omega
    have hTle : t ≤ Fintype.card V := by
      change (Finset.univ.image (triangleCount G)).card ≤ Fintype.card V
      exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
    obtain ⟨e,he,hCap⟩ := exists_rank_profile_equiv G h7 h52
    obtain ⟨L1,L2,hd,hPL,hInd,hLow,hs,hpair,hCover⟩ :=
      exists_low_cover_of_canonical G hc (by omega) hshape
    obtain ⟨K,_,hK⟩ := exists_omission_in_checked_profile P L1 L2 (cutNbrs G) t
      (Fintype.card V) e h7 h52 (max_le hn hTle) htP hPL hd
      (fun _ _ h => G.irrefl (mem_cutNbrs.1 h)) he hCap hLow hs hpair hCover
    refine ⟨augmentOmit (cutNbrs G) (L1∪L2) K, ?_,hK⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := augmentOmit_sound (cutNbrs G) (L1∪L2) K
      (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hInd v hv
    exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
open Wowii384b.Marking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a large canonical graph with at most six count values, either the high
side of a maximum cut suffices or the many degree-two vertices do. -/
theorem canonical_omission_of_small_count (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : 44 ≤ Fintype.card V)
    (ht : (countSet G).card ≤ 6) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  have ht' : t ≤ 6 := ht
  by_cases hBig : t ≤ P.card
  · exact omission_of_high_enough G hBig
  · obtain ⟨L1,L2,hd,_,hind,hLow,_,_,hCover⟩ :=
      exists_low_cover_of_canonical G hc (by omega) hshape
    let L := L1 ∪ L2
    have hLc : L.card = L1.card+L2.card := card_union_of_disjoint hd
    have hL : (t+1)/2 ≤ L.card := by
      have hp : Fintype.card V - P.card - 1 ≤ L1.card + 2*L2.card := hCover
      omega
    have he : augmentOmit (cutNbrs G) L ∅ = L := by
      ext x
      simp only [augmentOmit,omitMarked,filter_empty, empty_union,omitLow,mem_filter,
        disjoint_empty_right,true_and]
      exact ⟨fun h => h.1, fun hx => ⟨hx,hLow x hx⟩⟩
    refine ⟨L,?_,hL⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haL,hbL⟩ := augmentOmit_sound (cutNbrs G) L ∅
      (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hind v (he.symm ▸ hv)
    rw [he] at haL hbL
    exact ⟨a,b,haL,hbL,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

theorem canonical_large_failure_diversity_ge_53 (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : 44 ≤ Fintype.card V)
    (ho : Odd (countSet G).card) (hfail : Fails G) : 53 ≤ (countSet G).card := by
  by_contra h
  by_cases h6 : (countSet G).card ≤ 6
  · exact hfail (canonical_omission_of_small_count G hc hshape hn h6)
  · have h52 : (countSet G).card < 52 := by
      obtain ⟨k,hk⟩ := ho
      omega
    exact hfail (canonical_omission_of_checked_range G hc hshape hn (by omega) h52 ho)

section RestrictedExistence
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- Either there is a canonical counterexample of order at most 43, or the
canonical counterexample has at least 53 different triangle counts. The
conjecture and the unrestricted order-43 bound are not asserted here. -/
theorem exists_restricted_canonical_failure (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card ∧
      (@Fintype.card X fX ≤ 43 ∨ 53 ≤ (@countSet X fX dX J).card) := by
  obtain ⟨X,fX,dX,J,hX,hXW,hJc,hJf,hJs,hJo⟩ := exists_canonical_odd_failure_of_failure G hc hn hfail
  refine ⟨X,fX,dX,J,hX,hXW,hJc,hJf,hJs,hJo,?_⟩
  by_cases h : @Fintype.card X fX ≤ 43
  · exact Or.inl h
  · exact Or.inr (@canonical_large_failure_diversity_ge_53 X fX dX J hJc hJs (by omega) hJo hJf)

end RestrictedExistence

end Wowii384b.Kernel

/- SPDX-License-Identifier: MIT -/

namespace Wowii384b.Bernoulli
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Trial (V : Type*) := V → Fin 100

/-- Uniformly ranging over all trials realizes independent marking of each
vertex with probability 63/100; no probability axioms are needed. -/
def marked (f : Trial V) : Finset V := univ.filter (fun v => (f v).val < 63)

omit [DecidableEq V] in
theorem mem_marked {f : Trial V} {v : V} : v ∈ marked f ↔ (f v).val < 63 := by
  simp [marked]

noncomputable def pattern (A B : Finset V) : Finset (Trial V) := by
  classical
  exact univ.filter (fun f => (∀ v ∈ A, (f v).val < 63) ∧ ∀ v ∈ B, 63 ≤ (f v).val)

theorem mem_pattern {A B : Finset V} {f : Trial V} :
    f ∈ pattern A B ↔ (∀ v ∈ A, (f v).val < 63) ∧ ∀ v ∈ B, 63 ≤ (f v).val := by
  classical
  simp [pattern]

/-- Exact count of trials that mark every vertex in A and do not mark any
vertex in B. Other coordinates independently range over all 100 digits. -/
theorem pattern_card (A B : Finset V) (hAB : Disjoint A B) :
    (pattern A B).card = 63^A.card * 37^B.card * 100^(Fintype.card V-A.card-B.card) := by
  classical
  let C (v : V) := if v ∈ A then 63 else if v ∈ B then 37 else 100
  let off (v : V) := if v ∈ B then 63 else 0
  have haB {x : V} (hA : x ∈ A) : x ∉ B := (Finset.disjoint_left.mp hAB) hA
  have hbA {x : V} (hB : x ∈ B) : x ∉ A := fun hx => haB hx hB
  have digit_lt (v : V) (z : Fin (C v)) : z.val + off v < 100 := by
    have hz := z.isLt
    by_cases ha : v ∈ A
    · have hb := haB ha
      simp [C,off,ha,hb] at hz ⊢
      omega
    · by_cases hb : v ∈ B
      · simp [C,off,ha,hb] at hz ⊢
        omega
      · simpa [C,off,ha,hb] using hz
  have rev_lt (f : pattern A B) (v : V) : (f.val v).val - off v < C v := by
    have hP := mem_pattern.mp f.prop
    by_cases ha : v ∈ A
    · simpa [C,off,ha,haB ha] using hP.1 v ha
    · by_cases hb : v ∈ B
      · have hlo := hP.2 v hb
        have hhi := (f.val v).isLt
        simp [C,off,ha,hb]
        omega
      · simp [C,off,ha,hb]
  let e : (∀ v : V, Fin (C v)) ≃ (pattern A B) := {
    toFun g := ⟨(fun v => ⟨(g v).val + off v, digit_lt v (g v)⟩), by
      apply mem_pattern.mpr
      constructor
      · intro v hv
        have hg := (g v).isLt
        simpa [C,off,hv,haB hv] using hg
      · intro v hv
        simp [off,hv]⟩
    invFun f v := ⟨(f.val v).val - off v, rev_lt f v⟩
    left_inv g := by
      funext v
      apply Fin.ext
      simp
    right_inv f := by
      apply Subtype.ext
      funext v
      apply Fin.ext
      have hOff : off v ≤ (f.val v).val := by
        by_cases hv : v ∈ B
        · simpa [off,hv] using (mem_pattern.mp f.prop).2 v hv
        · simp [off,hv]
      exact Nat.sub_add_cancel hOff }
  let R := (univ : Finset V) \ (A ∪ B)
  have hR : R.card = Fintype.card V-A.card-B.card := by
    change (univ \ (A ∪ B)).card = _
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint hAB]
    omega
  have part : A ∪ B ∪ R = univ := union_sdiff_of_subset (subset_univ _)
  have disj : Disjoint (A ∪ B) R := Finset.disjoint_left.mpr
    fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hprod :
      (∏ v : V,C v) = (∏ v ∈ A,C v) * (∏ v ∈ B,C v) * (∏ v ∈ R,C v) := by
    rw [← part,prod_union disj,prod_union hAB]
  have hA : (∏ v ∈ A,C v) = 63^A.card := by
    calc
      _ = ∏ _v ∈ A, (63 : ℕ) := prod_congr rfl fun v hv => by simp [C,hv]
      _ = _ := by simp
  have hB : (∏ v ∈ B,C v) = 37^B.card := by
    calc
      _ = ∏ _v ∈ B, (37 : ℕ) := prod_congr rfl fun v hv => by simp [C,hv,hbA hv]
      _ = _ := by simp
  have hR' : (∏ v ∈ R,C v) = 100^R.card := by
    calc
      _ = ∏ _v ∈ R, (100 : ℕ) := by
        apply prod_congr rfl
        intro v hv
        have h := (mem_sdiff.mp hv).2
        have ha : v ∉ A := fun ha => h (mem_union_left _ ha)
        have hb : v ∉ B := fun hb => h (mem_union_right _ hb)
        simp [C,ha,hb]
      _ = _ := by simp
  calc
    (pattern A B).card = Fintype.card (pattern A B) := (Fintype.card_coe _).symm
    _ = Fintype.card (∀ v : V, Fin (C v)) := Fintype.card_congr e.symm
    _ = ∏ v : V,C v := by simp [Fintype.card_pi]
    _ = _ := by rw [hprod,hA,hB,hR',hR]

#print axioms pattern_card
section LocalTrial

theorem mem_pattern_marks {A B : Finset V} {f : Trial V} :
    f ∈ pattern A B ↔ A ⊆ marked f ∧ Disjoint (marked f) B := by
  constructor
  · intro h
    obtain ⟨hA,hB⟩ := mem_pattern.mp h
    exact ⟨fun v hv => mem_marked.2 (hA v hv),
      Finset.disjoint_left.mpr fun v hv hb => (not_lt_of_ge (hB v hb)) (mem_marked.1 hv)⟩
  · rintro ⟨hA,hB⟩
    exact mem_pattern.mpr ⟨fun v hv => mem_marked.1 (hA hv),
      fun v hv => Nat.le_of_not_gt (fun h => (Finset.disjoint_left.mp hB) (mem_marked.2 h) hv)⟩

theorem mem_trial_one_missing {N : Finset V} {w y : V} {f : Trial V}
    (hy : y ∈ N) :
    f ∈ pattern (insert w (N.erase y)) {y} ↔
      w ∈ marked f ∧ N \ marked f = {y} := by
  classical
  constructor
  · intro h
    obtain ⟨hA,hD⟩ := mem_pattern_marks.mp h
    refine ⟨hA (mem_insert_self _ _),?_⟩
    ext v
    simp only [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hv,hvK⟩
      by_contra hne
      exact hvK (hA (mem_insert_of_mem (mem_erase.mpr ⟨hne,hv⟩)))
    · rintro rfl
      exact ⟨hy,fun hK => (Finset.disjoint_left.mp hD) hK (mem_singleton_self _)⟩
  · rintro ⟨hw,hd⟩
    have hyK : y ∉ marked f := (mem_sdiff.mp (hd.symm ▸ mem_singleton_self y)).2
    refine mem_pattern_marks.mpr ⟨?_ ,Finset.disjoint_left.mpr ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hw
      · obtain ⟨hvY,hvN⟩ := mem_erase.mp hv
        by_contra h
        exact hvY (mem_singleton.mp (hd ▸ mem_sdiff.mpr ⟨hvN,h⟩))
    · intro v hvK hv
      obtain rfl := mem_singleton.mp hv
      exact hyK hvK

noncomputable def goodTrial (N : Finset V) (w : V) : Finset (Trial V) := by
  classical
  exact univ.filter (fun f => w ∈ marked f ∧ 2 ≤ (N \ marked f).card)

theorem mem_goodTrial {N : Finset V} {w : V} {f : Trial V} :
    f ∈ goodTrial N w ↔ w ∈ marked f ∧ 2 ≤ (N \ marked f).card := by
  classical
  simp [goodTrial]

/-- Local success probability numerator, derived with an exact count of
the 100^n trials using the zero- and one-unmarked disjoint failure events. -/
theorem goodTrial_card (N : Finset V) (w : V) (hwN : w ∉ N) :
    (goodTrial N w).card =
      63*100^(Fintype.card V-1) -
        63^(N.card+1)*100^(Fintype.card V-(N.card+1)) -
        N.card*(63^N.card*37*100^(Fintype.card V-(N.card+1))) := by
  classical
  let M := pattern ({w} : Finset V) ∅
  let Z := pattern (insert w N) ∅
  let E := fun y => pattern (insert w (N.erase y)) {y}
  let O := N.biUnion E
  let A := goodTrial N w
  have memM {f : Trial V} : f ∈ M ↔ w ∈ marked f := by
    simp [M,mem_pattern_marks]
  have memZ {f : Trial V} : f ∈ Z ↔ w ∈ marked f ∧ N \ marked f = ∅ := by
    simp [Z,mem_pattern_marks,sdiff_eq_empty_iff_subset,insert_subset_iff]
  have memO {f : Trial V} : f ∈ O ↔ w ∈ marked f ∧ (N \ marked f).card = 1 := by
    constructor
    · intro hh
      obtain ⟨y,hy,hfy⟩ := mem_biUnion.mp hh
      obtain ⟨hw',he⟩ := (mem_trial_one_missing hy).mp hfy
      exact ⟨hw',by simp [he]⟩
    · rintro ⟨hw',hcard⟩
      obtain ⟨y,hy⟩ := card_eq_one.mp hcard
      have hyMem : y ∈ N \ marked f := hy.symm ▸ mem_singleton_self y
      have hy' : y ∈ N := (mem_sdiff.mp hyMem).1
      exact mem_biUnion.mpr ⟨y,hy',(mem_trial_one_missing hy').2 ⟨hw',hy⟩⟩
  have memA {f : Trial V} : f ∈ A ↔ w ∈ marked f ∧ 2 ≤ (N \ marked f).card :=
    mem_goodTrial
  have hu : M = (Z ∪ O) ∪ A := by
    ext f
    simp only [memM,mem_union,memZ,memO,memA,← card_eq_zero]
    constructor
    · intro hw'
      rcases Nat.eq_zero_or_pos (N \ marked f).card with h | h
      · exact Or.inl (Or.inl ⟨hw',h⟩)
      · by_cases hh : (N \ marked f).card = 1
        · exact Or.inl (Or.inr ⟨hw',hh⟩)
        · exact Or.inr ⟨hw',by omega⟩
    · rintro ((⟨hw',_⟩ | ⟨hw',_⟩) | ⟨hw',_⟩)
      all_goals exact hw'
  have dZO : Disjoint Z O := by
    apply Finset.disjoint_left.mpr
    intro f hZ hO
    have hz := (memZ.mp hZ).2
    have ho := (memO.mp hO).2
    simp [hz] at ho
  have dA : Disjoint (Z ∪ O) A := by
    apply Finset.disjoint_left.mpr
    intro f hz ha
    have hge := (memA.mp ha).2
    rcases mem_union.mp hz with hz | ho
    · simp [(memZ.mp hz).2] at hge
    · have h := (memO.mp ho).2
      omega
  have hMcard : M.card = 63*100^(Fintype.card V-1) := by
    change (pattern ({w} : Finset V) ∅).card = _
    rw [pattern_card _ _ (by simp)]
    simp
  have hZcard : Z.card = 63^(N.card+1)*100^(Fintype.card V-(N.card+1)) := by
    change (pattern (insert w N) ∅).card = _
    rw [pattern_card _ _ (by simp),card_insert_of_notMem hwN]
    simp
  have hOcard : O.card = N.card*(63^N.card*37*100^(Fintype.card V-(N.card+1))) := by
    have hp : (N : Set V).PairwiseDisjoint E := by
      intro y hy z hz hyz
      apply Finset.disjoint_left.mpr
      intro f hyf hzf
      have hy' := (mem_trial_one_missing hy).mp hyf
      have hz' := (mem_trial_one_missing hz).mp hzf
      exact hyz (Finset.singleton_injective (hy'.2.symm.trans hz'.2))
    change (N.biUnion E).card = _
    rw [card_biUnion hp]
    calc
      _ = ∑ y ∈ N, 63^N.card*37*100^(Fintype.card V-(N.card+1)) := by
        apply sum_congr rfl
        intro y hy
        have hD : Disjoint (insert w (N.erase y)) {y} := by
          apply Finset.disjoint_left.mpr
          intro a ha e
          have eq := mem_singleton.mp e
          subst a
          rcases mem_insert.mp ha with e | e
          · exact hwN (e ▸ hy)
          · exact notMem_erase _ _ e
        have hcard : (insert w (N.erase y)).card = N.card := by
          rw [card_insert_of_notMem (fun h => hwN (erase_subset _ _ h)),card_erase_of_mem hy]
          have nh := Finset.card_pos.mpr ⟨y,hy⟩
          omega
        change (pattern (insert w (N.erase y)) {y}).card = _
        rw [pattern_card _ _ hD,hcard,card_singleton,pow_one, ← Nat.sub_add_eq]
      _ = _ := by simp
  have hsum : M.card = Z.card + O.card + A.card := by
    rw [hu,card_union_of_disjoint dA,card_union_of_disjoint dZO]
  change A.card = _
  rw [hMcard,hZcard,hOcard] at hsum
  omega

/-- Integer numerator at the common denominator 100^12, for nominal
degrees d up to eleven. -/
def score (d : ℕ) : ℕ :=
  63*100^11 - 63^(d+1)*100^(11-d) - d*(63^d*37*100^(11-d))

theorem goodTrial_card_scaled (N : Finset V) (w : V) (hwN : w ∉ N)
    (hN : N.card ≤ 11) (hV : 12 ≤ Fintype.card V) :
    (goodTrial N w).card = score N.card * 100^(Fintype.card V-12) := by
  rw [goodTrial_card _ _ hwN]
  unfold score
  rw [show Fintype.card V-1 = 11+(Fintype.card V-12) by omega,
    show Fintype.card V-(N.card+1) = 11-N.card+(Fintype.card V-12) by omega]
  simp only [pow_add,Nat.sub_mul,Nat.mul_assoc]

end LocalTrial

#print axioms mem_trial_one_missing
#print axioms goodTrial_card
#print axioms goodTrial_card_scaled
section FirstMoment

def trialOmit (N : V → Finset V) (f : Trial V) : Finset V :=
  (marked f).filter (fun v => 2 ≤ (N v \ marked f).card)

theorem trialOmit_sound (N : V → Finset V) (f : Trial V) :
    ∀ v ∈ trialOmit N f,
      ∃ a b : V, a ∈ N v ∧ b ∈ N v ∧ a ≠ b ∧
        a ∉ trialOmit N f ∧ b ∉ trialOmit N f := by
  intro v hv
  have ht : 1 < (N v \ marked f).card := lt_of_lt_of_le (by decide) (mem_filter.mp hv).2
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card_iff_nontrivial.mp ht
  have ha' := mem_sdiff.mp (show a ∈ N v \ marked f from ha)
  have hb' := mem_sdiff.mp (show b ∈ N v \ marked f from hb)
  exact ⟨a,b,ha'.1,hb'.1,hab,fun h => ha'.2 (mem_filter.mp h).1,
    fun h => hb'.2 (mem_filter.mp h).1⟩

theorem actual_trial_card_lower (N : V → Finset V) (v : V) (d : ℕ)
    (hself : v ∉ N v) (hd : d ≤ (N v).card) (h11 : d ≤ 11) (hn : 12 ≤ Fintype.card V) :
    score d * 100^(Fintype.card V-12) ≤
      (Finset.univ.filter (fun f : Trial V => v ∈ trialOmit N f)).card := by
  classical
  obtain ⟨A,hAN,hAd⟩ := exists_subset_card_eq hd
  have hnom := goodTrial_card_scaled A v (fun h => hself (hAN h)) (hAd.symm ▸ h11) hn
  rw [hAd] at hnom
  rw [← hnom]
  apply Finset.card_le_card
  intro f hf
  obtain ⟨hM,hcount⟩ := mem_goodTrial.mp hf
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hM,?_⟩⟩
  refine hcount.trans (card_le_card ?_)
  intro x hx
  exact mem_sdiff.mpr ⟨hAN (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

theorem trialOmit_double_count (N : V → Finset V) :
    (∑ v : V, (Finset.univ.filter (fun f : Trial V => v ∈ trialOmit N f)).card) =
      ∑ f : Trial V, (trialOmit N f).card := by
  classical
  calc
    _ = ∑ v : V, ∑ f : Trial V, if v ∈ trialOmit N f then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      exact (Finset.sum_boole (R := ℕ) (fun f : Trial V => v ∈ trialOmit N f) univ).symm
    _ = ∑ f : Trial V, ∑ v : V, if v ∈ trialOmit N f then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro f _
      exact (Finset.card_eq_sum_ite (subset_univ (trialOmit N f))).symm

/-- A proved common-denominator integer inequality suffices for an actual
omission in one of the 100^n trials. -/
theorem exists_trial_omission_of_sum (N : V → Finset V) (d : V → ℕ) (b : ℕ)
    (hn : 12 ≤ Fintype.card V) (hs : ∀ v, v ∉ N v)
    (hd : ∀ v, d v ≤ (N v).card) (h11 : ∀ v, d v ≤ 11)
    (hnum : 100^12*b < ∑ v : V, score (d v)) :
    ∃ f : Trial V, b < (trialOmit N f).card := by
  classical
  let scale := 100^(Fintype.card V-12)
  have hScale : 0 < scale := by exact Nat.pow_pos (by decide : 0 < (100 : ℕ))
  have hbase : 100^12 * scale = 100^(Fintype.card V) := by
    change (100 : ℕ)^12 * 100^(Fintype.card V-12) = _
    rw [← pow_add,show 12+(Fintype.card V-12) = Fintype.card V by omega]
  have hTot : (Finset.univ : Finset (Trial V)).card = 100^(Fintype.card V) := by
    rw [card_univ,Fintype.card_pi]
    simp
  have hL : (Finset.univ : Finset (Trial V)).card * b <
      ∑ v : V, score (d v) * scale := by
    have hmul := Nat.mul_lt_mul_of_pos_right hnum hScale
    rw [Finset.sum_mul, Nat.mul_right_comm _ b, hbase, ← hTot] at hmul
    exact hmul
  have hlow : (∑ v : V, score (d v) * scale) ≤ ∑ v : V,
      (Finset.univ.filter (fun f : Trial V => v ∈ trialOmit N f)).card :=
    Finset.sum_le_sum fun v _ => actual_trial_card_lower N v (d v) (hs v) (hd v) (h11 v) hn
  rw [trialOmit_double_count] at hlow
  by_contra! hNot
  have hUpper : (∑ f : Trial V, (trialOmit N f).card) ≤ ∑ _f : Trial V, b :=
    Finset.sum_le_sum fun f _ => hNot f
  simp only [sum_const,nsmul_eq_mul] at hUpper
  exact (not_lt_of_ge (hlow.trans hUpper)) hL

end FirstMoment

#print axioms trialOmit_sound
#print axioms actual_trial_card_lower
#print axioms exists_trial_omission_of_sum
section LargeNumerics

def largeDegree (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 2 else
  if i ≤ 3 then 3 else if i ≤ 6 then 4 else if i ≤ 10 then 5 else if i ≤ 15 then 6 else
  if i ≤ 21 then 7 else if i ≤ 28 then 8 else if i ≤ 36 then 9 else if i ≤ 45 then 10 else 11

theorem largeDegree_eq_11 {i : ℕ} (h : 45 < i) : largeDegree i = 11 := by
  unfold largeDegree
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]

set_option maxRecDepth 12000 in
theorem largeDegree_small_le_actual :
    ∀ (i : Fin 46) (d : Fin 11), i.val ≤ d.val.choose 2 → largeDegree i.val ≤ d.val := by
  decide +kernel

theorem largeDegree_le_11 (i : ℕ) : largeDegree i ≤ 11 := by
  by_cases h : i < 46
  · have htab : ∀ j : Fin 46, largeDegree j.val ≤ 11 := by decide +kernel
    exact htab ⟨i,h⟩
  · rw [largeDegree_eq_11 (by omega)]

theorem largeDegree_le_actual (i d : ℕ) (hchoose : i ≤ d.choose 2) :
    largeDegree i ≤ d := by
  by_cases h : d < 11
  · have hchoose' := Nat.choose_le_choose 2 (show d ≤ 10 by omega)
    have ht : (10 : ℕ).choose 2 = 45 := by decide
    rw [ht] at hchoose'
    exact largeDegree_small_le_actual ⟨i,by omega⟩ ⟨d,h⟩ hchoose
  · exact (largeDegree_le_11 i).trans (by omega)

def totalScore (t : ℕ) : ℕ := ∑ i ∈ range t, score (largeDegree i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem totalScore_53 : 100^12*26 < totalScore 53 := by decide +kernel

theorem score_11_big : 100^12 < 2 * score 11 := by decide +kernel

theorem totalScore_odd_large (t : ℕ) (ht : 53 ≤ t) (hOdd : Odd t) :
    100^12*(((t+1)/2)-1) < totalScore t := by
  have step (m : ℕ) : 100^12*(26+m) < totalScore (53+2*m) := by
    induction m with
    | zero => exact totalScore_53
    | succ m ih =>
      have he : 53+2*(m+1) = (53+2*m)+1+1 := by omega
      change 100^12*(26+(m+1)) < totalScore (53+2*(m+1))
      rw [he]
      unfold totalScore
      rw [Finset.sum_range_succ,Finset.sum_range_succ,largeDegree_eq_11 (by omega),
        largeDegree_eq_11 (by omega)]
      change 100^12*(26+(m+1)) < totalScore (53+2*m) + score 11 + score 11
      rw [show 26+(m+1) = (26+m)+1 by omega,Nat.mul_add,Nat.mul_one]
      have h := Nat.add_lt_add ih score_11_big
      omega
  obtain ⟨u,hu⟩ := hOdd
  let m := u-26
  have hm : 53+2*m = t := by dsimp [m]; omega
  have hdiv : 26+m = (t+1)/2-1 := by omega
  simpa only [hm,hdiv] using step m

end LargeNumerics

#print axioms largeDegree_le_actual
#print axioms totalScore_53
#print axioms totalScore_odd_large
end Wowii384b.Bernoulli

namespace Wowii384b.Kernel
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_full_ranked_embedding (G : SimpleGraph V) :
    ∃ r : Fin (countSet G).card ↪ V, ∀ i, i.val ≤ triangleCount G (r i) := by
  classical
  let T := countSet G
  let s (i : Fin T.card) : ℕ := T.orderEmbOfFin rfl i
  have hs (i : Fin T.card) : i.val ≤ s i := finset_sorted_rank_ge T _ _
  have hm (i : Fin T.card) : ∃ v : V, triangleCount G v = s i := by
    have q : s i ∈ T := T.orderEmbOfFin_mem rfl i
    change s i ∈ Finset.univ.image (triangleCount G) at q
    obtain ⟨v,_,e⟩ := mem_image.mp q
    exact ⟨v,e⟩
  choose f hf using hm
  have hInj : Function.Injective f := by
    intro i j hij
    apply (T.orderEmbOfFin rfl).injective
    exact (hf i).symm.trans ((congrArg (triangleCount G) hij).trans (hf j))
  exact ⟨⟨f,hInj⟩, by intro i; change i.val ≤ triangleCount G (f i); rw [hf]; exact hs i⟩

/-- Odd diversity at least 53 admits an actual omission set, regardless of
canonical structure or connectedness. The high-diversity branch uses a
separate exact independent-trial argument. -/
theorem omission_of_large_odd_diversity (G : SimpleGraph V)
    (ht : 53 ≤ (countSet G).card) (ho : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let b := (t+1)/2-1
  have htN : t ≤ Fintype.card V := by
    change (Finset.univ.image (triangleCount G)).card ≤ Fintype.card V
    exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  have hn : 12 ≤ Fintype.card V := (show 12 ≤ 53 by decide).trans (ht.trans htN)
  obtain ⟨r,hr⟩ := exists_full_ranked_embedding G
  let d (v : V) : ℕ :=
    if h : v ∈ Set.range r then Bernoulli.largeDegree (Classical.choose h).val else 0
  have hRep (i : Fin t) : d (r i) = Bernoulli.largeDegree i.val := by
    let h : r i ∈ Set.range r := ⟨i,rfl⟩
    have hEq : Classical.choose h = i := r.injective (Classical.choose_spec h)
    unfold d
    rw [dif_pos h,hEq]
  have hd (v : V) : d v ≤ (cutNbrs G v).card := by
    by_cases h : v ∈ Set.range r
    · rw [show d v = Bernoulli.largeDegree (Classical.choose h).val by unfold d; rw [dif_pos h]]
      apply Bernoulli.largeDegree_le_actual
      have hR := hr (Classical.choose h)
      rw [Classical.choose_spec h] at hR
      exact hR.trans (triangleCount_le_choose_cutNbrs G v)
    · unfold d
      rw [dif_neg h]
      exact Nat.zero_le _
  have h11 (v : V) : d v ≤ 11 := by
    by_cases h : v ∈ Set.range r
    · unfold d
      rw [dif_pos h]
      exact Bernoulli.largeDegree_le_11 (Classical.choose h).val
    · unfold d
      rw [dif_neg h]
      exact Nat.zero_le _
  have hsum : Bernoulli.totalScore t ≤ ∑ v : V, Bernoulli.score (d v) := by
    have hMap : (∑ v ∈ (univ : Finset (Fin t)).map r, Bernoulli.score (d v)) =
        ∑ i : Fin t, Bernoulli.score (Bernoulli.largeDegree i.val) := by
      rw [Finset.sum_map]
      apply sum_congr rfl
      intro i _
      rw [hRep]
    unfold Bernoulli.totalScore
    rw [Finset.sum_range (fun i : ℕ => Bernoulli.score (Bernoulli.largeDegree i)), ← hMap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hnum : 100^12*b < ∑ v : V, Bernoulli.score (d v) :=
    (Bernoulli.totalScore_odd_large t ht ho).trans_le hsum
  obtain ⟨f,hf⟩ := Bernoulli.exists_trial_omission_of_sum (cutNbrs G) d b hn
    (fun v h => G.irrefl (mem_cutNbrs.1 h)) hd h11 hnum
  refine ⟨Bernoulli.trialOmit (cutNbrs G) f, ?_, ?_⟩
  · intro v hv
    obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := Bernoulli.trialOmit_sound (cutNbrs G) f v hv
    exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩
  · change b < _ at hf
    dsimp [b] at hf
    omega

section FinalBound

universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- Order-43 reduction for the original mathematical conjecture (expressed
by the equivalent exact omission inequality).
If a counterexample exists, one of order 3..43 exists. No exhaustion of
orders at most 43 or full proof of the conjecture is asserted. -/
theorem exists_canonical_failure_le_43 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 43 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hXW,hJc,hJf,hJs,hJo,hcases⟩ :=
    exists_restricted_canonical_failure G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_ ,hXW,hJc,hJf,hJs,hJo⟩
  rcases hcases with h | h
  · exact h
  · exact (hJf (@omission_of_large_odd_diversity X fX dX J h hJo)).elim

end FinalBound

#print axioms exists_full_ranked_embedding
#print axioms omission_of_large_odd_diversity
#print axioms exists_canonical_failure_le_43
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The standard 2-domination convention: every vertex outside D has two
distinct neighbors in D. -/
def TwoDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v ∉ D, ∃ a b : V, a ∈ D ∧ b ∈ D ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj v b

/-- Minimum cardinality of a standard 2-dominating set. The universe is
always a feasible set, so this infimum is attained. -/
noncomputable def gammaTwo (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, D.card = n ∧ TwoDominating G D}

/-- The exact natural bound (2n−t)/2 expresses floor(n−t/2). -/
noncomputable def catalogUpperBound (G : SimpleGraph V) : ℕ :=
  (2*Fintype.card V-(countSet G).card)/2

theorem gammaTwo_le_iff_omission (G : SimpleGraph V) :
    gammaTwo G ≤ catalogUpperBound G ↔
      ∃ S : Finset V, CanOmit G S ∧ ((countSet G).card+1)/2 ≤ S.card := by
  classical
  have ht : (countSet G).card ≤ Fintype.card V := by
    change (Finset.univ.image (triangleCount G)).card ≤ Fintype.card V
    exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  constructor
  · intro hMin
    have hw : {n : ℕ | ∃ D : Finset V, D.card = n ∧ TwoDominating G D}.Nonempty := by
      exact ⟨Fintype.card V,univ,card_univ,by simp [TwoDominating]⟩
    obtain ⟨D,hDc,hD⟩ := Nat.sInf_mem hw
    let S := Dᶜ
    have hDC : Sᶜ = D := by simp [S]
    refine ⟨S,(canOmit_compl_iff G S).2 ?_,(target_arithmetic _ _ _ (card_le_univ S) ht).2 ?_⟩
    · rw [hDC]
      exact hD
    · change Fintype.card V-S.card ≤ catalogUpperBound G
      rw [← card_compl,hDC,hDc]
      exact hMin
  · rintro ⟨S,hS,hc⟩
    have hD : TwoDominating G Sᶜ := (canOmit_compl_iff G S).1 hS
    have hMin : gammaTwo G ≤ Sᶜ.card := Nat.sInf_le ⟨Sᶜ,rfl,hD⟩
    rw [card_compl] at hMin
    exact hMin.trans ((target_arithmetic _ _ _ (card_le_univ S) ht).1 hc)

theorem fails_iff_gammaTwo_gt (G : SimpleGraph V) :
    Fails G ↔ catalogUpperBound G < gammaTwo G := by
  unfold Fails
  exact (not_congr (gammaTwo_le_iff_omission G).symm).trans not_le

section NumericCatalogueStatement
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- Literal order-43 reduction using the minimum 2-domination number in
the catalogue; no order <=43 family is claimed solved. -/
theorem exists_catalog_counterexample_le_43 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 43 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_43 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end NumericCatalogueStatement

#print axioms gammaTwo_le_iff_omission
#print axioms exists_catalog_counterexample_le_43
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

variable {V : Type*} [DecidableEq V]

/-- Success numerator when a genuine neighbor outside the marking pool is
known to stay unmarked. Here d includes that guaranteed neighbor. -/
def oneFixedNumerator (p d k : ℕ) : ℕ :=
  guardedChoose (p-1) k 1 - guardedChoose (p-d) k d

theorem card_nominal_one_unmarked (P Q : Finset V) (w : V) (k : ℕ)
    (hw : w ∈ P) (hQ : Q ⊆ P) (hwQ : w ∉ Q) :
    ((P.powersetCard k).filter (fun K => w ∈ K ∧ (Q \ K).Nonempty)).card =
      oneFixedNumerator P.card (Q.card+1) k := by
  classical
  let M := forced P {w} ∅ k
  let Z := forced P (insert w Q) ∅ k
  let A := (P.powersetCard k).filter (fun K => w ∈ K ∧ (Q \ K).Nonempty)
  have memM {K : Finset V} : K ∈ M ↔ K ∈ P.powersetCard k ∧ w ∈ K := by
    simp [M,mem_forced]
  have memZ {K : Finset V} : K ∈ Z ↔ K ∈ P.powersetCard k ∧ w ∈ K ∧ Q ⊆ K := by
    simp [Z,mem_forced,insert_subset_iff]
  have memA {K : Finset V} : K ∈ A ↔ K ∈ P.powersetCard k ∧ w ∈ K ∧ ¬ Q ⊆ K := by
    simp [A,sdiff_nonempty]
  have hu : M = Z ∪ A := by
    ext K
    simp only [memM,mem_union,memZ,memA]
    by_cases h : Q ⊆ K <;> simp [h]
  have hDis : Disjoint Z A := Finset.disjoint_left.mpr fun _ hZ hA =>
    (memA.mp hA).2.2 (memZ.mp hZ).2.2
  have hMcard : M.card = guardedChoose (P.card-1) k 1 := by
    change (forced P {w} ∅ k).card = _
    rw [forced_card _ _ _ _ (singleton_subset_iff.mpr hw) (by simp)]
    rw [union_empty,card_sdiff_of_subset (singleton_subset_iff.mpr hw),card_singleton]
  have hZcard : Z.card = guardedChoose (P.card-(Q.card+1)) k (Q.card+1) := by
    change (forced P (insert w Q) ∅ k).card = _
    rw [forced_card _ _ _ _ (insert_subset hw hQ) (by simp)]
    rw [union_empty,card_sdiff_of_subset (insert_subset hw hQ),card_insert_of_notMem hwQ]
  have hsum : M.card = Z.card + A.card := by rw [hu,card_union_of_disjoint hDis]
  rw [hMcard,hZcard] at hsum
  change A.card = _
  unfold oneFixedNumerator
  omega

/-- At least one genuinely unmarked neighbor allows the A(d) numerator.
The remaining d−1 nominal slots are padded as in the baseline count. -/
theorem actual_degree_one_fixed
    (P : Finset V) (N : V → Finset V) (w a : V) (d k : ℕ)
    (hw : w ∈ P) (hwN : w ∉ N w) (ha : a ∈ N w) (haP : a ∉ P)
    (hd : 1 ≤ d) (hDeg : d ≤ (N w).card) (hCap : d ≤ P.card) :
    oneFixedNumerator P.card d k ≤ ((P.powersetCard k).filter
      (fun K => w ∈ omitMarked N K)).card := by
  classical
  have hErase : d-1 ≤ ((N w).erase a).card := by
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq hErase
  have hwS : w ∉ S := fun h => hwN (erase_subset _ _ (hS h))
  obtain ⟨Q,hQP,hwQ,hQS,hPad⟩ := exists_nominal_neighbor_slots P S w hw hwS (by omega)
  have hNum := card_nominal_one_unmarked P Q w k hw hQP hwQ
  rw [hQS,hSc,show d-1+1 = d by omega] at hNum
  rw [← hNum]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨hKc,hwK,hQ⟩ := mem_filter.mp hK
  have hKP := (mem_powersetCard.mp hKc).1
  have he : 0 < (S \ K).card := (card_pos.mpr hQ).trans_le (hPad K hKP)
  obtain ⟨b,hb⟩ := card_pos.mp he
  obtain ⟨hbS,hbK⟩ := mem_sdiff.mp hb
  obtain ⟨hba,hbN⟩ := mem_erase.mp (hS hbS)
  have haK : a ∉ K := fun h => haP (hKP h)
  refine mem_filter.mpr ⟨hKc,mem_filter.mpr ⟨hwK,?_⟩⟩
  exact (Finset.one_lt_card_iff_nontrivial.mpr
    ⟨a,mem_sdiff.mpr ⟨ha,haK⟩,b,mem_sdiff.mpr ⟨hbN,hbK⟩,hba.symm⟩)

theorem actual_degree_two_fixed
    (P : Finset V) (N : V → Finset V) (w a b : V) (k : ℕ)
    (hw : w ∈ P) (ha : a ∈ N w) (hb : b ∈ N w) (hab : a ≠ b)
    (haP : a ∉ P) (hbP : b ∉ P) :
    guardedChoose (P.card-1) k 1 ≤ ((P.powersetCard k).filter
      (fun K => w ∈ omitMarked N K)).card := by
  classical
  have hMcard : (forced P {w} ∅ k).card = guardedChoose (P.card-1) k 1 := by
    rw [forced_card _ _ _ _ (singleton_subset_iff.mpr hw) (by simp)]
    rw [union_empty,card_sdiff_of_subset (singleton_subset_iff.mpr hw),card_singleton]
  rw [← hMcard]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨hK',hAw,_⟩ := mem_forced.mp hK
  have hKP := (mem_powersetCard.mp hK').1
  refine mem_filter.mpr ⟨hK',mem_filter.mpr ⟨hAw (mem_singleton_self _),?_⟩⟩
  exact (Finset.one_lt_card_iff_nontrivial.mpr
    ⟨a,mem_sdiff.mpr ⟨ha,fun h => haP (hKP h)⟩,
      b,mem_sdiff.mpr ⟨hb,fun h => hbP (hKP h)⟩,hab⟩)

#print axioms card_nominal_one_unmarked
#print axioms actual_degree_one_fixed
#print axioms actual_degree_two_fixed
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def triangleFamily (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  letI : DecidableRel G.Adj := Classical.decRel _
  (G.cliqueFinset 3).filter (v ∈ ·)

theorem mem_triangleFamily {G : SimpleGraph V} {v : V} {T : Finset V} :
    T ∈ triangleFamily G v ↔ G.IsNClique 3 T ∧ v ∈ T := by
  unfold triangleFamily
  simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff]

theorem triangleFamily_card (G : SimpleGraph V) (v : V) :
    (triangleFamily G v).card = triangleCount G v := rfl

theorem clique_triangle_lower (G : SimpleGraph V) (S : Finset V) (v : V)
    (hv : v ∈ S) (hS : G.IsClique (S : Set V)) :
    (S.card-1).choose 2 ≤ triangleCount G v := by
  classical
  rw [← card_erase_of_mem hv,← card_powersetCard,← triangleFamily_card]
  apply card_le_card_of_injOn (insert v)
  · intro T hT
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hT
    have hvT : v ∉ T := fun h => notMem_erase _ _ (hsub h)
    have hTS : insert v T ⊆ S := insert_subset hv (hsub.trans (erase_subset _ _))
    apply mem_triangleFamily.mpr
    refine ⟨⟨fun a ha b hb hab => hS (hTS ha) (hTS hb) hab,?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem hvT,hc]
  · intro A hA B hB e
    have ha : v ∉ A := fun ha => notMem_erase _ _ ((mem_powersetCard.mp hA).1 ha)
    have hb : v ∉ B := fun hb => notMem_erase _ _ ((mem_powersetCard.mp hB).1 hb)
    have ee := congrArg (fun T : Finset V => T.erase v) e
    rwa [erase_insert ha,erase_insert hb] at ee

/-- At saturation of the triangle-vs-neighbor-pairs bound, every pair of
neighbors is adjacent, hence the closed neighborhood is a clique. -/
theorem closed_clique_of_triangle_cap (G : SimpleGraph V) (v : V)
    (hEq : triangleCount G v = (cutNbrs G v).card.choose 2) :
    G.IsClique (↑(insert v (cutNbrs G v)) : Set V) := by
  classical
  let A := triangleFamily G v
  let B := (cutNbrs G v).powersetCard 2
  have hmap : Set.MapsTo (fun T : Finset V => T.erase v) A B := by
    intro T hT
    obtain ⟨ht,hv⟩ := mem_triangleFamily.1 hT
    apply mem_powersetCard.mpr
    refine ⟨?_,by rw [card_erase_of_mem hv,ht.card_eq]⟩
    intro a ha
    obtain ⟨hne,haT⟩ := mem_erase.mp ha
    exact mem_cutNbrs.2 (ht.isClique hv haT hne.symm)
  have hinj : Set.InjOn (fun T : Finset V => T.erase v) A := by
    intro T hT U hU h
    calc
      T = insert v (T.erase v) := (insert_erase (mem_triangleFamily.1 hT).2).symm
      _ = insert v (U.erase v) := congrArg (insert v) h
      _ = U := insert_erase (mem_triangleFamily.1 hU).2
  have hCard : B.card ≤ A.card := by
    change ((cutNbrs G v).powersetCard 2).card ≤ (triangleFamily G v).card
    rw [card_powersetCard,triangleFamily_card,hEq]
  have hSurj := Finset.surjOn_of_injOn_of_card_le _ hmap hinj hCard
  intro a ha b hb hab
  change a ∈ insert v (cutNbrs G v) at ha
  change b ∈ insert v (cutNbrs G v) at hb
  rcases mem_insert.mp ha with rfl | ha
  · rcases mem_insert.mp hb with rfl | hb
    · exact (hab rfl).elim
    · exact mem_cutNbrs.1 hb
  rcases mem_insert.mp hb with rfl | hb
  · exact (mem_cutNbrs.1 ha).symm
  have hPair : ({a,b} : Finset V) ∈ B := by
    apply mem_powersetCard.mpr
    exact ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [hab]⟩
  obtain ⟨T,hT,he⟩ := hSurj hPair
  have haT : a ∈ T := (mem_erase.mp (he.symm ▸ mem_insert_self _ _)).2
  have hbT : b ∈ T := (mem_erase.mp (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
  exact (mem_triangleFamily.1 hT).1.isClique haT hbT hab

/-- For distinct incidence counts, a saturated rank-i neighborhood occupies
at least degree(v)+1 of the slots from rank i upward. -/
theorem triangle_cap_rank_capacity (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) (v : V)
    (i : Fin (countSet G).card)
    (hr : triangleCount G v = (countSet G).orderEmbOfFin rfl i)
    (hEq : triangleCount G v = (cutNbrs G v).card.choose 2) :
    (cutNbrs G v).card+1 ≤ (countSet G).card-i.val := by
  classical
  let C := insert v (cutNbrs G v)
  let T := countSet G
  let f (j : Fin i.val) : ℕ := T.orderEmbOfFin rfl ⟨j.val,j.isLt.trans i.isLt⟩
  let D : Finset ℕ := univ.image f
  have hCcard : C.card = (cutNbrs G v).card+1 := by
    have hv : v ∉ cutNbrs G v := fun h => G.irrefl (mem_cutNbrs.1 h)
    exact card_insert_of_notMem hv
  have hDcard : D.card = i.val := by
    have hinj : Function.Injective f := by
      intro a b h
      have he := (T.orderEmbOfFin rfl).injective h
      exact Fin.ext (congrArg (fun x : Fin T.card => x.val) he)
    dsimp [D]
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hDsub : D ⊆ T := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact T.orderEmbOfFin_mem rfl _
  have hCsub : C.image (triangleCount G) ⊆ T := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have hDis : Disjoint (C.image (triangleCount G)) D := Finset.disjoint_left.mpr (by
    intro k hkC hkD
    obtain ⟨x,hx,hex⟩ := mem_image.mp hkC
    obtain ⟨j,_,hej⟩ := mem_image.mp hkD
    have hxC := clique_triangle_lower G C x hx (closed_clique_of_triangle_cap G v hEq)
    rw [hCcard,show (cutNbrs G v).card + 1-1 = (cutNbrs G v).card by omega,← hEq,hex] at hxC
    have hjf : f j < triangleCount G v := by
      rw [hr]
      exact (T.orderEmbOfFin rfl).strictMono
        (show (⟨j.val,j.isLt.trans i.isLt⟩ : Fin T.card) < i from j.isLt)
    omega)
  have hUnion := card_le_card (union_subset hCsub hDsub)
  rw [card_union_of_disjoint hDis,card_image_of_injective _ hInj,hCcard,hDcard] at hUnion
  change _ ≤ (countSet G).card at hUnion
  omega

theorem rank_36_degree_ge_10 (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) (v : V)
    (i : Fin (countSet G).card) (hi : i.val = 36)
    (hr : triangleCount G v = (countSet G).orderEmbOfFin rfl i)
    (ht : (countSet G).card ≤ 45) :
    10 ≤ (cutNbrs G v).card := by
  have hlow : 36 ≤ triangleCount G v := hi ▸ (hr.symm ▸ finset_sorted_rank_ge (countSet G) i.val i.isLt)
  have hc := triangleCount_le_choose_cutNbrs G v
  by_contra hdeg
  have h9 : (cutNbrs G v).card ≤ 9 := by omega
  have hexact : (cutNbrs G v).card = 9 := by
    by_contra hh
    have h8 : (cutNbrs G v).card ≤ 8 := by omega
    have hx := Nat.choose_le_choose 2 h8
    have h28 : (8 : ℕ).choose 2 = 28 := by decide
    rw [h28] at hx
    omega
  have hEq : triangleCount G v = (cutNbrs G v).card.choose 2 := by
    rw [hexact] at hc ⊢
    have h36 : (9 : ℕ).choose 2 = 36 := by decide
    rw [h36] at hc ⊢
    omega
  have hcap := triangle_cap_rank_capacity G hInj v i hr hEq
  rw [hexact,hi] at hcap
  omega

#print axioms clique_triangle_lower
#print axioms closed_clique_of_triangle_cap
#print axioms triangle_cap_rank_capacity
#print axioms rank_36_degree_ge_10
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem exists_omission_of_profile_score
    (P L1 L2 : Finset V) (N : V → Finset V) (t n k : ℕ) (e : Fin P.card ≃ P)
    (hge : t-2 ≤ P.card) (hh2 : 2 ≤ P.card) (hhalf : P.card-1 ≤ 2*k)
    (hscore : P.card.choose k * (((t+1)/2)-1) < baselineScore t P.card n k)
    (hPL : Disjoint P (L1 ∪ L2)) (h12 : Disjoint L1 L2)
    (hself : ∀ v ∈ P, v ∉ N v)
    (hDeg : ∀ i : Fin P.card, profileDegree t i.val ≤ (N (e i).val).card)
    (hCap : ∀ i : Fin P.card, profileDegree t i.val ≤ P.card-1)
    (hLow : ∀ v ∈ L1 ∪ L2, 2 ≤ (N v).card)
    (h1 : ∀ v ∈ L1, (P ∩ N v).card ≤ 2)
    (h2 : ∀ v ∈ L2, (P ∩ N v).card ≤ 1)
    (hCover : n-P.card-1 ≤ L1.card + 2*L2.card) :
    ∃ K ∈ P.powersetCard k,
      (t+1)/2 ≤ (augmentOmit N (L1∪L2) K).card := by
  classical
  let h := P.card
  let d (v : V) := if hv : v ∈ P then profileDegree t (e.symm ⟨v,hv⟩).val else 0
  let r (v : V) := if v ∈ L1 then 2 else 1
  have hsumHigh : (∑ v ∈ P, nominalNumerator h (d v) k) =
      ((List.range (t-2)).map (fun i => nominalNumerator h (rankDegree (i+2)) k)).sum +
        (h-(t-2))*nominalNumerator h 3 k := by
    rw [← Finset.sum_coe_sort, ← sum_profileDegree t h k hge]
    apply Fintype.sum_equiv e.symm
    intro v
    simp [d,v.prop]
  have hsumLow :
      (n-h-1)*(h-2).choose k ≤ ∑ v ∈ L1 ∪ L2, (h-r v).choose k := by
    rw [Finset.sum_union h12]
    have hL1 : (∑ v ∈ L1, (h-r v).choose k) = L1.card*((h-2).choose k) := by
      calc
      _ = ∑ _v ∈ L1, (h-2).choose k := sum_congr rfl (fun v hv => by simp [r,hv])
      _ = _ := by simp
    have hL2 : (∑ v ∈ L2, (h-r v).choose k) = L2.card*((h-1).choose k) := by
      calc
      _ = ∑ _v ∈ L2, (h-1).choose k := sum_congr rfl (fun v hv => by
        have hnL : v ∉ L1 := fun hl => (Finset.disjoint_left.mp h12) hl hv
        simp [r,hnL])
      _ = _ := by simp
    rw [hL1,hL2]
    calc
      _ ≤ (L1.card+2*L2.card)*(h-2).choose k := Nat.mul_le_mul_right _ hCover
      _ = L1.card*(h-2).choose k + L2.card*(2*(h-2).choose k) := by
        simp only [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm 2 L2.card]
      _ ≤ _ := Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (pair_bonus_dominates h k hh2 hhalf)) _
  have hbound : h.choose k * (((t+1)/2)-1) <
      (∑ v ∈ P, nominalNumerator h (d v) k) + ∑ v ∈ L1 ∪ L2, (h-r v).choose k := by
    refine hscore.trans_le ?_
    rw [hsumHigh]
    unfold baselineScore
    exact Nat.add_le_add_left hsumLow _
  obtain ⟨K,hK,hgt⟩ := exists_augmented_omission_of_sum P (L1∪L2) N d r k (((t+1)/2)-1)
    hPL hself (fun v hv => by simpa [d,hv] using hDeg (e.symm ⟨v,hv⟩))
    (fun v hv => by simpa [d,hv] using hCap (e.symm ⟨v,hv⟩)) hLow
    (fun v hv => by
      by_cases hv1 : v ∈ L1
      · simpa [r,hv1] using h1 v hv1
      · simpa [r,hv1] using h2 v ((mem_union.mp hv).resolve_left hv1))
    hbound
  exact ⟨K,hK,by omega⟩


def order43K (t h : ℕ) : ℕ :=
  if t = 41 ∧ h = 39 then 24 else baselineK h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem order43FastTable :
    ∀ (t : Fin 43) (extra : Bool), 7 ≤ t.val → t.val % 2 = 1 →
      let h := baselineH t.val extra
      let k := order43K t.val h
      h-1 ≤ 2*k ∧
        fastChoose h k * (((t.val+1)/2)-1) < fastBaseline t.val h 43 k := by
  decide +kernel

theorem order43SmallDiversity_score (t h : ℕ)
    (ht7 : 7 ≤ t) (ht43 : t < 43) (hOdd : t % 2 = 1)
    (hh : h = t-2 ∨ h = t-1) :
    h-1 ≤ 2*(order43K t h) ∧
      h.choose (order43K t h)*(((t+1)/2)-1) < baselineScore t h 43 (order43K t h) := by
  have haux (b : Bool) (he : baselineH t b = h) :
      h-1 ≤ 2*(order43K t h) ∧
        h.choose (order43K t h)*(((t+1)/2)-1) < baselineScore t h 43 (order43K t h) := by
    have q := order43FastTable ⟨t,ht43⟩ b ht7 hOdd
    dsimp only at q
    simpa only [he,fastChoose_eq,fastBaseline_eq] using q
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))
#print axioms exists_omission_of_profile_score
#print axioms order43SmallDiversity_score
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph
open Wowii384b.Marking

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canonical_omission_of_small_count43 (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : 43 ≤ Fintype.card V)
    (ht : (countSet G).card ≤ 6) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  have ht' : t ≤ 6 := ht
  by_cases hBig : t ≤ P.card
  · exact omission_of_high_enough G hBig
  · obtain ⟨L1,L2,hd,_,hind,hLow,_,_,hCover⟩ :=
      exists_low_cover_of_canonical G hc (by omega) hshape
    let L := L1 ∪ L2
    have hLc : L.card = L1.card+L2.card := card_union_of_disjoint hd
    have hL : (t+1)/2 ≤ L.card := by
      have hp : Fintype.card V - P.card - 1 ≤ L1.card + 2*L2.card := hCover
      omega
    have he : augmentOmit (cutNbrs G) L ∅ = L := by
      ext x
      simp only [augmentOmit,omitMarked,filter_empty, empty_union,omitLow,mem_filter,
        disjoint_empty_right,true_and]
      exact ⟨fun h => h.1, fun hx => ⟨hx,hLow x hx⟩⟩
    refine ⟨L,?_,hL⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haL,hbL⟩ := augmentOmit_sound (cutNbrs G) L ∅
      (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hind v (he.symm ▸ hv)
    rw [he] at haL hbL
    exact ⟨a,b,haL,hbL,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩


theorem canonical_omission_order43_small_diversity (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : Fintype.card V = 43)
    (ht : (countSet G).card < 43) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  by_cases hSmall : t ≤ 6
  · exact canonical_omission_of_small_count43 G hc hshape hn.ge hSmall
  by_cases hBig : t ≤ P.card
  · exact omission_of_high_enough G hBig
  · have hge : t-2 ≤ P.card := highVertices_card_ge_countSet_sub_two G
    have hh2 : 2 ≤ P.card := by omega
    have hmod : t%2 = 1 := by
      obtain ⟨k,hk⟩ := hOdd
      change t = 2*k+1 at hk
      omega
    have htP : P.card = t-2 ∨ P.card=t-1 := by omega
    have hsc := order43SmallDiversity_score t P.card (by omega) ht hmod htP
    obtain ⟨e,he,hCap⟩ := exists_rank_profile_equiv G (by omega) (by omega)
    obtain ⟨L1,L2,hd,hPL,hInd,hLow,hs,hpair,hCover⟩ :=
      exists_low_cover_of_canonical G hc (by omega) hshape
    obtain ⟨K,_,hK⟩ := exists_omission_of_profile_score P L1 L2 (cutNbrs G) t
      (Fintype.card V) (order43K t P.card) e hge hh2 hsc.1
      (by simpa only [hn] using hsc.2) hPL hd
      (fun _ _ h => G.irrefl (mem_cutNbrs.1 h)) he hCap hLow hs hpair hCover
    refine ⟨augmentOmit (cutNbrs G) (L1∪L2) K, ?_,hK⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := augmentOmit_sound (cutNbrs G) (L1∪L2) K
      (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hInd v hv
    exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

theorem canonical_order43_failure_distinct (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : Fintype.card V = 43)
    (hOdd : Odd (countSet G).card) (hNot : Fails G) :
    (countSet G).card = 43 ∧ Function.Injective (triangleCount G) ∧
      ((highVertices G).card = 41 ∨ (highVertices G).card = 42) := by
  classical
  have htUp : (countSet G).card ≤ 43 := by
    rw [← hn]
    change (Finset.univ.image (triangleCount G)).card ≤ Fintype.card V
    exact card_image_le.trans (le_of_eq card_univ)
  have ht : (countSet G).card = 43 := by
    by_contra h
    exact hNot (canonical_omission_order43_small_diversity G hc hshape hn (by omega) hOdd)
  have htimg : (Finset.univ.image (triangleCount G)).card = (Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hinj := Finset.injOn_of_card_image_eq htimg
  have hge := highVertices_card_ge_countSet_sub_two G
  have hlt : (highVertices G).card < (countSet G).card := by
    by_contra h
    exact hNot (omission_of_high_enough G (by omega))
  exact ⟨ht,fun _ _ e => hinj (mem_univ _) (mem_univ _) e,by omega⟩

#print axioms canonical_omission_order43_small_diversity
#print axioms canonical_order43_failure_distinct
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem triangle_cap_capacity_prior (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) (v : V)
    (D : Finset ℕ) (hSub : D ⊆ countSet G) (hLo : ∀ i ∈ D, i < triangleCount G v)
    (hEq : triangleCount G v = (cutNbrs G v).card.choose 2) :
    (cutNbrs G v).card + 1 + D.card ≤ (countSet G).card := by
  classical
  let C := insert v (cutNbrs G v)
  have hCard : C.card = (cutNbrs G v).card+1 :=
    card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h))
  have hIm : C.image (triangleCount G) ⊆ countSet G := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have hDis : Disjoint (C.image (triangleCount G)) D := Finset.disjoint_left.mpr (by
    intro k hk hd
    obtain ⟨x,hx,hex⟩ := mem_image.mp hk
    have hlt := hLo k hd
    have hl := clique_triangle_lower G C x hx (closed_clique_of_triangle_cap G v hEq)
    rw [hCard,show (cutNbrs G v).card+1-1 = (cutNbrs G v).card by omega,← hEq,hex] at hl
    omega)
  have hC := card_le_card (union_subset hIm hSub)
  rwa [card_union_of_disjoint hDis,card_image_of_injective _ hInj,hCard] at hC

theorem exists_sorted_high_counts (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) :
    ∃ e : Fin (highVertices G).card ≃ (highVertices G : Set V),
      StrictMono (fun i => triangleCount G (e i).val) := by
  classical
  let P := highVertices G
  let S := P.image (triangleCount G)
  have hS : S.card = P.card := card_image_of_injective _ hInj
  let f (v : (P : Set V)) : (S : Set ℕ) :=
    ⟨triangleCount G v.val,mem_image.mpr ⟨v.val,v.prop,rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_ ,?_⟩
    · intro x y h
      exact Subtype.ext (hInj (congrArg Subtype.val h))
    · intro x
      obtain ⟨v,hv,he⟩ := mem_image.mp x.prop
      exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  let ef := Equiv.ofBijective f hf
  let o := S.orderIsoOfFin hS
  let e := o.toEquiv.trans ef.symm
  have hx (i : Fin P.card) : triangleCount G (e i).val = S.orderEmbOfFin hS i := by
    exact congrArg Subtype.val (ef.apply_symm_apply (o i))
  exact ⟨e,fun i j h => by
    change triangleCount G (e i).val < triangleCount G (e j).val
    rw [hx,hx]
    exact (S.orderEmbOfFin hS).strictMono h⟩

theorem strictMono_fin_lower {n : ℕ} (f : Fin n → ℕ)
    (hf : StrictMono f) (b : ℕ) (h0 : ∀ x, b ≤ f x) :
    ∀ i : Fin n, b+i.val ≤ f i := by
  have sub (i : ℕ) (hi : i < n) : b+i ≤ f ⟨i,hi⟩ := by
    induction i with
    | zero => simpa using h0 ⟨0,hi⟩
    | succ i ih =>
      have hi' : i < n := by omega
      have h₁ := ih hi'
      have h₂ := hf (show (⟨i,hi'⟩ : Fin n) < ⟨i+1,hi⟩ from Fin.lt_def.mpr (Nat.lt_succ_self i))
      omega
  intro i
  exact sub i.val i.isLt

theorem high_pos_of_canonical (G : SimpleGraph V) (h : CanonicalShape G)
    {v : V} (hv : v ∈ highVertices G) : 0 < triangleCount G v := by
  rcases h with ⟨_,hp⟩ | ⟨z,w,_,_,_,_,huniq,hNbr⟩
  · exact hp v
  · by_contra hh
    have he : v = z := huniq v (by omega)
    have hSet : cutNbrs G z = {w} := by
      ext u
      rw [mem_cutNbrs,mem_singleton,hNbr]
    have hzC := mem_highVertices.1 hv
    rw [he,hSet,card_singleton] at hzC
    omega

/-- A high vertex lying in only one triangle must see the unique canonical
zero leaf; otherwise all its neighbors are the other two triangle vertices. -/
theorem high_count_one_has_fixed_low (G : SimpleGraph V) (h : CanonicalShape G)
    {v : V} (hv : v ∈ highVertices G) (hcnt : triangleCount G v = 1) :
    ∃ z : V, z ∉ highVertices G ∧ z ∈ cutNbrs G v := by
  classical
  have hC : (triangleFamily G v).card = 1 := (triangleFamily_card _ _).trans hcnt
  obtain ⟨T,hT⟩ := Finset.card_eq_one.mp hC
  have hsv : v ∈ T := (mem_triangleFamily.1 (hT.symm ▸ mem_singleton_self T)).2
  have htcard : T.card = 3 :=
    ((mem_triangleFamily.1 (hT.symm ▸ mem_singleton_self T)).1).card_eq
  have hKer {x : V} (e : (triangleKernel G).Adj v x) : x ∈ T.erase v := by
    obtain ⟨A,hA,ha,hx⟩ := e.2
    have hmem : A ∈ triangleFamily G v := mem_triangleFamily.2 ⟨hA,ha⟩
    rw [hT,mem_singleton] at hmem
    exact mem_erase.mpr ⟨e.1.ne.symm,hmem ▸ hx⟩
  have hNoKer : ¬ cutNbrs G v ⊆ T.erase v := by
    intro hsub
    have hle := card_le_card hsub
    rw [card_erase_of_mem hsv,htcard] at hle
    have h3 := mem_highVertices.1 hv
    omega
  rcases h with ⟨he,_⟩ | ⟨z,w,_,_,ezw,he,_,hNbr⟩
  · exfalso
    apply hNoKer
    intro x hx
    apply hKer
    rw [← he]
    exact mem_cutNbrs.1 hx
  · have hzP : z ∉ highVertices G := by
      intro hP
      have hSet : cutNbrs G z = {w} := by
        ext u
        rw [mem_cutNbrs,mem_singleton,hNbr]
      have hzC := mem_highVertices.1 hP
      rw [hSet,card_singleton] at hzC
      omega
    refine ⟨z,hzP,?_⟩
    by_contra hNo
    apply hNoKer
    intro x hx
    have edge := mem_cutNbrs.1 hx
    rw [he,SimpleGraph.sup_adj] at edge
    rcases edge with hk | hl
    · exact hKer hk
    · exfalso
      rw [SimpleGraph.edge_adj] at hl
      rcases hl.1 with ⟨hvz,_⟩ | ⟨_,hxz⟩
      · exact hzP (hvz ▸ hv)
      · exact hNo (hxz ▸ hx)

#print axioms triangle_cap_capacity_prior
#print axioms exists_sorted_high_counts
#print axioms high_count_one_has_fixed_low
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

def high42Index (one : Bool) (i : ℕ) : ℕ := i + (if one then 1 else 2)
def high42Degree (one : Bool) (i : ℕ) : ℕ :=
  if high42Index one i = 36 then 10 else rankDegree (high42Index one i)
def high42Weight (one : Bool) (i : ℕ) : ℕ :=
  if one = true ∧ i = 0 then oneFixedNumerator 42 (high42Degree one i) 26
  else nominalNumerator 42 (high42Degree one i) 26
def high42FastWeight (one : Bool) (i : ℕ) : ℕ :=
  if one = true ∧ i = 0 then fastGuarded 41 26 1 - fastGuarded (42-high42Degree one i) 26 (high42Degree one i)
  else fastNominal 42 (high42Degree one i) 26

theorem high42FastWeight_eq (one : Bool) (i : ℕ) :
    high42FastWeight one i = high42Weight one i := by
  simp [high42FastWeight,high42Weight,oneFixedNumerator,fastGuarded_eq,fastNominal_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem high42FastCert :
    ∀ one : Bool, fastChoose 42 26 * 21 <
      ((List.range 42).map (fun i => high42FastWeight one i)).sum := by decide +kernel

theorem high42Cert (one : Bool) :
    (42 : ℕ).choose 26 * 21 < ∑ i : Fin 42, high42Weight one i.val := by
  have h := high42FastCert one
  simp only [fastChoose_eq,high42FastWeight_eq] at h
  apply h.trans_le
  apply le_of_eq
  rw [← Finset.sum_range (fun i : ℕ => high42Weight one i)]
  generalize 42 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    exact List.sum_range_succ (high42Weight one) n

theorem high42Degree_cap :
    ∀ (one : Bool) (i : Fin 42), high42Degree one i.val ≤ 41 := by decide +kernel

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem high42_rank36_upgrade (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) (ht : (countSet G).card ≤ 43)
    (e : Fin 42 → (highVertices G : Set V)) (hMono : StrictMono (fun i => triangleCount G (e i).val))
    (i : Fin 42) (hi : 34 ≤ i.val) (hr : 36 ≤ triangleCount G (e i).val) :
    10 ≤ (cutNbrs G (e i).val).card := by
  classical
  let v := (e i).val
  change 10 ≤ (cutNbrs G v).card
  change 36 ≤ triangleCount G v at hr
  have hc := triangleCount_le_choose_cutNbrs G v
  by_contra hn
  have h9 : (cutNbrs G v).card ≤ 9 := by omega
  have hdeg : (cutNbrs G v).card = 9 := by
    by_contra hh
    have h8 : (cutNbrs G v).card ≤ 8 := by omega
    have hChoose := Nat.choose_le_choose 2 h8
    have h28 : (8 : ℕ).choose 2 = 28 := by decide
    rw [h28] at hChoose
    change 36 ≤ triangleCount G v at hr
    omega
  have hEq : triangleCount G v = (cutNbrs G v).card.choose 2 := by
    rw [hdeg] at hc ⊢
    have h36 : (9 : ℕ).choose 2 = 36 := by decide
    rw [h36] at hc ⊢
    change 36 ≤ triangleCount G v at hr
    omega
  let f (j : Fin 34) : ℕ := triangleCount G (e ⟨j.val,by have := j.isLt; omega⟩).val
  let D : Finset ℕ := univ.image f
  have hD : D.card = 34 := by
    have hinj : Function.Injective f := by
      intro a b h
      have H := hMono.injective h
      exact Fin.ext (congrArg (fun j : Fin 42 => j.val) H)
    dsimp [D]
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hDsub : D ⊆ countSet G := by
    intro k hk
    obtain ⟨j,_,hj⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(e ⟨j.val,by have := j.isLt; omega⟩).val,mem_univ _,hj⟩
  have hDlo (k : ℕ) (hk : k ∈ D) : k < triangleCount G v := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact hMono (show (⟨j.val,_⟩ : Fin 42) < i from Fin.lt_def.mpr (j.isLt.trans_le hi))
  have hBound := triangle_cap_capacity_prior G hInj v D hDsub hDlo hEq
  rw [hdeg,hD] at hBound
  omega

theorem order43_high42_omission (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hInj : Function.Injective (triangleCount G)) (ht : (countSet G).card = 43)
    (hP : (highVertices G).card = 42) :
    ∃ T : Finset V, CanOmit G T ∧ 22 ≤ T.card := by
  classical
  let P := highVertices G
  obtain ⟨e0,hMono0⟩ := exists_sorted_high_counts G hInj
  let e : Fin 42 ≃ (P : Set V) := (finCongr hP.symm).trans e0
  have hMono : StrictMono (fun i => triangleCount G (e i).val) := by
    intro i j h
    exact hMono0 (Fin.lt_def.mpr (show i.val < j.val from h))
  let one : Bool := decide (∃ v ∈ P, triangleCount G v = 1)
  have hMin (i : Fin 42) : (if one then 1 else 2) ≤ triangleCount G (e i).val := by
    have hp := high_pos_of_canonical G hshape (e i).prop
    by_cases hh : ∃ v ∈ P, triangleCount G v = 1
    · have heq : one = true := decide_eq_true hh
      simp [heq]
      omega
    · have heq : one = false := decide_eq_false hh
      have hn : triangleCount G (e i).val ≠ 1 := fun h => hh ⟨(e i).val,(e i).prop,h⟩
      simp [heq]
      omega
  have hRank (i : Fin 42) : high42Index one i.val ≤ triangleCount G (e i).val := by
    unfold high42Index
    rw [Nat.add_comm]
    exact strictMono_fin_lower _ hMono _ hMin i
  have hFirst (h : one = true) : triangleCount G (e 0).val = 1 := by
    have hSome : ∃ v ∈ P, triangleCount G v = 1 := of_decide_eq_true h
    obtain ⟨v,hv,hval⟩ := hSome
    let i : Fin 42 := e.symm ⟨v,hv⟩
    have hi : e i = ⟨v,hv⟩ := e.apply_symm_apply _
    have hri := hRank i
    rw [hi] at hri
    change high42Index one i.val ≤ triangleCount G v at hri
    rw [hval,high42Index,h] at hri
    have he : i = 0 := Fin.ext (by simp at hri; omega)
    rw [he] at hi
    exact (congrArg (fun x : (P : Set V) => triangleCount G x.val) hi).trans hval
  have hDeg (i : Fin 42) : high42Degree one i.val ≤ (cutNbrs G (e i).val).card := by
    unfold high42Degree
    by_cases hh : high42Index one i.val = 36
    · rw [if_pos hh]
      exact high42_rank36_upgrade G hInj ht.le e hMono i
        (by
          unfold high42Index at hh
          have hb : (if one then 1 else 2 : ℕ) ≤ 2 := by cases one <;> decide
          omega) (hh ▸ hRank i)
    · rw [if_neg hh]
      apply rank_degree_lower _ _ (by unfold high42Index; cases one <;> simp <;> omega)
        (mem_highVertices.1 (e i).prop)
      exact (hRank i).trans (triangleCount_le_choose_cutNbrs G (e i).val)
  let B (v : V) : ℕ := if hv : v ∈ P then high42Weight one (e.symm ⟨v,hv⟩).val else 0
  have hW (v : V) (hv : v ∈ P) :
      B v ≤ ((P.powersetCard 26).filter (fun K => v ∈ omitMarked (cutNbrs G) K)).card := by
    let i := e.symm ⟨v,hv⟩
    have hi : e i = ⟨v,hv⟩ := e.apply_symm_apply _
    have hNom := hDeg i
    rw [hi] at hNom
    have hNo : v ∉ cutNbrs G v := fun h => G.irrefl (mem_cutNbrs.1 h)
    change (if _ : v ∈ P then _ else _) ≤ _
    rw [dif_pos hv]
    change high42Weight one i.val ≤ _
    unfold high42Weight
    by_cases hh : one = true ∧ i.val = 0
    · rw [if_pos hh]
      have hEq : i = 0 := Fin.ext hh.2
      have hVal := hFirst hh.1
      rw [← hEq,hi] at hVal
      obtain ⟨z,hzP,hzN⟩ := high_count_one_has_fixed_low G hshape hv hVal
      have hpc : P.card = 42 := hP
      have hCap : high42Degree one i.val ≤ P.card :=
        (high42Degree_cap one i).trans (by omega)
      simpa only [hpc] using actual_degree_one_fixed P (cutNbrs G) v z (high42Degree one i.val) 26
        hv hNo hzN hzP (by simp [high42Degree,high42Index,hh.1,hh.2,rankDegree]) hNom hCap
    · rw [if_neg hh]
      have hpc : P.card = 42 := hP
      have hCap : high42Degree one i.val ≤ P.card-1 :=
        (high42Degree_cap one i).trans (by omega)
      simpa only [hpc] using actual_degree_baseline P (cutNbrs G) v (high42Degree one i.val) 26
        hv hNo hNom hCap
  have hsum : (∑ v ∈ P, B v) = ∑ i : Fin 42, high42Weight one i.val := by
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv e.symm
    intro x
    exact dif_pos x.prop
  have hnum : (P.powersetCard 26).card*21 < ∑ v ∈ P, B v := by
    rw [card_powersetCard,hP,hsum]
    exact high42Cert one
  obtain ⟨K,_,hK⟩ := exists_omission_gt_of_lower_bounds P (P.powersetCard 26)
    (omitMarked (cutNbrs G))
    (fun K hK => (omitMarked_subset _ _).trans (mem_powersetCard.mp hK).1) 21 B hW hnum
  refine ⟨omitMarked (cutNbrs G) K,?_ ,hK⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := omitMarked_sound (cutNbrs G) K v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

#print axioms high42_rank36_upgrade
#print axioms order43_high42_omission
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

def rescueCondition (N : V → Finset V) (w c : V) (K : Finset V) : Prop :=
  w ∈ K ∧ c ∈ K ∧ (N w \ K).card = 1

instance (N : V → Finset V) (w c : V) : DecidablePred (rescueCondition N w c) :=
  fun K => inferInstanceAs (Decidable (w ∈ K ∧ c ∈ K ∧ (N w \ K).card = 1))

noncomputable def plusRescue (N : V → Finset V) (L : Finset V) (w c : V) (K : Finset V) :
    Finset V := by
  classical
  exact if rescueCondition N w c K then insert w (augmentOmit N L K) else augmentOmit N L K

theorem augment_subset_plusRescue (N : V → Finset V) (L : Finset V) (w c : V) (K : Finset V) :
    augmentOmit N L K ⊆ plusRescue N L w c K := by
  classical
  unfold plusRescue
  split
  · exact subset_insert _ _
  · exact fun _ h => h

/-- Rescue a single ordinary marked vertex with exactly one unmarked neighbor.
The designated simultaneously marked sponsor is itself rejected, so remains
retained. No previously omitted vertex needed the rescued marked vertex. -/
theorem plusRescue_sound
    (N : V → Finset V) (P L K : Finset V) (w c : V)
    (_hKP : K ⊆ P) (hPL : Disjoint P L) (hcP : c ∈ P)
    (hwc : w ≠ c) (hcN : c ∈ N w) (hLink : N c ⊆ insert w (N w)) (hNoLow : N w ⊆ P)
    (hSym : ∀ a b : V, a ∈ N b → b ∈ N a)
    (hInd : ∀ a ∈ L, ∀ b ∈ L, a ∉ N b) :
    ∀ v ∈ plusRescue N L w c K,
      ∃ a b : V, a ∈ N v ∧ b ∈ N v ∧ a ≠ b ∧
        a ∉ plusRescue N L w c K ∧ b ∉ plusRescue N L w c K := by
  classical
  by_cases hr : rescueCondition N w c K
  · have hwK := hr.1
    have hcK := hr.2.1
    have hSub : N c \ K ⊆ N w \ K := by
      intro a ha
      obtain ⟨hac,haK⟩ := mem_sdiff.mp ha
      rcases mem_insert.mp (hLink hac) with h | h
      · exact (haK (h.symm ▸ hwK)).elim
      · exact mem_sdiff.mpr ⟨h,haK⟩
    have hcReject : c ∉ omitMarked N K := by
      intro h
      have hle := Finset.card_le_card hSub
      have htwo := (mem_filter.mp h).2
      rw [hr.2.2] at hle
      omega
    have hcKeep : c ∉ insert w (augmentOmit N L K) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hwc h.symm
      · rcases mem_union.mp h with h | h
        · exact hcReject h
        · exact (Finset.disjoint_left.mp hPL) hcP (mem_filter.mp h).1
    rw [plusRescue,if_pos hr]
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · obtain ⟨a,ha⟩ := card_pos.mp (hr.2.2.symm ▸ (show 0 < 1 by decide))
      obtain ⟨haN,haK⟩ := mem_sdiff.mp ha
      refine ⟨a,c,haN,?_ ,fun h => haK (h.symm ▸ hcK),?_ ,hcKeep⟩
      · exact hcN
      · intro h
        rcases mem_insert.mp h with h | h
        · exact haK (h.symm ▸ hwK)
        · rcases mem_union.mp h with h | h
          · exact haK (omitMarked_subset _ _ h)
          · exact (Finset.disjoint_left.mp hPL) (hNoLow haN) (mem_filter.mp h).1
    · rcases mem_union.mp hv with hv | hv
      · obtain ⟨a,b,ha,hb,hab,haK,hbK⟩ := omitMarked_sound_unmarked N K v hv
        have hKeep {x : V} (hxN : x ∈ N v) (hxK : x ∉ K) :
            x ∉ insert w (augmentOmit N L K) := by
          intro h
          rcases mem_insert.mp h with h | h
          · exact hxK (h.symm ▸ hwK)
          · rcases mem_union.mp h with h | h
            · exact hxK (omitMarked_subset _ _ h)
            · exact (Finset.disjoint_left.mp (mem_filter.mp h).2.1) (hSym _ _ hxN)
                (omitMarked_subset _ _ hv)
        exact ⟨a,b,ha,hb,hab,hKeep ha haK,hKeep hb hbK⟩
      · obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ :=
          augmentOmit_sound N L K hSym hInd v (mem_union_right _ hv)
        have hd := (mem_filter.mp hv).2.1
        have hkee {x : V} (hxN : x ∈ N v) (hxO : x ∉ augmentOmit N L K) :
            x ∉ insert w (augmentOmit N L K) := by
          intro h
          rcases mem_insert.mp h with h | h
          · exact (Finset.disjoint_left.mp hd) hxN (h.symm ▸ hwK)
          · exact hxO h
        exact ⟨a,b,ha,hb,hab,hkee ha haO,hkee hb hbO⟩
  · rw [plusRescue,if_neg hr]
    exact augmentOmit_sound N L K hSym hInd

def rescueNumerator (p d k : ℕ) : ℕ :=
  (d-1)*guardedChoose (p-(d+1)) k d

theorem card_rescueCondition (P : Finset V) (N : V → Finset V) (w c : V) (k : ℕ)
    (hw : w ∈ P) (hNoLow : N w ⊆ P) (hNoSelf : w ∉ N w) (hcN : c ∈ N w) :
    ((P.powersetCard k).filter (rescueCondition N w c)).card =
      rescueNumerator P.card (N w).card k := by
  classical
  let S := N w
  let E (y : V) := forced P (insert w (S.erase y)) {y} k
  have he : (P.powersetCard k).filter (rescueCondition N w c) = (S.erase c).biUnion E := by
    ext K
    constructor
    · intro h
      obtain ⟨hP,hwK,hcK,hcard⟩ := mem_filter.mp h
      obtain ⟨y,hy⟩ := card_eq_one.mp hcard
      have hym : y ∈ S \ K := hy.symm ▸ mem_singleton_self y
      obtain ⟨hyS,hyK⟩ := mem_sdiff.mp hym
      have hyc : y ≠ c := fun h => hyK (h.symm ▸ hcK)
      exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨hyc,hyS⟩,
        (mem_forced_one_missing hyS).2 ⟨hP,hwK,hy⟩⟩
    · intro h
      obtain ⟨y,hy,hE⟩ := mem_biUnion.mp h
      obtain ⟨hyc,hyS⟩ := mem_erase.mp hy
      obtain ⟨hP,hwK,he⟩ := (mem_forced_one_missing hyS).1 hE
      have hcK : c ∈ K := by
        by_contra hcK
        exact hyc (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨hcN,hcK⟩)).symm
      exact mem_filter.mpr ⟨hP,hwK,hcK,by change (S \ K).card = 1; simp [he]⟩
  have hE : (S.erase c : Set V).PairwiseDisjoint E := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro K hKa hKb
    have haS := (mem_erase.mp ha).2
    have hbS := (mem_erase.mp hb).2
    exact hab (Finset.singleton_injective
      (((mem_forced_one_missing haS).1 hKa).2.2.symm.trans ((mem_forced_one_missing hbS).1 hKb).2.2))
  rw [he,card_biUnion hE]
  have hi : insert w S ⊆ P := insert_subset hw hNoLow
  have hc (y : V) (hy : y ∈ S.erase c) :
      (E y).card = guardedChoose (P.card-(S.card+1)) k S.card := by
    have hyS := (mem_erase.mp hy).2
    have hAy : insert w (S.erase y) ⊆ P := insert_subset hw ((erase_subset _ _).trans hNoLow)
    have hAyD : Disjoint (insert w (S.erase y)) {y} := by
      apply Finset.disjoint_left.mpr
      intro a ha e
      have eq := mem_singleton.mp e
      subst a
      rcases mem_insert.mp ha with e | e
      · exact hNoSelf (cast (congrArg (fun u : V => u ∈ S) e) hyS)
      · exact notMem_erase _ _ e
    have hEU : insert w (S.erase y) ∪ {y} = insert w S := by
      ext a
      by_cases h : a = y
      · subst a
        simp [hyS]
      · simp [h]
    have hAx : (insert w (S.erase y)).card = S.card := by
      rw [card_insert_of_notMem (fun h => hNoSelf (erase_subset _ _ h)), card_erase_of_mem hyS]
      have hs : 0 < S.card := Finset.card_pos.mpr ⟨y,hyS⟩
      omega
    change (forced P (insert w (S.erase y)) {y} k).card = _
    rw [forced_card _ _ _ _ hAy hAyD,hEU,card_sdiff_of_subset hi,card_insert_of_notMem hNoSelf,hAx]
  calc
    _ = ∑ y ∈ S.erase c, guardedChoose (P.card-(S.card+1)) k S.card := sum_congr rfl hc
    _ = _ := by simp [rescueNumerator,card_erase_of_mem,show c ∈ S from hcN,S]

theorem augmented_rescue_marginal
    (P L : Finset V) (N : V → Finset V) (w c : V) (k : ℕ)
    (hw : w ∈ P) (hNoLow : N w ⊆ P) (hNoSelf : w ∉ N w) (hcN : c ∈ N w) :
    nominalNumerator P.card (N w).card k + rescueNumerator P.card (N w).card k ≤
      ((P.powersetCard k).filter (fun K => w ∈ plusRescue N L w c K)).card := by
  classical
  let A := (P.powersetCard k).filter (fun K => w ∈ K ∧ 2 ≤ (N w \ K).card)
  let B := (P.powersetCard k).filter (rescueCondition N w c)
  have hD : Disjoint A B := Finset.disjoint_left.mpr (by
    intro K hA hB
    have h₂ := (mem_filter.mp hA).2.2
    have h₁ := (mem_filter.mp hB).2.2.2
    omega)
  have hs : A ∪ B ⊆ (P.powersetCard k).filter (fun K => w ∈ plusRescue N L w c K) := by
    intro K hK
    rcases mem_union.mp hK with ha | hb
    · obtain ⟨hP,hwK,hc⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hP,augment_subset_plusRescue N L w c K
        (mem_union_left _ (mem_filter.mpr ⟨hwK,hc⟩))⟩
    · obtain ⟨hP,hgood⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hP,by simp [plusRescue,hgood]⟩
  have hA : A.card = nominalNumerator P.card (N w).card k :=
    card_nominal_success P (N w) w k hw hNoLow hNoSelf
  have hB : B.card = rescueNumerator P.card (N w).card k :=
    card_rescueCondition P N w c k hw hNoLow hNoSelf hcN
  rw [← hA, ← hB, ← card_union_of_disjoint hD]
  exact card_le_card hs

#print axioms plusRescue_sound
#print axioms card_rescueCondition
#print axioms augmented_rescue_marginal
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem positive_nonhigh_count_one (G : SimpleGraph V) (v : V)
    (hPos : 0 < triangleCount G v) (hLow : v ∉ highVertices G) :
    triangleCount G v = 1 := by
  have hl := pos_triangle_degree_ge_two G v hPos
  have hu : (cutNbrs G v).card < 3 := by
    by_contra h
    exact hLow (mem_highVertices.2 (by omega))
  have he : (cutNbrs G v).card = 2 := by omega
  have hc := triangleCount_le_choose_cutNbrs G v
  rw [he,show (2 : ℕ).choose 2 = 1 by decide] at hc
  omega

/-- The two low vertices in the residual 43/41 distinct case are the zero
leaf z and the degree-two vertex x with incidence count one. -/
theorem order43_high41_low_structure (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V = 43) (hP : (highVertices G).card = 41)
    (hInj : Function.Injective (triangleCount G)) :
    ∃ z x l a b : V, z ≠ x ∧ a ≠ b ∧ z ∉ highVertices G ∧ x ∉ highVertices G ∧
      l ∈ highVertices G ∧ a ∈ highVertices G ∧ b ∈ highVertices G ∧
      (highVertices G)ᶜ = {z,x} ∧
      cutNbrs G z = {l} ∧ cutNbrs G x = {a,b} ∧
      (∀ v ∈ highVertices G, 2 ≤ triangleCount G v) := by
  classical
  let P := highVertices G
  have hpc : P.card = 41 := hP
  have hCcard : Pᶜ.card = 2 := by rw [card_compl,hn,hpc]
  rcases hshape with ⟨_,hPos⟩ | ⟨z,l,hz0,_,eZL,_,hUnique,hZ⟩
  · exfalso
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hCcard
    have ha : a ∉ P := mem_compl.mp (he.symm ▸ mem_insert_self _ _)
    have hb : b ∉ P := mem_compl.mp (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    exact hab (hInj ((positive_nonhigh_count_one G a (hPos _) ha).trans
      (positive_nonhigh_count_one G b (hPos _) hb).symm))
  · have hZnb : cutNbrs G z = {l} := by
      ext v
      rw [mem_cutNbrs,mem_singleton,hZ]
    have hzP : z ∉ P := by
      intro h
      have hh := mem_highVertices.1 h
      rw [hZnb,card_singleton] at hh
      omega
    have hzC : z ∈ Pᶜ := mem_compl.2 hzP
    have hCerase : (Pᶜ.erase z).card = 1 := by rw [card_erase_of_mem hzC,hCcard]
    obtain ⟨x,hX⟩ := card_eq_one.mp hCerase
    have hxE : x ∈ Pᶜ.erase z := hX.symm ▸ mem_singleton_self _
    obtain ⟨hxz,hxP'⟩ := mem_erase.mp hxE
    have hxP : x ∉ P := mem_compl.mp hxP'
    have hPcompl : Pᶜ = {z,x} := by rw [← insert_erase hzC,hX]
    have hxPos : 0 < triangleCount G x := Nat.pos_of_ne_zero (fun hh => hxz (hUnique x hh))
    have hxCount := positive_nonhigh_count_one G x hxPos hxP
    have hdegX : (cutNbrs G x).card = 2 := by
      have hlo := pos_triangle_degree_ge_two G x hxPos
      have hhi : ¬ 3 ≤ (cutNbrs G x).card := fun h => hxP (mem_highVertices.2 h)
      omega
    obtain ⟨a,b,hab,hXnb⟩ := card_eq_two.mp hdegX
    obtain ⟨T,hT,hXT⟩ := (triangleCount_pos_iff G x).1 hxPos
    have hTsub : T.erase x ⊆ cutNbrs G x := by
      intro u hu
      obtain ⟨hun,huT⟩ := mem_erase.mp hu
      exact mem_cutNbrs.mpr (hT.isClique hXT huT hun.symm)
    have hTEq : T.erase x = cutNbrs G x := by
      apply Finset.eq_of_subset_of_card_le hTsub
      rw [hdegX,card_erase_of_mem hXT,hT.card_eq]
    have hzNo : z ∉ cutNbrs G x := by
      intro h
      have hZt := (mem_erase.mp (hTEq.symm ▸ h)).2
      have hZpos := (triangleCount_pos_iff G z).2 ⟨T,hT,hZt⟩
      omega
    have hNhigh : cutNbrs G x ⊆ P := by
      intro v hv
      by_contra h
      have hc : v ∈ ({z,x} : Finset V) := hPcompl ▸ mem_compl.2 h
      rcases mem_insert.mp hc with e | e
      · exact hzNo (e ▸ hv)
      · exact G.irrefl (mem_cutNbrs.1 (mem_singleton.mp e ▸ hv))
    have hlP : l ∈ P := by
      by_contra h
      have hc : l ∈ ({z,x} : Finset V) := hPcompl ▸ mem_compl.2 h
      rcases mem_insert.mp hc with e | e
      · exact eZL.ne e.symm
      · have he := mem_singleton.mp e
        exact hzNo (mem_cutNbrs.mpr (he ▸ eZL).symm)
    refine ⟨z,x,l,a,b,hxz.symm,hab,hzP,hxP,hlP,
      hNhigh (hXnb.symm ▸ mem_insert_self _ _),
      hNhigh (hXnb.symm ▸ mem_insert_of_mem (mem_singleton_self _)),hPcompl,hZnb,hXnb,?_⟩
    intro v hv
    have hPos : 0 < triangleCount G v := Nat.pos_of_ne_zero
      (fun h => hzP (hUnique v h ▸ hv))
    by_contra h
    have he : triangleCount G v = 1 := by omega
    exact hxP ((hInj (he.trans hxCount.symm)) ▸ hv)

#print axioms positive_nonhigh_count_one
#print axioms order43_high41_low_structure
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

def H41 (d : ℕ) : ℕ := nominalNumerator 41 d 26
def A41 (d : ℕ) : ℕ := oneFixedNumerator 41 d 26
def U41 : ℕ := guardedChoose 40 26 1
def R41 (d : ℕ) : ℕ := rescueNumerator 41 d 26

def AH41Fast (d : ℕ) : ℕ := fastGuarded 40 26 1 - fastGuarded (41-d) 26 d
def RH41Fast (d : ℕ) : ℕ := (d-1)*fastGuarded (41-(d+1)) 26 d
def G41A : ℕ := 1308804075
def G41U : ℕ := 1609344270
def G41R : ℕ := 1000000000
def G41D : ℕ := 6932368800

theorem AH41Fast_eq (d : ℕ) : AH41Fast d = A41 d := by
  simp [AH41Fast,A41,oneFixedNumerator,fastGuarded_eq]
theorem RH41Fast_eq (d : ℕ) : RH41Fast d = R41 d := by
  simp [RH41Fast,R41,rescueNumerator,fastGuarded_eq]

def d41 (i : ℕ) : ℕ := high42Degree false i

theorem d41_bounds : ∀ i : Fin 41, 3 ≤ d41 i.val ∧ d41 i.val ≤ 10 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem h41_fast_lower_gains :
    (∀ d : Fin 11, 3 ≤ d.val →
      fastNominal 41 d.val 26 + G41A ≤ AH41Fast d.val ∧
      fastNominal 41 d.val 26 + G41U ≤ fastGuarded 40 26 1 ∧
      fastNominal 41 d.val 26 + G41R ≤ fastNominal 41 12 26) ∧
    (∀ d : Fin 11, ∀ e : Fin 12, 3 ≤ d.val → d.val ≤ e.val →
      fastNominal 41 d.val 26 + G41R ≤ fastNominal 41 e.val 26 + RH41Fast e.val) ∧
    fastNominal 41 3 26 + G41D ≤ fastNominal 41 4 26 := by decide +kernel

theorem h41_lower_gains :
    (∀ d : Fin 11, 3 ≤ d.val →
      H41 d.val + G41A ≤ A41 d.val ∧ H41 d.val + G41U ≤ U41 ∧ H41 d.val + G41R ≤ H41 12) ∧
    (∀ d : Fin 11, ∀ e : Fin 12, 3 ≤ d.val → d.val ≤ e.val →
      H41 d.val + G41R ≤ H41 e.val + R41 e.val) ∧
    H41 3+G41D ≤ H41 4 := by
  simpa only [fastNominal_eq,AH41Fast_eq,RH41Fast_eq,fastGuarded_eq,H41,U41] using h41_fast_lower_gains

def H41Base : ℕ := ∑ i : Fin 41, H41 (d41 i.val)
def H41BaseFast : ℕ := ((List.range 41).map (fun i => fastNominal 41 (d41 i) 26)).sum

theorem H41BaseFast_eq : H41BaseFast = H41Base := by
  unfold H41BaseFast H41Base
  simp only [fastNominal_eq,H41]
  rw [← Finset.sum_range (fun i : ℕ => nominalNumerator 41 (d41 i) 26)]
  have hh (n : ℕ) :
      ((List.range n).map (fun i => nominalNumerator 41 (d41 i) 26)).sum =
        ∑ i ∈ range n, nominalNumerator 41 (d41 i) 26 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,← ih]
      exact List.sum_range_succ (fun i => nominalNumerator 41 (d41 i) 26) n
  exact hh 41

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem h41_fast_cert :
    fastChoose 41 26 * 21 < H41BaseFast + fastChoose 39 26 + G41D ∧
    fastChoose 41 26 * 21 < H41BaseFast + fastChoose 39 26 + 3*G41A ∧
    fastChoose 41 26 * 21 < H41BaseFast + fastChoose 39 26 + G41A + G41U + G41R := by decide +kernel

theorem h41_cert :
    (41 : ℕ).choose 26 * 21 < H41Base + (39 : ℕ).choose 26 + G41D ∧
    (41 : ℕ).choose 26 * 21 < H41Base + (39 : ℕ).choose 26 + 3*G41A ∧
    (41 : ℕ).choose 26 * 21 < H41Base + (39 : ℕ).choose 26 + G41A + G41U + G41R := by
  simpa only [fastChoose_eq,H41BaseFast_eq] using h41_fast_cert

#print axioms h41_fast_lower_gains
#print axioms h41_fast_cert
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem high_rank36_upgrade {m : ℕ} (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) (ht : (countSet G).card ≤ 43)
    (e : Fin m → (highVertices G : Set V)) (hMono : StrictMono (fun i => triangleCount G (e i).val))
    (i : Fin m) (hi : 34 ≤ i.val) (hr : 36 ≤ triangleCount G (e i).val) :
    10 ≤ (cutNbrs G (e i).val).card := by
  classical
  let v := (e i).val
  change 10 ≤ (cutNbrs G v).card
  change 36 ≤ triangleCount G v at hr
  have hc := triangleCount_le_choose_cutNbrs G v
  by_contra hn
  have h9 : (cutNbrs G v).card ≤ 9 := by omega
  have hdeg : (cutNbrs G v).card = 9 := by
    by_contra hh
    have h8 : (cutNbrs G v).card ≤ 8 := by omega
    have hChoose := Nat.choose_le_choose 2 h8
    have h28 : (8 : ℕ).choose 2 = 28 := by decide
    rw [h28] at hChoose
    change 36 ≤ triangleCount G v at hr
    omega
  have hEq : triangleCount G v = (cutNbrs G v).card.choose 2 := by
    rw [hdeg] at hc ⊢
    have h36 : (9 : ℕ).choose 2 = 36 := by decide
    rw [h36] at hc ⊢
    change 36 ≤ triangleCount G v at hr
    omega
  let f (j : Fin 34) : ℕ := triangleCount G (e ⟨j.val,by have := j.isLt; omega⟩).val
  let D : Finset ℕ := univ.image f
  have hD : D.card = 34 := by
    have hinj : Function.Injective f := by
      intro a b h
      have H := hMono.injective h
      exact Fin.ext (congrArg (fun j : Fin m => j.val) H)
    dsimp [D]
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hDsub : D ⊆ countSet G := by
    intro k hk
    obtain ⟨j,_,hj⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(e ⟨j.val,by have := j.isLt; omega⟩).val,mem_univ _,hj⟩
  have hDlo (k : ℕ) (hk : k ∈ D) : k < triangleCount G v := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact hMono (show (⟨j.val,_⟩ : Fin m) < i from Fin.lt_def.mpr (j.isLt.trans_le hi))
  have hBound := triangle_cap_capacity_prior G hInj v D hDsub hDlo hEq
  rw [hdeg,hD] at hBound
  omega


end Wowii384b.Kernel
namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem omission_incidence_mono (M : Finset (Finset V)) (O Q : Finset V → Finset V)
    (h : ∀ K ∈ M, O K ⊆ Q K) (v : V) :
    (M.filter (fun K => v ∈ O K)).card ≤ (M.filter (fun K => v ∈ Q K)).card := by
  classical
  apply card_le_card
  intro K hK
  obtain ⟨hM,hO⟩ := mem_filter.mp hK
  exact mem_filter.mpr ⟨hM,h K hM hO⟩

theorem augment_subset_union (N : V → Finset V) (P L K : Finset V) (hK : K ⊆ P) :
    augmentOmit N L K ⊆ P ∪ L := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · exact mem_union_left _ (hK (omitMarked_subset _ _ hv))
  · exact mem_union_right _ (mem_filter.mp hv).1

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem augment_single_sound (G : SimpleGraph V) (x : V) (K : Finset V) :
    CanOmit G (augmentOmit (cutNbrs G) {x} K) := by
  intro v hv
  have hInd (a : V) (ha : a ∈ ({x} : Finset V)) (b : V) (hb : b ∈ ({x} : Finset V)) :
      a ∉ cutNbrs G b := by
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    exact fun h => G.irrefl (mem_cutNbrs.1 h)
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := augmentOmit_sound (cutNbrs G) {x} K
    (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hInd v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

theorem high41_apply_refined_marginals (G : SimpleGraph V)
    (P : Finset V) (hP : P.card = 41) (x : V) (hxP : x ∉ P)
    (hx2 : (cutNbrs G x).card = 2) (e : Fin 41 ≃ (P : Set V))
    (O : Finset V → Finset V) (extra : V → ℕ)
    (hIncl : ∀ K ∈ P.powersetCard 26, augmentOmit (cutNbrs G) {x} K ⊆ O K)
    (hSub : ∀ K ∈ P.powersetCard 26, O K ⊆ P ∪ {x})
    (hSafe : ∀ K ∈ P.powersetCard 26, CanOmit G (O K))
    (hMarg : ∀ v (hv : v ∈ P),
      H41 (d41 (e.symm ⟨v,hv⟩).val) + extra v ≤
      ((P.powersetCard 26).filter (fun K => v ∈ O K)).card)
    (hScore : (41 : ℕ).choose 26 * 21 <
      H41Base + (39 : ℕ).choose 26 + ∑ v ∈ P, extra v) :
    ∃ T : Finset V, CanOmit G T ∧ 22 ≤ T.card := by
  classical
  let B (v : V) : ℕ := if hv : v ∈ P then H41 (d41 (e.symm ⟨v,hv⟩).val) + extra v
    else (39 : ℕ).choose 26
  have hLow : (39 : ℕ).choose 26 ≤ ((P.powersetCard 26).filter (fun K => x ∈ O K)).card := by
    have hF := low_nominal_lower P ({x} : Finset V) (cutNbrs G) x 26 2
      (mem_singleton_self _) hx2.ge ((card_le_card inter_subset_right).trans hx2.le)
    rw [hP] at hF
    exact hF.trans (omission_incidence_mono _ _ _ hIncl x)
  have hHighSum : (∑ v ∈ P, B v) = H41Base + ∑ v ∈ P, extra v := by
    calc
      _ = ∑ v : P, B v.val := (Finset.sum_coe_sort P B).symm
      _ = ∑ v : P, (H41 (d41 (e.symm v).val) + extra v.val) := by
        apply sum_congr rfl
        intro v _
        exact dif_pos v.prop
      _ = H41Base + ∑ v ∈ P, extra v := by
        rw [Finset.sum_add_distrib,Finset.sum_coe_sort P extra]
        congr 1
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hDis : Disjoint P ({x} : Finset V) :=
    Finset.disjoint_left.mpr fun _ hv hx => hxP (mem_singleton.mp hx ▸ hv)
  have hSum : (∑ v ∈ P∪{x}, B v) = H41Base + (39 : ℕ).choose 26 + ∑ v ∈ P, extra v := by
    rw [Finset.sum_union hDis,hHighSum,sum_singleton,show B x = (39 : ℕ).choose 26 from dif_neg hxP]
    omega
  have hNum : (P.powersetCard 26).card * 21 < ∑ v ∈ P ∪ {x}, B v := by
    rw [card_powersetCard,hP,hSum]
    exact hScore
  have hLocal (v : V) (hv : v ∈ P ∪ {x}) :
      B v ≤ ((P.powersetCard 26).filter (fun K => v ∈ O K)).card := by
    rcases mem_union.mp hv with hp | hl
    · rw [show B v = H41 (d41 (e.symm ⟨v,hp⟩).val) + extra v from dif_pos hp]
      exact hMarg v hp
    · have he : v = x := mem_singleton.mp hl
      subst v
      rwa [show B x = (39 : ℕ).choose 26 from dif_neg hxP]
  obtain ⟨K,hK,hCard⟩ := exists_omission_gt_of_lower_bounds (P∪{x}) (P.powersetCard 26)
    O hSub 21 B hLocal hNum
  exact ⟨O K,hSafe K hK,hCard⟩

def spike (a : V) (b : ℕ) (v : V) : ℕ :=
  if v = a then b else 0

omit [Fintype V] in
theorem sum_spike (P : Finset V) (a : V) (b : ℕ) (ha : a ∈ P) :
    (∑ v ∈ P, spike a b v) = b := by
  simp [spike,ha]

#print axioms high41_apply_refined_marginals
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem order43_high41_omission (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hInj : Function.Injective (triangleCount G)) (hn : Fintype.card V = 43)
    (ht : (countSet G).card = 43) (hP : (highVertices G).card = 41) :
    ∃ T : Finset V, CanOmit G T ∧ 22 ≤ T.card := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  have hPc : P.card = 41 := hP
  have hSym : ∀ a b : V, a ∈ N b → b ∈ N a := fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm
  have hSelf (v : V) : v ∉ N v := fun h => G.irrefl (mem_cutNbrs.1 h)
  obtain ⟨z,x,l,a,b,hzx,hab,hzP,hxP,hlP,haP,hbP,hCompl,hZnb,hXnb,hMin⟩ :=
    order43_high41_low_structure G hshape hn hP hInj
  change N z = {l} at hZnb
  change N x = {a,b} at hXnb
  obtain ⟨e0,hMono0⟩ := exists_sorted_high_counts G hInj
  let e : Fin 41 ≃ (P : Set V) := (finCongr hP.symm).trans e0
  have hMono : StrictMono (fun i => triangleCount G (e i).val) := by
    intro i j h
    exact hMono0 (Fin.lt_def.mpr (show i.val < j.val from h))
  have hRank (i : Fin 41) : i.val+2 ≤ triangleCount G (e i).val := by
    rw [Nat.add_comm]
    exact strictMono_fin_lower _ hMono _ (fun j => hMin _ (e j).prop) i
  have hDeg (i : Fin 41) : d41 i.val ≤ (N (e i).val).card := by
    unfold d41 high42Degree high42Index
    simp only [Bool.false_eq_true,if_false]
    by_cases h : i.val+2 = 36
    · rw [if_pos h]
      exact high_rank36_upgrade G hInj ht.le e hMono i (by omega) (h ▸ hRank i)
    · rw [if_neg h]
      exact rank_degree_lower _ _ (by have := i.isLt; omega)
        (mem_highVertices.1 (e i).prop)
        ((hRank i).trans (triangleCount_le_choose_cutNbrs G (e i).val))
  let C := (e (1 : Fin 41)).val
  have hCP : C ∈ P := (e _).prop
  have hD (v : V) (hv : v ∈ P) : d41 (e.symm ⟨v,hv⟩).val ≤ (N v).card := by
    simpa only [Equiv.apply_symm_apply] using hDeg (e.symm ⟨v,hv⟩)
  have hCap (v : V) (hv : v ∈ P) : d41 (e.symm ⟨v,hv⟩).val ≤ P.card-1 :=
    (d41_bounds (e.symm ⟨v,hv⟩)).2.trans (by omega)
  have hBase (v : V) (hv : v ∈ P) :
      H41 (d41 (e.symm ⟨v,hv⟩).val) ≤
        ((P.powersetCard 26).filter (fun K => v ∈ omitMarked N K)).card := by
    simpa only [hPc,H41] using
      actual_degree_baseline P N v _ 26 hv (hSelf v) (hD v hv) (hCap v hv)
  have hOne (v : V) (hv : v ∈ P) (u : V) (hu : u ∈ N v) (huP : u ∉ P) :
      H41 (d41 (e.symm ⟨v,hv⟩).val) + G41A ≤
        ((P.powersetCard 26).filter (fun K => v ∈ omitMarked N K)).card := by
    let i := e.symm ⟨v,hv⟩
    obtain ⟨h3,h10⟩ := d41_bounds i
    have ha := (h41_lower_gains.1 ⟨d41 i.val,by omega⟩ h3).1
    refine ha.trans ?_
    simpa only [hPc,A41] using actual_degree_one_fixed P N v u (d41 i.val) 26
      hv (hSelf v) hu huP (by omega) (hD v hv) (by omega)
  have hTwo (v : V) (hv : v ∈ P) (u y : V) (hu : u ∈ N v) (hy : y ∈ N v)
      (huy : u ≠ y) (huP : u ∉ P) (hyP : y ∉ P) :
      H41 (d41 (e.symm ⟨v,hv⟩).val) + G41U ≤
        ((P.powersetCard 26).filter (fun K => v ∈ omitMarked N K)).card := by
    let i := e.symm ⟨v,hv⟩
    obtain ⟨h3,h10⟩ := d41_bounds i
    have ha := (h41_lower_gains.1 ⟨d41 i.val,by omega⟩ h3).2.1
    refine ha.trans ?_
    simpa only [hPc,U41] using actual_degree_two_fixed P N v u y 26 hv hu hy huy huP hyP
  have hApplyBasic (g : V → ℕ)
      (hm : ∀ v (hv : v ∈ P), H41 (d41 (e.symm ⟨v,hv⟩).val)+g v ≤
        ((P.powersetCard 26).filter (fun K => v ∈ omitMarked N K)).card)
      (hs : (41 : ℕ).choose 26 *21 < H41Base + (39 : ℕ).choose 26 + ∑ v ∈ P,g v) :
      ∃ T : Finset V, CanOmit G T ∧ 22 ≤ T.card :=
    high41_apply_refined_marginals G P hP x hxP (by change (N x).card = 2; rw [hXnb]; simp [hab]) e
      (augmentOmit N {x}) g (fun _ _ _ h => h)
      (fun K hk => augment_subset_union _ _ _ _ (mem_powersetCard.mp hk).1)
      (fun K _ => augment_single_sound G x K)
      (fun v hv => (hm v hv).trans (omission_incidence_mono _ _ _
        (fun _ _ _ h => mem_union_left _ h) v)) hs
  have hxa : x ∈ N a := hSym _ _ (hXnb.symm ▸ mem_insert_self _ _)
  have hxb : x ∈ N b := hSym _ _ (hXnb.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hzl : z ∈ N l := hSym _ _ (hZnb.symm ▸ mem_singleton_self _)
  by_cases hCdeg : 4 ≤ (N C).card
  · apply hApplyBasic (spike C G41D)
    · intro v hv
      by_cases h : v = C
      · subst v
        have hI : e.symm ⟨C,hv⟩ = 1 := e.symm_apply_apply (1 : Fin 41)
        have hD3 : d41 (e.symm ⟨C,hv⟩).val = 3 := by rw [hI]; decide
        simp only [spike,if_true,hD3]
        exact h41_lower_gains.2.2.trans (by
          simpa only [hPc,H41] using actual_degree_baseline P N C 4 26 hv (hSelf C) hCdeg (by omega))
      · simpa [spike,h] using hBase v hv
    · rw [sum_spike P C G41D hCP]
      exact h41_cert.1
  by_cases hDiff : l ≠ a ∧ l ≠ b
  · apply hApplyBasic (fun v => spike a G41A v + spike b G41A v + spike l G41A v)
    · intro v hv
      by_cases ha : v = a
      · subst v
        simpa [spike,hab,hDiff.1.symm] using hOne a hv x hxa hxP
      by_cases hb : v = b
      · subst v
        simpa [spike,hab.symm,hDiff.2.symm] using hOne b hv x hxb hxP
      by_cases hl : v = l
      · subst v
        simpa [spike,hDiff.1,hDiff.2] using hOne l hv z hzl hzP
      · simpa [spike,ha,hb,hl] using hBase v hv
    · rw [sum_add_distrib,sum_add_distrib,sum_spike P a _ haP,sum_spike P b _ hbP,sum_spike P l _ hlP]
      have h := h41_cert.2.1
      omega
  have collide (a b : V) (haP : a ∈ P) (hbP : b ∈ P) (hab : a ≠ b)
      (hZ : N z = {a}) (hX : N x = {a,b}) :
      ∃ T : Finset V, CanOmit G T ∧ 22 ≤ T.card := by
    have hC3 : (N C).card = 3 := by
      have h := mem_highVertices.1 hCP
      change 3 ≤ (N C).card at h
      omega
    have hCcount : triangleCount G C = (N C).card.choose 2 := by
      have h := hRank (1 : Fin 41)
      change 3 ≤ triangleCount G C at h
      have h' := triangleCount_le_choose_cutNbrs G C
      change triangleCount G C ≤ (N C).card.choose 2 at h'
      rw [hC3,show (3 : ℕ).choose 2 = 3 by decide] at h' ⊢
      omega
    let U := insert C (N C)
    have hClique : G.IsClique (U : Set V) := closed_clique_of_triangle_cap G C hCcount
    have hUcard : U.card = 4 := by
      change (insert C (N C)).card = _
      rw [card_insert_of_notMem (hSelf C),hC3]
    have hPair : ({a,b} : Finset V).card < (N C).card := by
      rw [hC3]
      simp [hab]
    obtain ⟨w,hwN,hwAB⟩ := Finset.exists_mem_notMem_of_card_lt_card hPair
    have hwU : w ∈ U := mem_insert_of_mem hwN
    have hwP : w ∈ P := by
      apply mem_highVertices.2
      have hSub : U.erase w ⊆ N w := by
        intro u hu
        obtain ⟨hne,huU⟩ := mem_erase.mp hu
        exact mem_cutNbrs.2 (hClique hwU huU hne.symm)
      have hs := card_le_card hSub
      rw [card_erase_of_mem hwU,hUcard] at hs
      exact hs
    have hwa : w ≠ a := fun h => hwAB (mem_insert.2 (Or.inl h))
    have hwb : w ≠ b := fun h => hwAB (mem_insert_of_mem (mem_singleton.2 h))
    have hwC : w ≠ C := (mem_cutNbrs.1 hwN).ne.symm
    have hcW : C ∈ N w := hSym _ _ hwN
    have hwNoLow : N w ⊆ P := by
      intro v hv
      by_contra h
      have hZX := mem_insert.mp (hCompl ▸ mem_compl.mpr h)
      rcases hZX with rfl | hX'
      · exact hwa (mem_singleton.mp (hZ ▸ hSym _ _ hv))
      · have hxv := mem_singleton.mp hX'
        rw [hxv] at hv
        have hAor := mem_insert.mp (hX ▸ hSym _ _ hv)
        exact hAor.elim hwa (fun h => hwb (mem_singleton.mp h))
    have hLink : N C ⊆ insert w (N w) := by
      intro u hu
      by_cases h : u = w
      · exact mem_insert.2 (Or.inl h)
      · exact mem_insert_of_mem (mem_cutNbrs.2 (hClique hwU (mem_insert_of_mem hu) (fun he => h he.symm)))
    let O (K : Finset V) :=
      if 12 ≤ (N w).card then augmentOmit N {x} K else plusRescue N {x} w C K
    have hIncl (K : Finset V) (_ : K ∈ P.powersetCard 26) : augmentOmit N {x} K ⊆ O K := by
      unfold O
      split
      · exact fun _ h => h
      · exact augment_subset_plusRescue _ _ _ _ _
    have hSub (K : Finset V) (hk : K ∈ P.powersetCard 26) : O K ⊆ P ∪ {x} := by
      have hSub0 := augment_subset_union N P {x} K (mem_powersetCard.mp hk).1
      unfold O
      split
      · exact hSub0
      · unfold plusRescue
        split
        · intro v hv
          exact (mem_insert.mp hv).elim (fun h => mem_union_left _ (h.symm ▸ hwP)) (fun h => hSub0 h)
        · exact hSub0
    have hSafe (K : Finset V) (hk : K ∈ P.powersetCard 26) : CanOmit G (O K) := by
      unfold O
      split
      · exact augment_single_sound G x K
      · intro v hv
        have hDL : Disjoint P ({x} : Finset V) :=
          Finset.disjoint_left.mpr fun _ hP hL => hxP (mem_singleton.mp hL ▸ hP)
        have hInd : ∀ y ∈ ({x} : Finset V), ∀ z' ∈ ({x} : Finset V), y ∉ N z' := by
          intro y hy z' hz'
          rw [mem_singleton.mp hy,mem_singleton.mp hz']
          exact hSelf _
        obtain ⟨u,y,hu,hy,huy,huO,hyO⟩ := plusRescue_sound N P {x} K w C
          (mem_powersetCard.mp hk).1 hDL hCP hwC hcW hLink hwNoLow hSym hInd v hv
        exact ⟨u,y,huO,hyO,huy,mem_cutNbrs.1 hu,mem_cutNbrs.1 hy⟩
    have hW : H41 (d41 (e.symm ⟨w,hwP⟩).val)+G41R ≤
        ((P.powersetCard 26).filter (fun K => w ∈ O K)).card := by
      let j := e.symm ⟨w,hwP⟩
      obtain ⟨hLo,hHi⟩ := d41_bounds j
      by_cases h12 : 12 ≤ (N w).card
      · have h := (h41_lower_gains.1 ⟨d41 j.val,by omega⟩ hLo).2.2
        refine h.trans ((?_ : H41 12 ≤ ((P.powersetCard 26).filter
          (fun K => w ∈ omitMarked N K)).card).trans ?_)
        · simpa only [H41,hPc] using actual_degree_baseline P N w 12 26 hwP (hSelf w) h12 (by omega)
        · exact omission_incidence_mono _ _ _ (fun K hk _ h =>
            hIncl K hk (mem_union_left _ h)) w
      · have hGain := h41_lower_gains.2.1 ⟨d41 j.val,by omega⟩ ⟨(N w).card,by omega⟩ hLo (hD w hwP)
        refine hGain.trans ?_
        simp only [O,if_neg h12,H41,R41]
        simpa only [hPc] using augmented_rescue_marginal P {x} N w C 26 hwP hwNoLow (hSelf w) hcW
    let g (v : V) := spike a G41U v + spike b G41A v + spike w G41R v
    refine high41_apply_refined_marginals G P hP x hxP (by change (N x).card = 2; rw [hX]; simp [hab])
      e O g hIncl hSub hSafe ?_ ?_
    · intro v hv
      by_cases ha : v = a
      · subst v
        have haZ : z ∈ N a := hSym _ _ (hZ.symm ▸ mem_singleton_self _)
        have haX : x ∈ N a := hSym _ _ (hX.symm ▸ mem_insert_self _ _)
        have h := (hTwo a hv z x haZ haX hzx hzP hxP).trans
          (omission_incidence_mono _ _ _ (fun K hk _ h => hIncl K hk (mem_union_left _ h)) a)
        simpa [g,spike,hab,hwa.symm] using h
      by_cases hb : v = b
      · subst v
        have hbX : x ∈ N b := hSym _ _ (hX.symm ▸ mem_insert_of_mem (mem_singleton_self _))
        have h := (hOne b hv x hbX hxP).trans
          (omission_incidence_mono _ _ _ (fun K hk _ h => hIncl K hk (mem_union_left _ h)) b)
        simpa [g,spike,hab.symm,hwb.symm] using h
      by_cases hw : v = w
      · subst v
        simpa [g,spike,hwa,hwb] using hW
      · have h := (hBase v hv).trans
          (omission_incidence_mono _ _ _ (fun K hk _ h => hIncl K hk (mem_union_left _ h)) v)
        simpa [g,spike,ha,hb,hw] using h
    · unfold g
      rw [sum_add_distrib,sum_add_distrib,sum_spike P a _ haP,sum_spike P b _ hbP,sum_spike P w _ hwP]
      have q := h41_cert.2.2
      omega
  by_cases eLA : l = a
  · exact collide a b haP hbP hab (eLA ▸ hZnb) hXnb
  · have eLB : l = b := by by_contra h; exact hDiff ⟨eLA,h⟩
    exact collide b a hbP haP hab.symm (eLB ▸ hZnb) (by rw [hXnb,pair_comm])

#print axioms order43_high41_omission
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every canonical odd graph of order 43 satisfies the omission bound. -/
theorem canonical_omission_order43 (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : Fintype.card V = 43)
    (hOdd : Odd (countSet G).card) : ¬ Fails G := by
  intro hf
  obtain ⟨ht,hInj,hh⟩ := canonical_order43_failure_distinct G hc hshape hn hOdd hf
  apply hf
  rw [ht]
  rcases hh with h41 | h42
  · exact order43_high41_omission G hshape hInj hn ht h41
  · exact order43_high42_omission G hshape hInj ht h42

section Bound42
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_42 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 42 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_43 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_ ,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  exact (@canonical_omission_order43 X fX dX J hJC hJs (by omega) hJo) hJF

/-- Order-42 reduction stated directly with the minimum 2-domination
number. If a counterexample exists, a counterexample of order 3..42 exists.
No finite search of those orders and no proof of the whole conjecture is
asserted. -/
theorem exists_catalog_counterexample_le_42 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 42 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_42 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound42

#print axioms canonical_omission_order43
#print axioms exists_canonical_failure_le_42
#print axioms exists_catalog_counterexample_le_42
end Wowii384b.Kernel


namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

def capSafe (N : V → Finset V) (C K : Finset V) (v : V) : Prop :=
  v ∉ K ∨ v ∈ C ∧ v ∉ omitMarked N K

/-- Any new omission must be marked and outside the center set. Its witnesses
are unmarked or declared centers that the first pass actually retained. -/
noncomputable def withCapOmissions (N : V → Finset V) (L C K : Finset V) : Finset V :=
  open Classical in
  augmentOmit N L K ∪ K.filter (fun w => w ∉ C ∧
    ∃ a b, a ∈ N w ∧ b ∈ N w ∧ a ≠ b ∧ capSafe N C K a ∧ capSafe N C K b)

theorem augment_subset_withCapOmissions (N : V → Finset V) (L C K : Finset V) :
    augmentOmit N L K ⊆ withCapOmissions N L C K := by
  intro v hv
  exact mem_union_left _ hv

theorem withCapOmissions_sound (N : V → Finset V) (L C K : Finset V)
    (hSym : ∀ a b, a ∈ N b → b ∈ N a)
    (hInd : ∀ a ∈ L, ∀ b ∈ L, a ∉ N b) :
    ∀ w ∈ withCapOmissions N L C K,
      ∃ a b, a ∈ N w ∧ b ∈ N w ∧ a ≠ b ∧
        a ∉ withCapOmissions N L C K ∧ b ∉ withCapOmissions N L C K := by
  classical
  have keep {w a : V} (hw : w ∈ K) (ha : a ∈ N w) (hs : capSafe N C K a) :
      a ∉ withCapOmissions N L C K := by
    intro hbad
    rcases mem_union.mp hbad with h | h
    · rcases mem_union.mp h with h | h
      · exact hs.elim (fun q => q (omitMarked_subset _ _ h)) (fun q => q.2 h)
      · exact (Finset.disjoint_left.mp (mem_filter.mp h).2.1) (hSym _ _ ha) hw
    · exact hs.elim (fun q => q (mem_filter.mp h).1) (fun q => (mem_filter.mp h).2.1 q.1)
  intro w hw
  rcases mem_union.mp hw with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨a,b,ha,hb,hab,haK,hbK⟩ := omitMarked_sound_unmarked N K w h
      exact ⟨a,b,ha,hb,hab,keep (omitMarked_subset _ _ h) ha (Or.inl haK),
        keep (omitMarked_subset _ _ h) hb (Or.inl hbK)⟩
    · obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := augmentOmit_sound N L K hSym hInd w (mem_union_right _ h)
      have hkeep {x : V} (hx : x ∈ N w) (hxO : x ∉ augmentOmit N L K) :
          x ∉ withCapOmissions N L C K := by
        intro hbad
        exact (mem_union.mp hbad).elim hxO fun hK =>
          (Finset.disjoint_left.mp (mem_filter.mp h).2.1) hx (mem_filter.mp hK).1
      exact ⟨a,b,ha,hb,hab,hkeep ha haO,hkeep hb hbO⟩
  · obtain ⟨hwK,_,a,b,ha,hb,hab,hsA,hsB⟩ := mem_filter.mp h
    exact ⟨a,b,ha,hb,hab,keep hwK ha hsA,keep hwK hb hsB⟩

theorem capSafe_of_link (N : V → Finset V) (C K : Finset V) (w c : V)
    (hw : w ∈ K) (hc : c ∈ C) (hLink : N c ⊆ insert w (N w))
    (hsmall : (N w \ K).card ≤ 1) :
    capSafe N C K c := by
  by_cases hcK : c ∈ K
  · refine Or.inr ⟨hc,?_⟩
    intro h
    have hsub : N c \ K ⊆ N w \ K := by
      intro x hx
      obtain ⟨hxN,hxK⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp (hLink hxN) with rfl | hh
      · contradiction
      · exact mem_sdiff.mpr ⟨hh,hxK⟩
    have hcard := Finset.card_le_card hsub
    have htwo := (mem_filter.mp h).2
    omega
  · exact Or.inl hcK

theorem withCapOmissions_of_one_unmarked (N : V → Finset V) (L C K : Finset V)
    (w c b : V) (hw : w ∈ K) (hwC : w ∉ C) (hc : c ∈ C)
    (hcN : c ∈ N w) (hLink : N c ⊆ insert w (N w))
    (hb : b ∈ N w) (hbK : b ∉ K) (hbc : b ≠ c) :
    w ∈ withCapOmissions N L C K := by
  classical
  by_cases h : 2 ≤ (N w \ K).card
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,h⟩))
  · exact mem_union_right _ (mem_filter.mpr
      ⟨hw,hwC,b,c,hb,hcN,hbc,Or.inl hbK,capSafe_of_link N C K w c hw hc hLink (by omega)⟩)

theorem actual_degree_one_cap_fixed
    (P L C : Finset V) (N : V → Finset V) (w c : V) (d k : ℕ)
    (hw : w ∈ P) (hwC : w ∉ C) (hwN : w ∉ N w) (hc : c ∈ C)
    (hcN : c ∈ N w) (hLink : N c ⊆ insert w (N w))
    (hd : 1 ≤ d) (hDeg : d ≤ (N w).card) (hCap : d ≤ P.card) :
    oneFixedNumerator P.card d k ≤ ((P.powersetCard k).filter
      (fun K => w ∈ withCapOmissions N L C K)).card := by
  classical
  have hErase : d-1 ≤ ((N w).erase c).card := by
    rw [card_erase_of_mem hcN]
    omega
  obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq hErase
  have hwS : w ∉ S := fun h => hwN (erase_subset _ _ (hS h))
  obtain ⟨Q,hQP,hwQ,hQS,hPad⟩ := exists_nominal_neighbor_slots P S w hw hwS (by omega)
  have hNum := card_nominal_one_unmarked P Q w k hw hQP hwQ
  rw [hQS,hSc,show d-1+1 = d by omega] at hNum
  rw [← hNum]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨hKc,hwK,hQ⟩ := mem_filter.mp hK
  have hKP := (mem_powersetCard.mp hKc).1
  have he : 0 < (S \ K).card := (card_pos.mpr hQ).trans_le (hPad K hKP)
  obtain ⟨b,hb⟩ := card_pos.mp he
  obtain ⟨hbS,hbK⟩ := mem_sdiff.mp hb
  have hbN := (mem_erase.mp (hS hbS)).2
  have hbc := (mem_erase.mp (hS hbS)).1
  exact mem_filter.mpr ⟨hKc,withCapOmissions_of_one_unmarked
    N L C K w c b hwK hwC hc hcN hLink hbN hbK hbc⟩

#print axioms withCapOmissions_sound
#print axioms actual_degree_one_cap_fixed
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cutNbrs_sub_insert_of_simplicial (G : SimpleGraph V) (c w : V)
    (hc : G.IsClique (↑(insert c (cutNbrs G c)) : Set V)) (h : w ∈ cutNbrs G c) :
    cutNbrs G c ⊆ insert w (cutNbrs G w) := by
  intro x hx
  by_cases he : x = w
  · exact mem_insert.mpr (Or.inl he)
  · exact mem_insert.mpr (Or.inr (mem_cutNbrs.mpr
      (hc (mem_insert_of_mem h) (mem_insert_of_mem hx) (Ne.symm he))))

theorem nonadj_simplicial_centers_of_degree_ne (G : SimpleGraph V) (c w : V)
    (hc : G.IsClique (↑(insert c (cutNbrs G c)) : Set V))
    (hw : G.IsClique (↑(insert w (cutNbrs G w)) : Set V))
    (hne : (cutNbrs G c).card ≠ (cutNbrs G w).card) : ¬ G.Adj c w := by
  intro ha
  have e : insert c (cutNbrs G c) = insert w (cutNbrs G w) := by
    apply Subset.antisymm
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert_of_mem (mem_cutNbrs.2 ha.symm)
      · exact cutNbrs_sub_insert_of_simplicial G c w hc (mem_cutNbrs.2 ha) hx
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert_of_mem (mem_cutNbrs.2 ha)
      · exact cutNbrs_sub_insert_of_simplicial G w c hw (mem_cutNbrs.2 ha.symm) hx
  have hcard := congrArg Finset.card e
  rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h)),
    card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h))] at hcard
  exact hne (by omega)

#print axioms cutNbrs_sub_insert_of_simplicial
#print axioms nonadj_simplicial_centers_of_degree_ne
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

def capRankAt (i : ℕ) : Prop :=
  rankDegree (i+2) ≤ 8 ∧ (rankDegree (i+2)).choose 2 = i+2

instance : DecidablePred capRankAt := fun i => inferInstanceAs (Decidable (rankDegree (i+2) ≤ 8 ∧ (rankDegree (i+2)).choose 2 = i+2))

def capNominalDegree (t center i : ℕ) : ℕ :=
  if i < t-2 ∧ capRankAt i ∧ center < rankDegree (i+2)
  then min (t-3) (rankDegree (i+2)+1)
  else min 9 (profileDegree t i)

def order42K (t h : ℕ) : ℕ :=
  if t = 35 then h/2+1
  else if t = 37 then 20 else if t = 39 then 22 else if t = 41 then 24
  else h/2

def fastCapOne (h d k : ℕ) : ℕ :=
  fastGuarded (h-1) k 1 - fastGuarded (h-d) k d

theorem fastCapOne_eq (h d k : ℕ) : fastCapOne h d k = oneFixedNumerator h d k := by
  simp [fastCapOne,oneFixedNumerator,fastGuarded_eq]

def capMinGain (h k : ℕ) : ℕ :=
  min (fastCapOne h 3 k - fastNominal h 3 k)
    (min (fastCapOne h 4 k - fastNominal h 4 k)
      (min (fastCapOne h 5 k - fastNominal h 5 k)
        (min (fastCapOne h 6 k - fastNominal h 6 k)
          (min (fastCapOne h 7 k - fastNominal h 7 k)
            (min (fastCapOne h 8 k - fastNominal h 8 k)
              (fastCapOne h 9 k - fastNominal h 9 k))))))

theorem capMinGain_le (h k d : ℕ) (h3 : 3 ≤ d) (h9 : d ≤ 9) :
    capMinGain h k ≤ oneFixedNumerator h d k - nominalNumerator h d k := by
  have cases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with h'|h'|h'|h'|h'|h'|h' <;> subst d <;>
    simp [capMinGain,fastCapOne_eq,fastNominal_eq,inf_le_iff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem capOrder42DegreeAux :
    ∀ (t i : Fin 42), 7 ≤ t.val → i.val < t.val-2 →
      3 ≤ rankDegree (i.val+2) ∧ min 9 (rankDegree (i.val+2)) ≤ t.val-3 := by
  decide +kernel

theorem capOrder42DegreeRange (t h i c : ℕ) (ht7 : 7 ≤ t) (ht42 : t < 42)
    (hge : t-2 ≤ h) :
    3 ≤ capNominalDegree t c i ∧ capNominalDegree t c i ≤ min 9 (h-1) := by
  by_cases hi : i < t-2
  · have ha := capOrder42DegreeAux ⟨t,ht42⟩ ⟨i,by omega⟩ ht7 hi
    dsimp only at ha
    by_cases hc : capRankAt i ∧ c < rankDegree (i+2)
    · rw [capNominalDegree,if_pos ⟨hi,hc⟩]
      have h8 : rankDegree (i+2) ≤ 8 := hc.1.1
      exact ⟨le_min (by omega) (by omega),le_min
        ((min_le_right _ _).trans (by omega)) ((min_le_left _ _).trans (by omega))⟩
    · rw [capNominalDegree,if_neg (fun q => hc q.2),profileDegree,if_pos hi]
      exact ⟨le_min (by decide) ha.1,le_min (min_le_left _ _) (ha.2.trans (by omega))⟩
  · rw [capNominalDegree,if_neg (fun q => hi q.1),profileDegree,if_neg hi]
    exact ⟨by decide, (show min 9 3 ≤ 3 by decide).trans (le_min (by decide) (by omega))⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem order42CapFastTable :
    ∀ (t : Fin 42) (extra : Bool) (c : Fin 9), 7 ≤ t.val → t.val % 2 = 1 →
      (c.val = 0 ∨ 3 ≤ c.val) →
      let h := baselineH t.val extra
      let k := order42K t.val h
      h-1 ≤ 2*k ∧
      fastChoose h k * (((t.val+1)/2)-1) <
        ((List.range h).map (fun i => fastNominal h (capNominalDegree t.val c.val i) k)).sum +
        (41-h)*fastChoose (h-2) k + c.val*capMinGain h k := by
  decide +kernel

theorem order42Cap_score (t h c : ℕ)
    (ht7 : 7 ≤ t) (ht42 : t < 42) (hOdd : t % 2 = 1)
    (hh : h = t-2 ∨ h = t-1) (hc8 : c < 9) (hc3 : c = 0 ∨ 3 ≤ c) :
    h-1 ≤ 2*(order42K t h) ∧
      h.choose (order42K t h)*(((t+1)/2)-1) <
        (∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) (order42K t h)) +
        (41-h)*(h-2).choose (order42K t h) + c*capMinGain h (order42K t h) := by
  let k := order42K t h
  have eqSum :
    ((List.range h).map (fun i => nominalNumerator h (capNominalDegree t c i) k)).sum =
      ∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) k := by
    rw [← Finset.sum_range (fun i : ℕ => nominalNumerator h (capNominalDegree t c i) k)]
    let f := fun i => nominalNumerator h (capNominalDegree t c i) k
    change ((List.range h).map f).sum = ∑ i ∈ Finset.range h, f i
    generalize h = n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,← ih,List.sum_range_succ]
  have haux (b : Bool) (he : baselineH t b = h) :
    h-1 ≤ 2*k ∧ h.choose k*(((t+1)/2)-1) <
      (∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) k) +
        (41-h)*(h-2).choose k + c*capMinGain h k := by
    have q := order42CapFastTable ⟨t,ht42⟩ b ⟨c,hc8⟩ ht7 hOdd hc3
    dsimp only at q
    simpa only [he,fastChoose_eq,fastNominal_eq,eqSum,k] using q
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))

#print axioms order42CapFastTable
end Wowii384b.Marking

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem exists_cap_omission_of_profile_score
    (P L1 L2 C S : Finset V) (N : V → Finset V) (t n k gain : ℕ)
    (e : Fin P.card ≃ P) (d : ℕ → ℕ)
    (hh2 : 2 ≤ P.card) (hhalf : P.card-1 ≤ 2*k)
    (hscore : P.card.choose k * (((t+1)/2)-1) <
      (∑ i : Fin P.card, nominalNumerator P.card (d i.val) k) +
        (n-P.card-1)*(P.card-2).choose k + S.card*gain)
    (hPL : Disjoint P (L1 ∪ L2)) (h12 : Disjoint L1 L2)
    (hself : ∀ v ∈ P, v ∉ N v)
    (hDeg : ∀ i : Fin P.card, d i.val ≤ (N (e i).val).card)
    (hCap : ∀ i : Fin P.card, 1 ≤ d i.val ∧ d i.val ≤ P.card-1)
    (hGain : ∀ i : Fin P.card, gain ≤
      oneFixedNumerator P.card (d i.val) k - nominalNumerator P.card (d i.val) k)
    (hLow : ∀ v ∈ L1 ∪ L2, 2 ≤ (N v).card)
    (h1 : ∀ v ∈ L1, (P ∩ N v).card ≤ 2)
    (h2 : ∀ v ∈ L2, (P ∩ N v).card ≤ 1)
    (hCover : n-P.card-1 ≤ L1.card + 2*L2.card)
    (hSP : S ⊆ P)
    (hSponsor : ∀ v ∈ S, v ∉ C ∧ ∃ c ∈ C, c ∈ N v ∧ N c ⊆ insert v (N v)) :
    ∃ K ∈ P.powersetCard k, (t+1)/2 ≤ (withCapOmissions N (L1∪L2) C K).card := by
  classical
  let h := P.card
  let L := L1 ∪ L2
  let O := withCapOmissions N L C
  let deg (v : V) := if hp : v ∈ P then d (e.symm ⟨v,hp⟩).val else 0
  let r (v : V) := if v ∈ L1 then 2 else 1
  let X (v : V) := if v ∈ S then gain else 0
  let B (v : V) := if v ∈ P then nominalNumerator h (deg v) k + X v else (h-r v).choose k
  have sub (K : Finset V) (hK : K ∈ P.powersetCard k) : O K ⊆ P ∪ L := by
    have hKP := (mem_powersetCard.mp hK).1
    intro v hv
    rcases mem_union.mp hv with ho | ho
    · rcases mem_union.mp ho with hp | hl
      · exact mem_union_left _ (hKP (omitMarked_subset _ _ hp))
      · exact mem_union_right _ (mem_filter.mp hl).1
    · exact mem_union_left _ (hKP (mem_filter.mp ho).1)
  have hMarg (v : V) (hv : v ∈ P ∪ L) :
      B v ≤ ((P.powersetCard k).filter (fun K => v ∈ O K)).card := by
    have hincl : ∀ K ∈ P.powersetCard k, augmentOmit N L K ⊆ O K :=
      fun K _ => augment_subset_withCapOmissions N L C K
    rcases mem_union.mp hv with hp | hl
    · let i := e.symm ⟨v,hp⟩
      have hd : d i.val ≤ (N v).card := by simpa only [i,Equiv.apply_symm_apply] using hDeg i
      have hB : nominalNumerator h (d i.val) k ≤
          ((P.powersetCard k).filter (fun K => v ∈ O K)).card := by
        apply (actual_degree_baseline P N v (d i.val) k hp (hself v hp) hd (hCap i).2).trans
        apply omission_incidence_mono _ _ _ (fun K _ => ?_) v
        intro _ hO
        exact augment_subset_withCapOmissions N L C K (mem_union_left _ hO)
      rw [show B v = nominalNumerator h (d i.val) k + X v by simp [B,deg,hp,i]]
      by_cases hs : v ∈ S
      · rw [show X v = gain from if_pos hs]
        by_cases ha : nominalNumerator h (d i.val) k ≤ oneFixedNumerator h (d i.val) k
        · obtain ⟨hvc,c,hc,hcn,hlink⟩ := hSponsor v hs
          have hh : gain ≤ oneFixedNumerator h (d i.val) k - nominalNumerator h (d i.val) k := hGain i
          exact (show nominalNumerator h (d i.val) k + gain ≤
            oneFixedNumerator h (d i.val) k by omega).trans
            (actual_degree_one_cap_fixed P L C N v c (d i.val) k hp hvc (hself v hp)
              hc hcn hlink (hCap i).1 hd (by have := (hCap i).2; omega))
        · have hg : gain ≤ oneFixedNumerator h (d i.val) k - nominalNumerator h (d i.val) k := hGain i
          have he : gain = 0 := by omega
          simpa [he] using hB
      · simpa [X,hs] using hB
    · have hp : v ∉ P := fun q => (Finset.disjoint_left.mp hPL) q hl
      have hr : (P ∩ N v).card ≤ r v := by
        by_cases hv1 : v ∈ L1
        · simpa [r,hv1] using h1 v hv1
        · simpa [r,hv1] using h2 v ((mem_union.mp hl).resolve_left hv1)
      rw [show B v = (h-r v).choose k from if_neg hp]
      exact (low_nominal_lower P L N v k (r v) hl (hLow v hl) hr).trans
        (omission_incidence_mono _ _ _ hincl v)
  have hsumHigh : (∑ v ∈ P, B v) =
      (∑ i : Fin h, nominalNumerator h (d i.val) k) + S.card*gain := by
    have hBV : (∑ v ∈ P, B v) = ∑ v ∈ P, (nominalNumerator h (deg v) k + X v) :=
      sum_congr rfl (fun _ hp => if_pos hp)
    rw [hBV,sum_add_distrib]
    congr 1
    · rw [← Finset.sum_coe_sort]
      exact Fintype.sum_equiv e.symm _ _ (fun v => by simp [deg,v.prop])
    · change (∑ v ∈ P, if v ∈ S then gain else 0) = S.card*gain
      rw [← Finset.sum_filter]
      have hs : P.filter (· ∈ S) = S := by
        ext x
        exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨hSP hx,hx⟩⟩
      rw [hs]
      simp
  have hsumLow : (n-h-1)*(h-2).choose k ≤ ∑ v ∈ L, B v := by
    have hBL : (∑ v ∈ L, B v) = ∑ v ∈ L, (h-r v).choose k :=
      sum_congr rfl (fun _ hl => if_neg (fun hp => (Finset.disjoint_left.mp hPL) hp hl))
    rw [hBL,Finset.sum_union h12]
    have hL1 : (∑ v ∈ L1, (h-r v).choose k) = L1.card*((h-2).choose k) := by
      rw [show (∑ v ∈ L1, (h-r v).choose k) = ∑ _v ∈ L1, (h-2).choose k from
        sum_congr rfl (fun v hv => by simp [r,hv])]
      simp
    have hL2 : (∑ v ∈ L2, (h-r v).choose k) = L2.card*((h-1).choose k) := by
      rw [show (∑ v ∈ L2, (h-r v).choose k) = ∑ _v ∈ L2, (h-1).choose k from
        sum_congr rfl (fun v hv => by simp [r,show v ∉ L1 from
          fun h => (Finset.disjoint_left.mp h12) h hv])]
      simp
    rw [hL1,hL2]
    calc
      _ ≤ (L1.card+2*L2.card)*(h-2).choose k := Nat.mul_le_mul_right _ hCover
      _ = L1.card*(h-2).choose k + L2.card*(2*(h-2).choose k) := by
        rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _
        (pair_bonus_dominates h k hh2 hhalf)) _
  obtain ⟨K,hK,hgt⟩ := exists_omission_gt_of_lower_bounds (P∪L) (P.powersetCard k)
    O sub (((t+1)/2)-1) B hMarg (by
      rw [card_powersetCard,Finset.sum_union hPL,hsumHigh]
      change h.choose k * ((t+1)/2-1) <
        ((∑ i : Fin h, nominalNumerator h (d i.val) k) + S.card * gain) + ∑ v ∈ L, B v
      have ht' : h.choose k * ((t+1)/2-1) <
        (∑ i : Fin h, nominalNumerator h (d i.val) k) +
          (n-h-1)*(h-2).choose k + S.card*gain := hscore
      omega)
  change ((t+1)/2-1) < (withCapOmissions N (L1∪L2) C K).card at hgt
  exact ⟨K,hK,by omega⟩
#print axioms exists_cap_omission_of_profile_score
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_rank_profile_with_counts (G : SimpleGraph V) :
    ∃ e : Fin (highVertices G).card ≃ (highVertices G : Set V),
      ∀ i : Fin (highVertices G).card, i.val < (countSet G).card-2 →
        i.val+2 ≤ triangleCount G (e i).val := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  let h := P.card
  obtain ⟨r,hr⟩ := exists_ranked_high_embedding G
  have hth : t-2 ≤ h := highVertices_card_ge_countSet_sub_two G
  let base : Fin h ≃ (P : Set V) := (Fintype.equivFinOfCardEq (by
    rw [← Set.toFinset_card, Finset.toFinset_coe])).symm
  let f : Fin (t-2) ↪ Fin h := Fin.castLEEmb hth
  let g : Fin (t-2) → Fin h := fun i => base.symm (r i)
  obtain ⟨perm,hperm⟩ := Equiv.Perm.exists_extending_pair f g f.injective
    (base.symm.injective.comp r.injective)
  let e := perm.trans base
  have he (i : Fin (t-2)) : e (f i) = r i := by
    change base (perm (f i)) = _
    rw [hperm]
    exact base.apply_symm_apply (r i)
  refine ⟨e,?_⟩
  intro i hi
  let j : Fin (t-2) := ⟨i.val,hi⟩
  have hj : f j = i := Fin.ext rfl
  rw [← hj,he]
  exact hr j

theorem exists_ranked_cap_anchor (G : SimpleGraph V)
    (ht : (countSet G).card < 42) :
    ∃ (e : Fin (highVertices G).card ≃ (highVertices G : Set V)) (b : ℕ) (C S : Finset V),
      b < 9 ∧ (b = 0 ∨ 3 ≤ b) ∧ S.card = b ∧ S ⊆ highVertices G ∧
      (∀ v ∈ S, v ∉ C ∧ ∃ c ∈ C, c ∈ cutNbrs G v ∧
        cutNbrs G c ⊆ insert v (cutNbrs G v)) ∧
      (∀ i : Fin (highVertices G).card,
        capNominalDegree (countSet G).card b i.val ≤ (cutNbrs G (e i).val).card) := by
  classical
  let t := (countSet G).card
  let P := highVertices G
  let h := P.card
  let N := cutNbrs G
  obtain ⟨e,her⟩ := exists_rank_profile_with_counts G
  let I : Finset (Fin h) := univ.filter (fun i =>
    i.val < t-2 ∧ capRankAt i.val ∧ (N (e i).val).card = rankDegree (i.val+2))
  let E := insert 0 (I.image (fun i => rankDegree (i.val+2)))
  let hE : E.Nonempty := ⟨0,mem_insert_self _ _⟩
  let b := E.max' hE
  have hbE : b ∈ E := max'_mem E hE
  have hBase (i : Fin h) (hi : i.val < t-2) :
      rankDegree (i.val+2) ≤ (N (e i).val).card := by
    exact rank_degree_lower _ _ (by omega) (mem_highVertices.mp (e i).prop)
      ((her i hi).trans (triangleCount_le_choose_cutNbrs G _))
  have hDeg (i : Fin h) : capNominalDegree t b i.val ≤ (N (e i).val).card := by
    by_cases hi : i.val < t-2
    · by_cases he : capRankAt i.val ∧ b < rankDegree (i.val+2)
      · rw [capNominalDegree,if_pos ⟨hi,he⟩]
        apply (min_le_right _ _).trans
        by_contra hh
        have hEq : (N (e i).val).card = rankDegree (i.val+2) := by
          have hh' := hBase i hi
          omega
        have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ i,hi,he.1,hEq⟩
        have hb : rankDegree (i.val+2) ≤ b :=
          le_max' E _ (mem_insert_of_mem (mem_image.mpr ⟨i,hiI,rfl⟩))
        omega
      · rw [capNominalDegree,if_neg (fun q => he q.2),profileDegree,if_pos hi]
        exact (min_le_right _ _).trans (hBase i hi)
    · rw [capNominalDegree,if_neg (fun q => hi q.1),profileDegree,if_neg hi]
      exact (min_le_right _ _).trans (mem_highVertices.mp (e i).prop)
  rcases mem_insert.mp hbE with hzero | hYes
  · change b = 0 at hzero
    exact ⟨e,b,∅,∅,by omega,Or.inl hzero,by simp [hzero],empty_subset _,
      by simp,hDeg⟩
  · obtain ⟨i,hi,hb⟩ := mem_image.mp hYes
    obtain ⟨_,hit,hcap,hd⟩ := mem_filter.mp hi
    let c := (e i).val
    have hcD : (N c).card = b := hd.trans hb
    have hb8 : b < 9 := by change rankDegree (i.val+2) = b at hb; rw [← hb]; exact Nat.lt_succ_of_le hcap.1
    have hb3 : 3 ≤ b := hcD ▸ mem_highVertices.mp (e i).prop
    have hEq : triangleCount G c = (N c).card.choose 2 := by
      have hl : i.val+2 ≤ triangleCount G c := her i hit
      have hu := triangleCount_le_choose_cutNbrs G c
      change triangleCount G c ≤ (N c).card.choose 2 at hu
      rw [hd,hcap.2] at hu ⊢
      omega
    have hcl := closed_clique_of_triangle_cap G c hEq
    have hF : (insert c (N c)).card = b+1 := by
      rw [card_insert_of_notMem (fun hx => G.irrefl (mem_cutNbrs.1 hx)),hcD]
    refine ⟨e,b,{c},N c,hb8,Or.inr hb3,hcD,?_,?_,hDeg⟩
    · intro v hv
      apply two_triangle_count_is_high G
      have h := clique_triangle_lower G (insert c (N c)) v (mem_insert_of_mem hv) hcl
      rw [hF,show b+1-1 = b by omega] at h
      exact (show 2 ≤ (3 : ℕ).choose 2 by decide).trans
        ((Nat.choose_le_choose 2 hb3).trans h)
    · intro v hv
      have hvn := mem_cutNbrs.1 hv
      exact ⟨by simpa using hvn.ne.symm,
        c,mem_singleton_self _,mem_cutNbrs.2 hvn.symm,
        cutNbrs_sub_insert_of_simplicial G c v hcl hv⟩

theorem canonical_omission_order42 (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : Fintype.card V = 42)
    (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  have hmod : t%2=1 := by
    obtain ⟨k,hk⟩ := hOdd
    change t = 2*k+1 at hk
    omega
  have htU : t ≤ 42 := by
    rw [← hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have ht : t < 42 := by omega
  by_cases hBig : t ≤ P.card
  · exact omission_of_high_enough G hBig
  have hge : t-2 ≤ P.card := highVertices_card_ge_countSet_sub_two G
  obtain ⟨L1,L2,hd,hPL,hInd,hLow,hs,hpair,hCover⟩ :=
    exists_low_cover_of_canonical G hc (by omega) hshape
  let L := L1 ∪ L2
  have hSym : ∀ a b, a ∈ cutNbrs G b → b ∈ cutNbrs G a :=
    fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm
  by_cases hSmall : t ≤ 6
  · have hLc : L.card = L1.card+L2.card := card_union_of_disjoint hd
    have hL : (t+1)/2 ≤ L.card := by
      have hp : Fintype.card V - P.card - 1 ≤ L1.card + 2*L2.card := hCover
      omega
    have he : augmentOmit (cutNbrs G) L ∅ = L := by
      ext x
      simp only [augmentOmit,omitMarked,filter_empty,empty_union,omitLow,mem_filter,
        disjoint_empty_right,true_and]
      exact ⟨fun h => h.1,fun hx => ⟨hx,hLow x hx⟩⟩
    refine ⟨L,?_,hL⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haL,hbL⟩ := augmentOmit_sound (cutNbrs G) L ∅
      hSym hInd v (he.symm ▸ hv)
    rw [he] at haL hbL
    exact ⟨a,b,haL,hbL,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩
  obtain ⟨e,c,C,S,hc8,hc3,hSc,hSP,hSponsor,hDeg⟩ := exists_ranked_cap_anchor G ht
  let k := order42K t P.card
  let g := capMinGain P.card k
  let d := capNominalDegree t c
  have hh : P.card = t-2 ∨ P.card = t-1 := by omega
  have hsc := order42Cap_score t P.card c (by omega) ht hmod hh hc8 hc3
  have hdB (i : Fin P.card) : 3 ≤ d i.val ∧ d i.val ≤ min 9 (P.card-1) :=
    capOrder42DegreeRange t P.card i.val c (by omega) ht hge
  have hnSub : Fintype.card V - P.card - 1 = 41 - P.card := by omega
  obtain ⟨K,_,hK⟩ := exists_cap_omission_of_profile_score P L1 L2 C S (cutNbrs G) t
    (Fintype.card V) k g e d (by omega) hsc.1
    (by simpa only [hnSub,hSc,d,g,k] using hsc.2) hPL hd
    (fun _ _ h => G.irrefl (mem_cutNbrs.1 h)) hDeg
    (fun i => ⟨by have := (hdB i).1; omega,(hdB i).2.trans (min_le_right _ _)⟩)
    (fun i => capMinGain_le _ _ _ (hdB i).1 ((hdB i).2.trans (min_le_left _ _)))
    hLow hs hpair hCover hSP hSponsor
  refine ⟨withCapOmissions (cutNbrs G) L C K, ?_,hK⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound (cutNbrs G) L C K hSym hInd v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

#print axioms exists_ranked_cap_anchor
#print axioms canonical_omission_order42

section Bound41
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_41 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 41 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_42 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_ ,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  exact hJF (@canonical_omission_order42 X fX dX J hJC hJs (by omega) hJo)

/-- Order-41 reduction stated directly with the minimum 2-domination
number. If a counterexample exists, a counterexample of order 3..41 exists.
No finite search of those orders and no proof of the whole conjecture is
asserted. -/
theorem exists_catalog_counterexample_le_41 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 41 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_41 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound41

#print axioms exists_canonical_failure_le_41
#print axioms exists_catalog_counterexample_le_41

end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

def capPromise (N : V → Finset V) (P C : Finset V) (w a : V) : Prop :=
  a ∉ P ∨ a ∈ C ∧ N a ⊆ insert w (N w)

theorem withCapOmissions_of_two_promises (P C L K : Finset V) (N : V → Finset V)
    (w a b : V) (hKP : K ⊆ P) (hw : w ∈ K) (hwC : w ∉ C)
    (ha : a ∈ N w) (hb : b ∈ N w) (hab : a ≠ b)
    (hA : capPromise N P C w a) (hB : capPromise N P C w b) :
    w ∈ withCapOmissions N L C K := by
  classical
  by_cases h : 2 ≤ (N w \ K).card
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,h⟩))
  · have hsafe {x : V} (hx : capPromise N P C w x) : capSafe N C K x := by
      rcases hx with hx | ⟨hx,hLink⟩
      · exact Or.inl (fun h => hx (hKP h))
      · exact capSafe_of_link N C K w x hw hx hLink (by omega)
    exact mem_union_right _ (mem_filter.mpr ⟨hw,hwC,a,b,ha,hb,hab,hsafe hA,hsafe hB⟩)

theorem actual_two_cap_promises_marginal (P C L : Finset V) (N : V → Finset V)
    (w a b : V) (k : ℕ) (hw : w ∈ P) (hwC : w ∉ C)
    (ha : a ∈ N w) (hb : b ∈ N w) (hab : a ≠ b)
    (hA : capPromise N P C w a) (hB : capPromise N P C w b) :
    guardedChoose (P.card-1) k 1 ≤
      ((P.powersetCard k).filter (fun K => w ∈ withCapOmissions N L C K)).card := by
  classical
  have hMcard : (forced P {w} ∅ k).card = guardedChoose (P.card-1) k 1 := by
    rw [forced_card _ _ _ _ (singleton_subset_iff.mpr hw) (by simp)]
    rw [union_empty,card_sdiff_of_subset (singleton_subset_iff.mpr hw),card_singleton]
  rw [← hMcard]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨hK',hAw,_⟩ := mem_forced.mp hK
  exact mem_filter.mpr ⟨hK',withCapOmissions_of_two_promises P C L K N w a b
    (mem_powersetCard.mp hK').1 (hAw (mem_singleton_self _)) hwC ha hb hab hA hB⟩

#print axioms withCapOmissions_of_two_promises
#print axioms actual_two_cap_promises_marginal
end Wowii384b.Marking

namespace Wowii384b.Marking
open Finset

def order41K (t h : ℕ) : ℕ :=
  if t = 35 then 18 else if t = 37 then 21 else if t = 39 then 23 else h/2

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem order41CapFastTable :
    ∀ (t : Fin 41) (extra : Bool) (c : Fin 9), 7 ≤ t.val → t.val % 2 = 1 →
      (c.val = 0 ∨ 3 ≤ c.val) →
      let h := baselineH t.val extra
      let k := order41K t.val h
      h-1 ≤ 2*k ∧
      fastChoose h k * (((t.val+1)/2)-1) <
        ((List.range h).map (fun i => fastNominal h (capNominalDegree t.val c.val i) k)).sum +
        (40-h)*fastChoose (h-2) k + c.val*capMinGain h k := by
  decide +kernel

theorem order41Cap_score (t h c : ℕ)
    (ht7 : 7 ≤ t) (ht41 : t < 41) (hOdd : t % 2 = 1)
    (hh : h = t-2 ∨ h = t-1) (hc8 : c < 9) (hc3 : c = 0 ∨ 3 ≤ c) :
    h-1 ≤ 2*(order41K t h) ∧
      h.choose (order41K t h)*(((t+1)/2)-1) <
        (∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) (order41K t h)) +
        (40-h)*(h-2).choose (order41K t h) + c*capMinGain h (order41K t h) := by
  let k := order41K t h
  have eqSum :
    ((List.range h).map (fun i => nominalNumerator h (capNominalDegree t c i) k)).sum =
      ∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) k := by
    rw [← Finset.sum_range (fun i : ℕ => nominalNumerator h (capNominalDegree t c i) k)]
    let f := fun i => nominalNumerator h (capNominalDegree t c i) k
    change ((List.range h).map f).sum = ∑ i ∈ Finset.range h, f i
    generalize h = n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,← ih,List.sum_range_succ]
  have haux (b : Bool) (he : baselineH t b = h) :
    h-1 ≤ 2*k ∧ h.choose k*(((t+1)/2)-1) <
      (∑ i : Fin h, nominalNumerator h (capNominalDegree t c i.val) k) +
        (40-h)*(h-2).choose k + c*capMinGain h k := by
    have q := order41CapFastTable ⟨t,ht41⟩ b ⟨c,hc8⟩ ht7 hOdd hc3
    dsimp only at q
    simpa only [he,fastChoose_eq,fastNominal_eq,eqSum,k] using q
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))

#print axioms order41CapFastTable
def high40Weight (one : Bool) (i : ℕ) : ℕ :=
  if one = true ∧ i = 0 then oneFixedNumerator 40 (high42Degree one i) 25
  else nominalNumerator 40 (high42Degree one i) 25
def high40FastWeight (one : Bool) (i : ℕ) : ℕ :=
  if one = true ∧ i = 0 then fastGuarded 39 25 1 - fastGuarded (40-high42Degree one i) 25 (high42Degree one i)
  else fastNominal 40 (high42Degree one i) 25

theorem high40FastWeight_eq (one : Bool) (i : ℕ) :
    high40FastWeight one i = high40Weight one i := by
  simp [high40FastWeight,high40Weight,oneFixedNumerator,fastGuarded_eq,fastNominal_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem high40FastCert :
    ∀ one : Bool, fastChoose 40 25 * 20 <
      ((List.range 40).map (fun i => high40FastWeight one i)).sum := by decide +kernel

theorem high40Cert (one : Bool) :
    (40 : ℕ).choose 25 * 20 < ∑ i : Fin 40, high40Weight one i.val := by
  have h := high40FastCert one
  simp only [fastChoose_eq,high40FastWeight_eq] at h
  apply h.trans_le
  apply le_of_eq
  rw [← Finset.sum_range (fun i : ℕ => high40Weight one i)]
  generalize 40 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    exact List.sum_range_succ (high40Weight one) n

theorem high40Degree_cap :
    ∀ (one : Bool) (i : Fin 40), high42Degree one i.val ≤ 39 := by decide +kernel

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem high40_rank36_upgrade (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) (ht : (countSet G).card ≤ 41)
    (e : Fin 40 → (highVertices G : Set V)) (hMono : StrictMono (fun i => triangleCount G (e i).val))
    (i : Fin 40) (hi : 34 ≤ i.val) (hr : 36 ≤ triangleCount G (e i).val) :
    10 ≤ (cutNbrs G (e i).val).card := by
  classical
  let v := (e i).val
  change 10 ≤ (cutNbrs G v).card
  change 36 ≤ triangleCount G v at hr
  have hc := triangleCount_le_choose_cutNbrs G v
  by_contra hn
  have h9 : (cutNbrs G v).card ≤ 9 := by omega
  have hdeg : (cutNbrs G v).card = 9 := by
    by_contra hh
    have h8 : (cutNbrs G v).card ≤ 8 := by omega
    have hChoose := Nat.choose_le_choose 2 h8
    have h28 : (8 : ℕ).choose 2 = 28 := by decide
    rw [h28] at hChoose
    change 36 ≤ triangleCount G v at hr
    omega
  have hEq : triangleCount G v = (cutNbrs G v).card.choose 2 := by
    rw [hdeg] at hc ⊢
    have h36 : (9 : ℕ).choose 2 = 36 := by decide
    rw [h36] at hc ⊢
    change 36 ≤ triangleCount G v at hr
    omega
  let f (j : Fin 34) : ℕ := triangleCount G (e ⟨j.val,by have := j.isLt; omega⟩).val
  let D : Finset ℕ := univ.image f
  have hD : D.card = 34 := by
    have hinj : Function.Injective f := by
      intro a b h
      have H := hMono.injective h
      exact Fin.ext (congrArg (fun j : Fin 40 => j.val) H)
    dsimp [D]
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hDsub : D ⊆ countSet G := by
    intro k hk
    obtain ⟨j,_,hj⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(e ⟨j.val,by have := j.isLt; omega⟩).val,mem_univ _,hj⟩
  have hDlo (k : ℕ) (hk : k ∈ D) : k < triangleCount G v := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact hMono (show (⟨j.val,_⟩ : Fin 40) < i from Fin.lt_def.mpr (j.isLt.trans_le hi))
  have hBound := triangle_cap_capacity_prior G hInj v D hDsub hDlo hEq
  rw [hdeg,hD] at hBound
  omega

theorem order41_high40_omission (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hInj : Function.Injective (triangleCount G)) (ht : (countSet G).card = 41)
    (hP : (highVertices G).card = 40) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let P := highVertices G
  obtain ⟨e0,hMono0⟩ := exists_sorted_high_counts G hInj
  let e : Fin 40 ≃ (P : Set V) := (finCongr hP.symm).trans e0
  have hMono : StrictMono (fun i => triangleCount G (e i).val) := by
    intro i j h
    exact hMono0 (Fin.lt_def.mpr (show i.val < j.val from h))
  let one : Bool := decide (∃ v ∈ P, triangleCount G v = 1)
  have hMin (i : Fin 40) : (if one then 1 else 2) ≤ triangleCount G (e i).val := by
    have hp := high_pos_of_canonical G hshape (e i).prop
    by_cases hh : ∃ v ∈ P, triangleCount G v = 1
    · have heq : one = true := decide_eq_true hh
      simp [heq]
      omega
    · have heq : one = false := decide_eq_false hh
      have hn : triangleCount G (e i).val ≠ 1 := fun h => hh ⟨(e i).val,(e i).prop,h⟩
      simp [heq]
      omega
  have hRank (i : Fin 40) : high42Index one i.val ≤ triangleCount G (e i).val := by
    unfold high42Index
    rw [Nat.add_comm]
    exact strictMono_fin_lower _ hMono _ hMin i
  have hFirst (h : one = true) : triangleCount G (e 0).val = 1 := by
    have hSome : ∃ v ∈ P, triangleCount G v = 1 := of_decide_eq_true h
    obtain ⟨v,hv,hval⟩ := hSome
    let i : Fin 40 := e.symm ⟨v,hv⟩
    have hi : e i = ⟨v,hv⟩ := e.apply_symm_apply _
    have hri := hRank i
    rw [hi] at hri
    change high42Index one i.val ≤ triangleCount G v at hri
    rw [hval,high42Index,h] at hri
    have he : i = 0 := Fin.ext (by simp at hri; omega)
    rw [he] at hi
    exact (congrArg (fun x : (P : Set V) => triangleCount G x.val) hi).trans hval
  have hDeg (i : Fin 40) : high42Degree one i.val ≤ (cutNbrs G (e i).val).card := by
    unfold high42Degree
    by_cases hh : high42Index one i.val = 36
    · rw [if_pos hh]
      exact high40_rank36_upgrade G hInj ht.le e hMono i
        (by
          unfold high42Index at hh
          have hb : (if one then 1 else 2 : ℕ) ≤ 2 := by cases one <;> decide
          omega) (hh ▸ hRank i)
    · rw [if_neg hh]
      apply rank_degree_lower _ _ (by unfold high42Index; cases one <;> simp <;> omega)
        (mem_highVertices.1 (e i).prop)
      exact (hRank i).trans (triangleCount_le_choose_cutNbrs G (e i).val)
  let B (v : V) : ℕ := if hv : v ∈ P then high40Weight one (e.symm ⟨v,hv⟩).val else 0
  have hW (v : V) (hv : v ∈ P) :
      B v ≤ ((P.powersetCard 25).filter (fun K => v ∈ omitMarked (cutNbrs G) K)).card := by
    let i := e.symm ⟨v,hv⟩
    have hi : e i = ⟨v,hv⟩ := e.apply_symm_apply _
    have hNom := hDeg i
    rw [hi] at hNom
    have hNo : v ∉ cutNbrs G v := fun h => G.irrefl (mem_cutNbrs.1 h)
    change (if _ : v ∈ P then _ else _) ≤ _
    rw [dif_pos hv]
    change high40Weight one i.val ≤ _
    unfold high40Weight
    by_cases hh : one = true ∧ i.val = 0
    · rw [if_pos hh]
      have hEq : i = 0 := Fin.ext hh.2
      have hVal := hFirst hh.1
      rw [← hEq,hi] at hVal
      obtain ⟨z,hzP,hzN⟩ := high_count_one_has_fixed_low G hshape hv hVal
      have hpc : P.card = 40 := hP
      have hCap : high42Degree one i.val ≤ P.card :=
        (high40Degree_cap one i).trans (by omega)
      simpa only [hpc] using actual_degree_one_fixed P (cutNbrs G) v z (high42Degree one i.val) 25
        hv hNo hzN hzP (by simp [high42Degree,high42Index,hh.1,hh.2,rankDegree]) hNom hCap
    · rw [if_neg hh]
      have hpc : P.card = 40 := hP
      have hCap : high42Degree one i.val ≤ P.card-1 :=
        (high40Degree_cap one i).trans (by omega)
      simpa only [hpc] using actual_degree_baseline P (cutNbrs G) v (high42Degree one i.val) 25
        hv hNo hNom hCap
  have hsum : (∑ v ∈ P, B v) = ∑ i : Fin 40, high40Weight one i.val := by
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv e.symm
    intro x
    exact dif_pos x.prop
  have hnum : (P.powersetCard 25).card*20 < ∑ v ∈ P, B v := by
    rw [card_powersetCard,hP,hsum]
    exact high40Cert one
  obtain ⟨K,_,hK⟩ := exists_omission_gt_of_lower_bounds P (P.powersetCard 25)
    (omitMarked (cutNbrs G))
    (fun K hK => (omitMarked_subset _ _).trans (mem_powersetCard.mp hK).1) 20 B hW hnum
  refine ⟨omitMarked (cutNbrs G) K,?_ ,hK⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := omitMarked_sound (cutNbrs G) K v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

#print axioms high40_rank36_upgrade
#print axioms order41_high40_omission
theorem canonical_omission_order41_small_diversity (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : Fintype.card V = 41)
    (htL : (countSet G).card < 41) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let P := highVertices G
  let t := (countSet G).card
  have hmod : t%2=1 := by
    obtain ⟨k,hk⟩ := hOdd
    change t = 2*k+1 at hk
    omega
  have ht : t < 41 := htL
  by_cases hBig : t ≤ P.card
  · exact omission_of_high_enough G hBig
  have hge : t-2 ≤ P.card := highVertices_card_ge_countSet_sub_two G
  obtain ⟨L1,L2,hd,hPL,hInd,hLow,hs,hpair,hCover⟩ :=
    exists_low_cover_of_canonical G hc (by omega) hshape
  let L := L1 ∪ L2
  have hSym : ∀ a b, a ∈ cutNbrs G b → b ∈ cutNbrs G a :=
    fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm
  by_cases hSmall : t ≤ 6
  · have hLc : L.card = L1.card+L2.card := card_union_of_disjoint hd
    have hL : (t+1)/2 ≤ L.card := by
      have hp : Fintype.card V - P.card - 1 ≤ L1.card + 2*L2.card := hCover
      omega
    have he : augmentOmit (cutNbrs G) L ∅ = L := by
      ext x
      simp only [augmentOmit,omitMarked,filter_empty,empty_union,omitLow,mem_filter,
        disjoint_empty_right,true_and]
      exact ⟨fun h => h.1,fun hx => ⟨hx,hLow x hx⟩⟩
    refine ⟨L,?_,hL⟩
    intro v hv
    obtain ⟨a,b,ha,hb,hab,haL,hbL⟩ := augmentOmit_sound (cutNbrs G) L ∅
      hSym hInd v (he.symm ▸ hv)
    rw [he] at haL hbL
    exact ⟨a,b,haL,hbL,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩
  obtain ⟨e,c,C,S,hc8,hc3,hSc,hSP,hSponsor,hDeg⟩ := exists_ranked_cap_anchor G (by omega)
  let k := order41K t P.card
  let g := capMinGain P.card k
  let d := capNominalDegree t c
  have hh : P.card = t-2 ∨ P.card = t-1 := by omega
  have hsc := order41Cap_score t P.card c (by omega) ht hmod hh hc8 hc3
  have hdB (i : Fin P.card) : 3 ≤ d i.val ∧ d i.val ≤ min 9 (P.card-1) :=
    capOrder42DegreeRange t P.card i.val c (by omega) (by omega) hge
  have hnSub : Fintype.card V - P.card - 1 = 40 - P.card := by omega
  obtain ⟨K,_,hK⟩ := exists_cap_omission_of_profile_score P L1 L2 C S (cutNbrs G) t
    (Fintype.card V) k g e d (by omega) hsc.1
    (by simpa only [hnSub,hSc,d,g,k] using hsc.2) hPL hd
    (fun _ _ h => G.irrefl (mem_cutNbrs.1 h)) hDeg
    (fun i => ⟨by have := (hdB i).1; omega,(hdB i).2.trans (min_le_right _ _)⟩)
    (fun i => capMinGain_le _ _ _ (hdB i).1 ((hdB i).2.trans (min_le_left _ _)))
    hLow hs hpair hCover hSP hSponsor
  refine ⟨withCapOmissions (cutNbrs G) L C K, ?_,hK⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound (cutNbrs G) L C K hSym hInd v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

theorem canonical_order41_failure_profile (G : SimpleGraph V)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn : Fintype.card V = 41)
    (hOdd : Odd (countSet G).card) (hNot : Fails G) :
    (countSet G).card = 41 ∧ Function.Injective (triangleCount G) ∧ (highVertices G).card = 39 := by
  classical
  have htU : (countSet G).card ≤ 41 := by
    rw [← hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have ht : (countSet G).card = 41 := by
    by_contra hh
    exact hNot (canonical_omission_order41_small_diversity G hc hshape hn (by omega) hOdd)
  have htimg : (Finset.univ.image (triangleCount G)).card = (Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hinj : Function.Injective (triangleCount G) := fun _ _ e =>
    Finset.injOn_of_card_image_eq htimg (mem_univ _) (mem_univ _) e
  have hge := highVertices_card_ge_countSet_sub_two G
  have hlt : (highVertices G).card < (countSet G).card := by
    by_contra h
    exact hNot (omission_of_high_enough G (by omega))
  have h40 : (highVertices G).card ≠ 40 := by
    intro h
    have hO := order41_high40_omission G hshape hinj ht h
    apply hNot
    rw [ht]
    exact hO
  exact ⟨ht,hinj,by omega⟩

#print axioms canonical_omission_order41_small_diversity
#print axioms canonical_order41_failure_profile
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_stable_cut_frozen (G : SimpleGraph V) (S : Finset V) :
    ∃ c : V → Bool, (∀ u ∈ S, c u = false) ∧
      ∀ u ∉ S, (cutNbrs G u).card ≤ 2 * (crossNbrs G c u).card := by
  classical
  let C := (univ : Finset (V → Bool)).filter (fun c => ∀ u ∈ S, c u = false)
  obtain ⟨c,hcC,hc⟩ := Finset.exists_max_image C (cutScore G)
    ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩
  have hcs := (mem_filter.mp hcC).2
  refine ⟨c,hcs,fun u hu => ?_⟩
  let f := Function.update c u (! c u)
  have hf : f ∈ C := mem_filter.mpr ⟨mem_univ _,fun x hx => by
    have hxu : x ≠ u := fun he => hu (he ▸ hx)
    simpa only [f,Function.update_of_ne hxu] using hcs x hx⟩
  have hmax := hc f hf
  rw [cutScore_split G c u, cutScore_split G f u] at hmax
  have hbase : (∑ a ∈ (Finset.univ.erase u), ∑ b ∈ (Finset.univ.erase u), crossCost G f a b) =
      ∑ a ∈ (Finset.univ.erase u), ∑ b ∈ (Finset.univ.erase u), crossCost G c a b := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    have hau := (mem_erase.mp ha).1
    have hbu := (mem_erase.mp hb).1
    simp [crossCost,f,Function.update_of_ne hau,Function.update_of_ne hbu]
  rw [hbase] at hmax
  have hr := flip_row_sum G c u
  change rowCost G c u + rowCost G f u = _ at hr
  rw [← rowCost_eq_card]
  omega


def cutDeleteCenters (G : SimpleGraph V) (C : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ C ∧ b ∉ C
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- If each center has a clique neighborhood and the reserve R meets each
of these neighborhoods twice, a frozen-side maximum cut yields a large
omission. All centers are omitted. Only their neighbors need the reserve. -/
theorem omission_with_center_reserve (G : SimpleGraph V) (C R : Finset V) (b : ℕ)
    (hnP : ∀ c ∈ C, cutNbrs G c ⊆ highVertices G \ C)
    (hcl : ∀ c ∈ C, G.IsClique ((cutNbrs G c : Finset V) : Set V))
    (hr : R ⊆ C.biUnion (cutNbrs G))
    (hhit : ∀ c ∈ C, 2 ≤ (R ∩ cutNbrs G c).card)
    (hN : 2*b + R.card ≤ 2*C.card + (highVertices G \ C).card + 1) :
    ∃ T : Finset V, CanOmit G T ∧ b ≤ T.card := by
  classical
  let P := highVertices G \ C
  let S := C.biUnion (cutNbrs G)
  let H := cutDeleteCenters G C
  have hSP : S ⊆ P := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
    exact hnP c hc hx
  obtain ⟨f,hf,hstable⟩ := exists_stable_cut_frozen H S
  let A := P.filter (fun u => f u = false)
  let B := P.filter (fun u => f u = true)
  have hRA : R ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨hSP (hr hx),hf x (hr hx)⟩
  have hDAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro v ha hb
    exact Bool.false_ne_true ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  have hAB : A ∪ B = P := by
    ext x
    by_cases hfx : f x = false
    · simp [A,B,hfx]
    · have ht : f x = true := by cases h : f x <;> simp_all
      simp [A,B,ht]
  have hSize : A.card + B.card = P.card := by rw [← card_union_of_disjoint hDAB,hAB]
  have hAminus : (A \ R).card = A.card-R.card := card_sdiff_of_subset hRA
  have haC : Disjoint C (A \ R) := Finset.disjoint_left.mpr (by
    intro x hc hx
    exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).2 hc)
  have hbC : Disjoint C B := Finset.disjoint_left.mpr (by
    intro x hc hx
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 hc)
  have keepA {x : V} (hx : x ∈ R) : x ∉ C ∪ (A \ R) := by
    intro h
    exact (mem_union.mp h).elim
      (fun q => (mem_sdiff.mp (hSP (hr hx))).2 q)
      (fun q => (mem_sdiff.mp q).2 hx)
  have keepB {x : V} (hx : x ∈ R) : x ∉ C ∪ B := by
    intro h
    exact (mem_union.mp h).elim
      (fun q => (mem_sdiff.mp (hSP (hr hx))).2 q)
      (fun q => (Finset.disjoint_left.mp hDAB) (hRA hx) q)
  have hWitness (v : V) (hvP : v ∈ P) (hvS : v ∉ S) :
      ∃ a d : V, a ∉ C ∧ d ∉ C ∧ a ≠ d ∧
          G.Adj v a ∧ G.Adj v d ∧ f v ≠ f a ∧ f v ≠ f d := by
    have he : cutNbrs H v = cutNbrs G v := by
      ext x
      rw [mem_cutNbrs,mem_cutNbrs]
      change (G.Adj v x ∧ v ∉ C ∧ x ∉ C) ↔ G.Adj v x
      refine ⟨And.left,fun h => ⟨h,(mem_sdiff.mp hvP).2,?_⟩⟩
      intro hx
      exact hvS (mem_biUnion.mpr ⟨x,hx,mem_cutNbrs.mpr h.symm⟩)
    have hdeg := mem_highVertices.mp (mem_sdiff.mp hvP).1
    have hstable' := hstable v hvS
    rw [he] at hstable'
    have h2 : 1 < (crossNbrs H f v).card := by omega
    obtain ⟨a,ha,d,hd,had⟩ := one_lt_card_iff_nontrivial.mp h2
    obtain ⟨ea,fa⟩ := mem_crossNbrs.mp (show a ∈ crossNbrs H f v from ha)
    obtain ⟨ed,fd⟩ := mem_crossNbrs.mp (show d ∈ crossNbrs H f v from hd)
    exact ⟨a,d,ea.2.2,ed.2.2,had,ea.1,ed.1,fa,fd⟩
  have hReserve (c : V) (hc : c ∈ C) :
      ∃ x y : V, x ∈ R ∧ y ∈ R ∧ x ≠ y ∧ x ∈ cutNbrs G c ∧ y ∈ cutNbrs G c := by
    obtain ⟨a,ha,d,hd,had⟩ := one_lt_card_iff_nontrivial.mp (show 1 < (R ∩ cutNbrs G c).card from hhit c hc)
    exact ⟨a,d,(mem_inter.mp ha).1,(mem_inter.mp hd).1,had,(mem_inter.mp ha).2,(mem_inter.mp hd).2⟩
  have hOmitB : CanOmit G (C ∪ B) := by
    intro v hv
    rcases mem_union.mp hv with hC | hB
    · obtain ⟨a,d,ha,hd,had,ea,ed⟩ := hReserve v hC
      exact ⟨a,d,keepB ha,keepB hd,had,mem_cutNbrs.mp ea,mem_cutNbrs.mp ed⟩
    · have hvT := (mem_filter.mp hB).2
      have hNS : v ∉ S := fun e => Bool.false_ne_true ((hf v e).symm.trans hvT)
      obtain ⟨a,d,ha,hd,had,ea,ed,fa,fd⟩ := hWitness v (mem_filter.mp hB).1 hNS
      have hkeep {x : V} (hx : x ∉ C) (hfx : f v ≠ f x) : x ∉ C ∪ B := by
        intro h
        exact (mem_union.mp h).elim hx (fun q => hfx (hvT.trans (mem_filter.mp q).2.symm))
      exact ⟨a,d,hkeep ha fa,hkeep hd fd,had,ea,ed⟩
  have hOmitA : CanOmit G (C ∪ (A \ R)) := by
    intro v hv
    rcases mem_union.mp hv with hC | hA
    · obtain ⟨a,d,ha,hd,had,ea,ed⟩ := hReserve v hC
      exact ⟨a,d,keepA ha,keepA hd,had,mem_cutNbrs.mp ea,mem_cutNbrs.mp ed⟩
    · obtain ⟨hvA,hvR⟩ := mem_sdiff.mp hA
      by_cases hS : v ∈ S
      · obtain ⟨c,hc,hvN⟩ := mem_biUnion.mp hS
        obtain ⟨a,d,ha,hd,had,ea,ed⟩ := hReserve c hc
        exact ⟨a,d,keepA ha,keepA hd,had,
          hcl c hc hvN ea (fun e => hvR (e.symm ▸ ha)),
          hcl c hc hvN ed (fun e => hvR (e.symm ▸ hd))⟩
      · have hvF := (mem_filter.mp hvA).2
        obtain ⟨a,d,ha,hd,had,ea,ed,fa,fd⟩ := hWitness v (mem_filter.mp hvA).1 hS
        have hkeep {x : V} (hx : x ∉ C) (hfx : f v ≠ f x) : x ∉ C ∪ (A \ R) := by
          intro h
          exact (mem_union.mp h).elim hx (fun q => hfx (hvF.trans (mem_filter.mp (mem_sdiff.mp q).1).2.symm))
        exact ⟨a,d,hkeep ha fa,hkeep hd fd,had,ea,ed⟩
  by_cases h : b ≤ C.card + B.card
  · exact ⟨C ∪ B,hOmitB,by rwa [card_union_of_disjoint hbC]⟩
  · refine ⟨C ∪ (A \ R),hOmitA,?_⟩
    rw [card_union_of_disjoint haC,hAminus]
    change 2*b + R.card ≤ 2*C.card + P.card + 1 at hN
    have hRAc := card_le_card hRA
    omega

#print axioms exists_stable_cut_frozen
#print axioms omission_with_center_reserve
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem canonical_two_low_structure (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V = (highVertices G).card+2)
    (hInj : Function.Injective (triangleCount G)) :
    ∃ z x l a b : V, z ≠ x ∧ a ≠ b ∧ z ∉ highVertices G ∧ x ∉ highVertices G ∧
      l ∈ highVertices G ∧ a ∈ highVertices G ∧ b ∈ highVertices G ∧
      (highVertices G)ᶜ = {z,x} ∧
      cutNbrs G z = {l} ∧ cutNbrs G x = {a,b} ∧
      (∀ v ∈ highVertices G, 2 ≤ triangleCount G v) := by
  classical
  let P := highVertices G
  have hCcard : Pᶜ.card = 2 := by
    rw [card_compl,hn]
    change P.card+2-P.card = 2
    omega
  rcases hshape with ⟨_,hPos⟩ | ⟨z,l,hz0,_,eZL,_,hUnique,hZ⟩
  · exfalso
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hCcard
    have ha : a ∉ P := mem_compl.mp (he.symm ▸ mem_insert_self _ _)
    have hb : b ∉ P := mem_compl.mp (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    exact hab (hInj ((positive_nonhigh_count_one G a (hPos _) ha).trans
      (positive_nonhigh_count_one G b (hPos _) hb).symm))
  · have hZnb : cutNbrs G z = {l} := by
      ext v
      rw [mem_cutNbrs,mem_singleton,hZ]
    have hzP : z ∉ P := by
      intro h
      have hh := mem_highVertices.1 h
      rw [hZnb,card_singleton] at hh
      omega
    have hzC : z ∈ Pᶜ := mem_compl.2 hzP
    have hCerase : (Pᶜ.erase z).card = 1 := by rw [card_erase_of_mem hzC,hCcard]
    obtain ⟨x,hX⟩ := card_eq_one.mp hCerase
    have hxE : x ∈ Pᶜ.erase z := hX.symm ▸ mem_singleton_self _
    obtain ⟨hxz,hxP'⟩ := mem_erase.mp hxE
    have hxP : x ∉ P := mem_compl.mp hxP'
    have hPcompl : Pᶜ = {z,x} := by rw [← insert_erase hzC,hX]
    have hxPos : 0 < triangleCount G x := Nat.pos_of_ne_zero (fun hh => hxz (hUnique x hh))
    have hxCount := positive_nonhigh_count_one G x hxPos hxP
    have hdegX : (cutNbrs G x).card = 2 := by
      have hlo := pos_triangle_degree_ge_two G x hxPos
      have hhi : ¬ 3 ≤ (cutNbrs G x).card := fun h => hxP (mem_highVertices.2 h)
      omega
    obtain ⟨a,b,hab,hXnb⟩ := card_eq_two.mp hdegX
    obtain ⟨T,hT,hXT⟩ := (triangleCount_pos_iff G x).1 hxPos
    have hTsub : T.erase x ⊆ cutNbrs G x := by
      intro u hu
      obtain ⟨hun,huT⟩ := mem_erase.mp hu
      exact mem_cutNbrs.mpr (hT.isClique hXT huT hun.symm)
    have hTEq : T.erase x = cutNbrs G x := by
      apply Finset.eq_of_subset_of_card_le hTsub
      rw [hdegX,card_erase_of_mem hXT,hT.card_eq]
    have hzNo : z ∉ cutNbrs G x := by
      intro h
      have hZt := (mem_erase.mp (hTEq.symm ▸ h)).2
      have hZpos := (triangleCount_pos_iff G z).2 ⟨T,hT,hZt⟩
      omega
    have hNhigh : cutNbrs G x ⊆ P := by
      intro v hv
      by_contra h
      have hc : v ∈ ({z,x} : Finset V) := hPcompl ▸ mem_compl.2 h
      rcases mem_insert.mp hc with e | e
      · exact hzNo (e ▸ hv)
      · exact G.irrefl (mem_cutNbrs.1 (mem_singleton.mp e ▸ hv))
    have hlP : l ∈ P := by
      by_contra h
      have hc : l ∈ ({z,x} : Finset V) := hPcompl ▸ mem_compl.2 h
      rcases mem_insert.mp hc with e | e
      · exact eZL.ne e.symm
      · have he := mem_singleton.mp e
        exact hzNo (mem_cutNbrs.mpr (he ▸ eZL).symm)
    refine ⟨z,x,l,a,b,hxz.symm,hab,hzP,hxP,hlP,
      hNhigh (hXnb.symm ▸ mem_insert_self _ _),
      hNhigh (hXnb.symm ▸ mem_insert_of_mem (mem_singleton_self _)),hPcompl,hZnb,hXnb,?_⟩
    intro v hv
    have hPos : 0 < triangleCount G v := Nat.pos_of_ne_zero
      (fun h => hzP (hUnique v h ▸ hv))
    by_contra h
    have he : triangleCount G v = 1 := by omega
    exact hxP ((hInj (he.trans hxCount.symm)) ▸ hv)

#print axioms canonical_two_low_structure
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

/-- A true bit says that this capped rank really has greater than its
baseline degree. Thus a false bit produces a simplicial cap center. -/
abbrev Caps39 := Fin 6 → Bool

def caps39Code (m : Caps39) : ℕ :=
  (if m 0 then 1 else 0) + (if m 1 then 2 else 0) +
  (if m 2 then 4 else 0) + (if m 3 then 8 else 0) +
  (if m 4 then 16 else 0) + (if m 5 then 32 else 0)

def caps39High (m : Caps39) : ℕ :=
  max (if m 0 then 0 else 3)
    (max (if m 1 then 0 else 4)
      (max (if m 2 then 0 else 5)
        (max (if m 3 then 0 else 6)
          (max (if m 4 then 0 else 7) (if m 5 then 0 else 8)))))

def caps39Need (m : Caps39) : ℕ :=
  match caps39Code m with
  | 0 => 10
  | 16 => 9
  | 32 => 9
  | 48 => 8
  | 56 => 6
  | _ => caps39High m

def caps39Rank (j : Fin 6) : ℕ := (j.val+3).choose 2 - 2

def caps39Degree (m : Caps39) (i : ℕ) : ℕ :=
  if i = 34 then 10 else
    let d := rankDegree (i+2)
    if h : 3 ≤ d ∧ d ≤ 8 ∧ d.choose 2 = i+2 then
      d+if m ⟨d-3,by omega⟩ then 1 else 0
    else d

def caps39FastBase (m : Caps39) : ℕ :=
  ((List.range 39).map (fun i => fastNominal 39 (caps39Degree m i) 25)).sum +
    fastChoose 37 25

def caps39FastGain (s : ℕ) : ℕ :=
  (min s 5)*(fastCapOne 39 10 25 - fastNominal 39 10 25) +
    (s-5)*(fastCapOne 39 9 25 - fastNominal 39 9 25)

def caps39Base (m : Caps39) : ℕ :=
  (∑ i : Fin 39, nominalNumerator 39 (caps39Degree m i.val) 25) + (37 : ℕ).choose 25

def caps39Gain (s : ℕ) : ℕ :=
  (min s 5)*(oneFixedNumerator 39 10 25 - nominalNumerator 39 10 25) +
    (s-5)*(oneFixedNumerator 39 9 25 - nominalNumerator 39 9 25)

def caps39U : ℕ := guardedChoose 38 25 1

theorem caps39FastBase_eq (m : Caps39) : caps39FastBase m = caps39Base m := by
  simp only [caps39FastBase,caps39Base,fastNominal_eq,fastChoose_eq]
  congr 1

theorem caps39FastGain_eq (s : ℕ) : caps39FastGain s = caps39Gain s := by
  simp [caps39FastGain,caps39Gain,fastCapOne_eq,fastNominal_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem caps39FastSubsetCertificate :
    ∀ m : Caps39,
      fastChoose 39 25 * 20 < caps39FastBase m + caps39FastGain (caps39Need m) ∧
      (caps39Code m = 16 →
        fastChoose 39 25 * 20 < caps39FastBase m + caps39FastGain 8 +
          (fastGuarded 38 25 1 - fastCapOne 39 10 25)) ∧
      (caps39Code m = 56 →
        fastChoose 39 25 * 20 < caps39FastBase m +
          5*(fastGuarded 38 25 1 - fastNominal 39 10 25)) := by
  decide +kernel

theorem caps39SubsetCertificate (m : Caps39) :
    (39 : ℕ).choose 25 * 20 < caps39Base m + caps39Gain (caps39Need m) ∧
    (caps39Code m = 16 →
      (39 : ℕ).choose 25 * 20 < caps39Base m + caps39Gain 8 +
        (caps39U - oneFixedNumerator 39 10 25)) ∧
    (caps39Code m = 56 →
      (39 : ℕ).choose 25 * 20 < caps39Base m +
        5*(caps39U - nominalNumerator 39 10 25)) := by
  simpa only [fastChoose_eq,caps39FastBase_eq,caps39FastGain_eq,caps39U,
    fastGuarded_eq,fastCapOne_eq,fastNominal_eq] using caps39FastSubsetCertificate m

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem caps39_degree_numeric_bounds :
    ∀ (m : Caps39) (i : Fin 39),
      3 ≤ caps39Degree m i.val ∧ caps39Degree m i.val ≤ 10 ∧
      (caps39Degree m i.val = 10 → 34 ≤ i.val) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem caps39_local_numeric_gains :
    ∀ d : Fin 11, 3 ≤ d.val →
      (d.val ≤ 9 →
        fastCapOne 39 9 25 - fastNominal 39 9 25 ≤
          fastCapOne 39 d.val 25 - fastNominal 39 d.val 25) ∧
      fastCapOne 39 10 25 - fastNominal 39 10 25 ≤
        fastCapOne 39 d.val 25 - fastNominal 39 d.val 25 ∧
      fastGuarded 38 25 1 - fastCapOne 39 10 25 ≤
        fastGuarded 38 25 1 - fastCapOne 39 d.val 25 ∧
      fastGuarded 38 25 1 - fastNominal 39 10 25 ≤
        fastGuarded 38 25 1 - fastNominal 39 d.val 25 ∧
      fastNominal 39 d.val 25 ≤ fastCapOne 39 d.val 25 ∧
      fastCapOne 39 d.val 25 ≤ fastGuarded 38 25 1 := by
  decide +kernel

#print axioms caps39FastSubsetCertificate
#print axioms caps39_degree_numeric_bounds
#print axioms caps39_local_numeric_gains
end Wowii384b.Marking

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem two_tier_gain_lower (S D : Finset V) (f : V → ℕ) (a b q : ℕ)
    (hab : a ≤ b) (hD : D.card ≤ q) (ha : ∀ v ∈ S, a ≤ f v)
    (hb : ∀ v ∈ S, v ∉ D → b ≤ f v) :
    min S.card q*a + (S.card-q)*b ≤ ∑ v ∈ S, f v := by
  classical
  let L := S \ D
  let H := S ∩ D
  have hH : H.card ≤ q := (card_le_card inter_subset_right).trans hD
  have hUnion : L ∪ H = S := by
    ext x
    by_cases h : x ∈ D <;> simp [L,H,h]
  have hDis : Disjoint L H :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2)
  have hCLH : L.card + H.card = S.card := by rw [← card_union_of_disjoint hDis,hUnion]
  have hLH : S.card-q ≤ L.card := by omega
  have hS : min S.card q + (S.card-q) = S.card := by omega
  have haH : H.card*a ≤ ∑ v ∈ H, f v := by
    calc
      _ = ∑ _v ∈ H, a := by simp
      _ ≤ _ := sum_le_sum (fun v hv => ha v (mem_inter.mp hv).1)
  have hbL : L.card*b ≤ ∑ v ∈ L, f v := by
    calc
      _ = ∑ _v ∈ L, b := by simp
      _ ≤ _ := sum_le_sum (fun v hv => hb v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2)
  let e := b-a
  have he : a+e = b := by omega
  have hGoal : min S.card q*a + (S.card-q)*b ≤ H.card*a + L.card*b := by
    have hmono : (S.card-q)*e ≤ L.card*e := Nat.mul_le_mul_right _ hLH
    calc
      _ = S.card*a + (S.card-q)*e := by
        have hb' : (S.card-q)*b = (S.card-q)*a + (S.card-q)*e := by rw [← Nat.mul_add,he]
        have hS' : S.card*a = min S.card q*a + (S.card-q)*a := by rw [← Nat.add_mul,hS]
        omega
      _ ≤ S.card*a + L.card*e := Nat.add_le_add_left hmono _
      _ = H.card*a + L.card*b := by
        have hb' : L.card*b = L.card*a + L.card*e := by rw [← Nat.mul_add,he]
        have hS' : S.card*a = L.card*a + H.card*a := by rw [← Nat.add_mul,hCLH]
        omega
  have hSum : (∑ v ∈ S, f v) = (∑ v ∈ L, f v) + (∑ v ∈ H, f v) := by
    rw [← hUnion,Finset.sum_union hDis]
  exact hGoal.trans (by rw [hSum]; omega)

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset
variable {V : Type*} [DecidableEq V]

theorem grow_reserve_to (U R : Finset V) (q : ℕ) (hs : R ⊆ U) (hb : R.card ≤ q) :
    ∃ T : Finset V, R ⊆ T ∧ T ⊆ U ∧ T.card = min q U.card := by
  classical
  have hSize : min q U.card - R.card ≤ (U \ R).card := by
    rw [card_sdiff_of_subset hs]
    exact Nat.sub_le_sub_right (min_le_right _ _) _
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hSize
  have hd : Disjoint R T := Finset.disjoint_left.mpr (fun _ hr ht => (mem_sdiff.mp (hT ht)).2 hr)
  refine ⟨R∪T,subset_union_left,union_subset hs (hT.trans sdiff_subset),?_⟩
  rw [card_union_of_disjoint hd,hc]
  have hh : R.card ≤ min q U.card := le_min hb (card_le_card hs)
  omega

theorem extend_reserve_two (U R A : Finset V) (hRU : R ⊆ U) (hAU : A ⊆ U)
    (hA : 2 ≤ A.card) :
    ∃ T : Finset V, R ⊆ T ∧ T ⊆ U ∧ 2 ≤ (T ∩ A).card ∧
      T.card ≤ R.card + (2-(R∩A).card) := by
  classical
  have hIA : R ∩ A ⊆ A := inter_subset_right
  have hDiff : A \ R = A \ (R ∩ A) := by
    ext x
    by_cases h : x ∈ A <;> simp [h]
  have hD : 2-(R∩A).card ≤ (A \ R).card := by
    rw [hDiff,card_sdiff_of_subset hIA]
    exact Nat.sub_le_sub_right hA _
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hD
  have hdis : Disjoint R S := Finset.disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (hS h₂)).2 h₁)
  have hdis' : Disjoint (R∩A) S := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.disjoint_left.mp hdis) (mem_inter.mp h₁).1 h₂)
  have hsub : (R∩A)∪S ⊆ (R∪S)∩A := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp h).1,(mem_inter.mp h).2⟩
    · exact mem_inter.mpr ⟨mem_union_right _ h,(mem_sdiff.mp (hS h)).1⟩
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdis',hs] at hh
  refine ⟨R∪S,subset_union_left,union_subset hRU (hS.trans (sdiff_subset.trans hAU)),by omega,?_⟩
  rw [card_union_of_disjoint hdis,hs]

theorem reserve_two_hits_of_budget (U L A B : Finset V) (q : ℕ)
    (hLU : L ⊆ U) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hbudget : L.card + (2-(L∩A).card) + (2-(L∩B).card) ≤ q) :
    ∃ R : Finset V, L ⊆ R ∧ R ⊆ U ∧ R.card ≤ q ∧
      2 ≤ (R∩A).card ∧ 2 ≤ (R∩B).card := by
  obtain ⟨L',hL,hL'U,hL'A,hL'⟩ := extend_reserve_two U L A hLU hAU hA
  obtain ⟨R,hLR,hRU,hRB,hR⟩ := extend_reserve_two U L' B hL'U hBU hB
  have hA' : L'∩A ⊆ R∩A := fun _ h => mem_inter.mpr ⟨hLR (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  have hB' : L∩B ⊆ L'∩B := fun _ h => mem_inter.mpr ⟨hL (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  have hcB := card_le_card hB'
  exact ⟨R,hL.trans hLR,hRU,by omega,hL'A.trans (card_le_card hA'),hRB⟩

theorem reserve_two_hits_cardinal (U L A B : Finset V) (q : ℕ)
    (hLU : L ⊆ U) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hL : L.card = 2) (hA : A.card = 3) (hB : B.card = 4)
    (hq : 4 ≤ q) (hU : U.card ≤ q+3) :
    ∃ R : Finset V, L ⊆ R ∧ R ⊆ U ∧ R.card ≤ q ∧
      2 ≤ (R∩A).card ∧ 2 ≤ (R∩B).card := by
  classical
  by_cases hgood : L.card + (2-(L∩A).card) + (2-(L∩B).card) ≤ q
  · exact reserve_two_hits_of_budget U L A B q hLU hAU hBU (by omega) (by omega) hgood
  have hq6 : q ≤ 5 := by omega
  by_cases hI : (A∩B).Nonempty
  · obtain ⟨z,hz⟩ := hI
    obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
    have hzU := hAU hzA
    let K := insert z L
    have hKU : K ⊆ U := insert_subset hzU hLU
    have hCardK : K.card ≤ 3 := (card_insert_le z L).trans (by omega)
    have hK1 (D : Finset V) (hD : z ∈ D) : 1 ≤ (K∩D).card :=
      card_pos.mpr ⟨z,mem_inter.mpr ⟨mem_insert_self _ _,hD⟩⟩
    have hKL : L ⊆ K := subset_insert z L
    by_cases hq5 : 5 ≤ q
    · have hbg : K.card+(2-(K∩A).card)+(2-(K∩B).card) ≤ q := by
        have ha := hK1 A hzA
        have hb := hK1 B hzB
        omega
      obtain ⟨R,hKR,hRU,hRc,ha,hb⟩ := reserve_two_hits_of_budget U K A B q hKU hAU hBU (by omega) (by omega) hbg
      exact ⟨R,hKL.trans hKR,hRU,hRc,ha,hb⟩
    · by_cases hLA : (L∩A).Nonempty
      · obtain ⟨u,hu⟩ := hLA
        have hnB : (L∩B).card = 0 := by
          have hU' : 0 < (L∩A).card := card_pos.mpr ⟨u,hu⟩
          omega
        have hzL : z ∉ L := by
          intro h
          have hbad : 0 < (L∩B).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨h,hzB⟩⟩
          omega
        have h2 : 2 ≤ (K∩A).card :=
          one_lt_card_iff_nontrivial.mpr ⟨z,mem_inter.mpr ⟨mem_insert_self _ _,hzA⟩,
            u,mem_inter.mpr ⟨hKL (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩,
            fun e => hzL (e.symm ▸ (mem_inter.mp hu).1)⟩
        have hbg : K.card+(2-(K∩A).card)+(2-(K∩B).card) ≤ q := by
          have hb := hK1 B hzB
          omega
        obtain ⟨R,hKR,hRU,hRc,ha,hb⟩ := reserve_two_hits_of_budget U K A B q hKU hAU hBU (by omega) (by omega) hbg
        exact ⟨R,hKL.trans hKR,hRU,hRc,ha,hb⟩
      · by_cases hLB : (L∩B).Nonempty
        · obtain ⟨u,hu⟩ := hLB
          have hzL : z ∉ L := fun hzL => hLA ⟨z,mem_inter.mpr ⟨hzL,hzA⟩⟩
          have h2 : 2 ≤ (K∩B).card :=
            one_lt_card_iff_nontrivial.mpr ⟨z,mem_inter.mpr ⟨mem_insert_self _ _,hzB⟩,
              u,mem_inter.mpr ⟨hKL (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩,
              fun e => hzL (e.symm ▸ (mem_inter.mp hu).1)⟩
          have hbg : K.card+(2-(K∩A).card)+(2-(K∩B).card) ≤ q := by
            have ha := hK1 A hzA
            omega
          obtain ⟨R,hKR,hRU,hRc,ha,hb⟩ := reserve_two_hits_of_budget U K A B q hKU hAU hBU (by omega) (by omega) hbg
          exact ⟨R,hKL.trans hKR,hRU,hRc,ha,hb⟩
        · have hd : Disjoint L (A∪B) := Finset.disjoint_left.mpr (fun x hx hy =>
            (mem_union.mp hy).elim (fun h => hLA ⟨x,mem_inter.mpr ⟨hx,h⟩⟩)
              (fun h => hLB ⟨x,mem_inter.mpr ⟨hx,h⟩⟩))
          have hbound := card_le_card (union_subset hLU (union_subset hAU hBU))
          rw [card_union_of_disjoint hd] at hbound
          have hcard := card_union_add_card_inter A B
          have h2 : 2 ≤ (A∩B).card := by omega
          obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq h2
          have hD₁ := hD.trans (inter_subset_left : A∩B ⊆ A)
          have hD₂ := hD.trans (inter_subset_right : A∩B ⊆ B)
          refine ⟨L∪D,subset_union_left,union_subset hLU (hD₁.trans hAU),?_,?_,?_⟩
          · exact (card_union_le _ _).trans (by omega)
          · exact hDc ▸ card_le_card (subset_inter (subset_union_right : D ⊆ L∪D) hD₁)
          · exact hDc ▸ card_le_card (subset_inter (subset_union_right : D ⊆ L∪D) hD₂)
  · have hdis : Disjoint A B := Finset.disjoint_left.mpr
      (fun x hx hy => hI ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
    have hAB : (A∪B).card = 7 := by rw [card_union_of_disjoint hdis,hA,hB]
    have hLAUB := card_le_card (union_subset hLU (union_subset hAU hBU))
    have hcard := card_union_add_card_inter L (A∪B)
    have hMeet : 0 < (L ∩ (A∪B)).card := by omega
    obtain ⟨z,hz⟩ := card_pos.mp hMeet
    obtain ⟨hzL,hzAB⟩ := mem_inter.mp hz
    have hExtra : 1 ≤ (L∩A).card + (L∩B).card := by
      rcases mem_union.mp hzAB with ha | hb
      · have hp := card_pos.mpr ⟨z,mem_inter.mpr ⟨hzL,ha⟩⟩
        omega
      · have hp := card_pos.mpr ⟨z,mem_inter.mpr ⟨hzL,hb⟩⟩
        omega
    have hbg : L.card+(2-(L∩A).card)+(2-(L∩B).card) ≤ q := by
      by_cases hq5 : 5 ≤ q
      · omega
      · have hABU : A∪B = U := by
          apply eq_of_subset_of_card_le (union_subset hAU hBU)
          omega
        have hSplit : (L∩A)∪(L∩B) = L := by
          ext x
          constructor
          · intro h
            exact (mem_union.mp h).elim (fun x => (mem_inter.mp x).1) (fun x => (mem_inter.mp x).1)
          · intro h
            have h2 : x ∈ A∪B := hABU.symm ▸ hLU h
            exact (mem_union.mp h2).elim (fun z => mem_union_left _ (mem_inter.mpr ⟨h,z⟩))
              (fun z => mem_union_right _ (mem_inter.mpr ⟨h,z⟩))
        have hd : Disjoint (L∩A) (L∩B) := Finset.disjoint_left.mpr
          (fun _ a b => (Finset.disjoint_left.mp hdis) (mem_inter.mp a).2 (mem_inter.mp b).2)
        have hSum := card_union_of_disjoint hd
        rw [hSplit] at hSum
        omega
    exact reserve_two_hits_of_budget U L A B q hLU hAU hBU (by omega) (by omega) hbg

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem high39_rank36_upgrade (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G)) (ht : (countSet G).card ≤ 41)
    (e : Fin 39 → (highVertices G : Set V)) (hMono : StrictMono (fun i => triangleCount G (e i).val))
    (i : Fin 39) (hi : 34 ≤ i.val) (hr : 36 ≤ triangleCount G (e i).val) :
    10 ≤ (cutNbrs G (e i).val).card := by
  classical
  let v := (e i).val
  change 10 ≤ (cutNbrs G v).card
  change 36 ≤ triangleCount G v at hr
  have hc := triangleCount_le_choose_cutNbrs G v
  by_contra hn
  have h9 : (cutNbrs G v).card ≤ 9 := by omega
  have hdeg : (cutNbrs G v).card = 9 := by
    by_contra hh
    have h8 : (cutNbrs G v).card ≤ 8 := by omega
    have hChoose := Nat.choose_le_choose 2 h8
    have h28 : (8 : ℕ).choose 2 = 28 := by decide
    rw [h28] at hChoose
    change 36 ≤ triangleCount G v at hr
    omega
  have hEq : triangleCount G v = (cutNbrs G v).card.choose 2 := by
    rw [hdeg] at hc ⊢
    have h36 : (9 : ℕ).choose 2 = 36 := by decide
    rw [h36] at hc ⊢
    change 36 ≤ triangleCount G v at hr
    omega
  let f (j : Fin 34) : ℕ := triangleCount G (e ⟨j.val,by have := j.isLt; omega⟩).val
  let D : Finset ℕ := univ.image f
  have hD : D.card = 34 := by
    have hinj : Function.Injective f := by
      intro a b h
      have H := hMono.injective h
      exact Fin.ext (congrArg (fun j : Fin 39 => j.val) H)
    dsimp [D]
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hDsub : D ⊆ countSet G := by
    intro k hk
    obtain ⟨j,_,hj⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(e ⟨j.val,by have := j.isLt; omega⟩).val,mem_univ _,hj⟩
  have hDlo (k : ℕ) (hk : k ∈ D) : k < triangleCount G v := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact hMono (show (⟨j.val,_⟩ : Fin 39) < i from Fin.lt_def.mpr (j.isLt.trans_le hi))
  have hBound := triangle_cap_capacity_prior G hInj v D hDsub hDlo hEq
  rw [hdeg,hD] at hBound
  omega


set_option maxRecDepth 5000 in
theorem caps39Rank_info :
    ∀ j : Fin 6, caps39Rank j < 39 ∧
      caps39Rank j + 2 = (j.val+3).choose 2 ∧
      rankDegree (caps39Rank j + 2) = j.val+3 := by decide +kernel

theorem caps39Rank_inj : Function.Injective caps39Rank := by
  intro i j h
  apply Fin.ext
  have hi := (caps39Rank_info i).2.2
  have hj := (caps39Rank_info j).2.2
  rw [h,hj] at hi
  omega

/-- Actual cap data at exact ranks in a canonical forty-one-vertex graph.
Each false bit produces a clique center of degree j+3. These centers have
only high neighbors and are pairwise nonadjacent. -/
theorem exists_order41_ranked_cap_family (G : SimpleGraph V)
    (hInj : Function.Injective (triangleCount G))
    (ht : (countSet G).card = 41) (hP : (highVertices G).card = 39)
    (hMin : ∀ v ∈ highVertices G, 2 ≤ triangleCount G v) :
    ∃ (e : Fin 39 ≃ (highVertices G : Set V)) (m : Caps39) (c : Fin 6 ↪ V),
      (∀ j, c j = (e ⟨caps39Rank j,(caps39Rank_info j).1⟩).val) ∧
      (∀ i : Fin 39, caps39Degree m i.val ≤ (cutNbrs G (e i).val).card) ∧
      (∀ j, m j = false → (cutNbrs G (c j)).card = j.val+3 ∧
        G.IsClique (↑(insert (c j) (cutNbrs G (c j))) : Set V) ∧
        cutNbrs G (c j) ⊆ highVertices G) ∧
      (∀ i j, m i = false → m j = false → ¬ G.Adj (c i) (c j)) := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  obtain ⟨e0,hMono0⟩ := exists_sorted_high_counts G hInj
  let e : Fin 39 ≃ (P : Set V) := (finCongr hP.symm).trans e0
  have hMono : StrictMono (fun i => triangleCount G (e i).val) := by
    intro i j h
    exact hMono0 (Fin.lt_def.mpr (show i.val < j.val from h))
  have hRank (i : Fin 39) : i.val+2 ≤ triangleCount G (e i).val := by
    rw [Nat.add_comm]
    exact strictMono_fin_lower _ hMono _ (fun j => hMin _ (e j).prop) i
  let slot (j : Fin 6) : Fin 39 := ⟨caps39Rank j,(caps39Rank_info j).1⟩
  let c : Fin 6 ↪ V := ⟨fun j => (e (slot j)).val,fun i j h =>
    caps39Rank_inj (congrArg Fin.val (e.injective (Subtype.ext h)))⟩
  let m : Caps39 := fun j => decide (j.val+3 < (N (c j)).card)
  have hD0 (i : Fin 39) : rankDegree (i.val+2) ≤ (N (e i).val).card := by
    exact rank_degree_lower _ _ (by have := i.isLt; omega) (mem_highVertices.1 (e i).prop)
      ((hRank i).trans (triangleCount_le_choose_cutNbrs G _))
  have hBase (j : Fin 6) : j.val+3 ≤ (N (c j)).card := by
    have hh := hD0 (slot j)
    change rankDegree (caps39Rank j+2) ≤ (N (c j)).card at hh
    rw [(caps39Rank_info j).2.2] at hh
    exact hh
  have hCenters (j : Fin 6) (h : m j = false) :
      (N (c j)).card = j.val+3 ∧ G.IsClique (↑(insert (c j) (N (c j))) : Set V) ∧
        N (c j) ⊆ P := by
    have hUp : ¬ j.val+3 < (N (c j)).card := of_decide_eq_false h
    have hEqD : (N (c j)).card = j.val+3 := by have := hBase j; omega
    have hl := hRank (slot j)
    change caps39Rank j+2 ≤ triangleCount G (c j) at hl
    rw [(caps39Rank_info j).2.1] at hl
    have hu := triangleCount_le_choose_cutNbrs G (c j)
    change triangleCount G (c j) ≤ (N (c j)).card.choose 2 at hu
    have hEq : triangleCount G (c j) = (N (c j)).card.choose 2 := by
      rw [hEqD] at hu ⊢
      omega
    have hcl := closed_clique_of_triangle_cap G (c j) hEq
    have hNbr : N (c j) ⊆ P := by
      intro v hv
      apply two_triangle_count_is_high G
      have hL := clique_triangle_lower G (insert (c j) (N (c j))) v (mem_insert_of_mem hv) hcl
      rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.1 h)),hEqD,
        show j.val+3+1-1 = j.val+3 by omega] at hL
      exact (show 2 ≤ (3 : ℕ).choose 2 by decide).trans
        ((Nat.choose_le_choose 2 (by omega)).trans hL)
    exact ⟨hEqD,hcl,hNbr⟩
  refine ⟨e,m,c,fun _ => rfl,?_,hCenters,?_⟩
  · intro i
    unfold caps39Degree
    by_cases hi : i.val = 34
    · rw [if_pos hi]
      exact high39_rank36_upgrade G hInj ht.le e hMono i (by omega)
        (show 36 ≤ triangleCount G (e i).val from by simpa [hi] using hRank i)
    · rw [if_neg hi]
      let d := rankDegree (i.val+2)
      change (if hd : 3 ≤ d ∧ d ≤ 8 ∧ d.choose 2 = i.val+2
        then d + (if m ⟨d-3,by omega⟩ then 1 else 0) else d) ≤ (N (e i).val).card
      split
      · rename_i hd
        let j : Fin 6 := ⟨d-3,by omega⟩
        have hj : j.val+3 = d := by change d-3+3 = d; omega
        have hr : caps39Rank j = i.val := by
          have hh := (caps39Rank_info j).2.1
          rw [hj,hd.2.2] at hh
          omega
        have hai : slot j = i := Fin.ext hr
        have hci : c j = (e i).val := congrArg (fun k => (e k).val) hai
        change d + (if m j then 1 else 0) ≤ _
        by_cases hm : m j = true
        · have hh : j.val+3 < (N (c j)).card := of_decide_eq_true hm
          rw [hci,hj] at hh
          simp [hm]
          omega
        · have hh : m j = false := Bool.eq_false_iff.mpr hm
          simpa [hh] using hD0 i
      · exact hD0 i
  · intro i j hi hj hAdj
    by_cases hEq : i = j
    · exact G.irrefl (hEq ▸ hAdj)
    · have h1 := hCenters i hi
      have h2 := hCenters j hj
      exact nonadj_simplicial_centers_of_degree_ne G (c i) (c j) h1.2.1 h2.2.1
        (fun h => hEq (Fin.ext (by rw [h1.1,h2.1] at h; omega))) hAdj

#print axioms exists_order41_ranked_cap_family
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem withCapOmissions_subset (P L C K : Finset V) (N : V → Finset V)
    (hK : K ⊆ P) : withCapOmissions N L C K ⊆ P∪L := by
  classical
  intro v hv
  rcases mem_union.mp hv with h | h
  · rcases mem_union.mp h with h | h
    · exact mem_union_left _ (hK (omitMarked_subset _ _ h))
    · exact mem_union_right _ (mem_filter.mp h).1
  · exact mem_union_left _ (hK (mem_filter.mp h).1)

theorem fixed_promise_cap_marginal
    (P L C : Finset V) (N : V → Finset V) (v a : V) (d k : ℕ)
    (hv : v ∈ P) (hvC : v ∉ C) (hself : v ∉ N v)
    (ha : a ∈ N v) (hpromise : capPromise N P C v a)
    (hd : 1 ≤ d) (hDeg : d ≤ (N v).card) (hCap : d ≤ P.card-1) :
    oneFixedNumerator P.card d k ≤ ((P.powersetCard k).filter
      (fun K => v ∈ withCapOmissions N L C K)).card := by
  rcases hpromise with hLow | ⟨hc,hLink⟩
  · apply (actual_degree_one_fixed P N v a d k hv hself ha hLow hd hDeg (hCap.trans (by omega))).trans
    apply omission_incidence_mono _ _ _ (fun K _ => ?_) v
    intro _ hv
    exact augment_subset_withCapOmissions N L C K (mem_union_left _ hv)
  · exact actual_degree_one_cap_fixed P L C N v a d k hv hvC hself hc ha hLink hd hDeg
      (hCap.trans (by omega))

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxRecDepth 8000 in
theorem caps39_apply_marginals (G : SimpleGraph V)
    (P : Finset V) (hP : P.card = 39) (x : V) (hxP : x ∉ P)
    (hx2 : (cutNbrs G x).card = 2) (e : Fin 39 ≃ (P : Set V)) (m : Caps39)
    (C : Finset V) (extra : V → ℕ)
    (hMarg : ∀ v (hv : v ∈ P),
      nominalNumerator 39 (caps39Degree m (e.symm ⟨v,hv⟩).val) 25 + extra v ≤
      ((P.powersetCard 25).filter (fun K => v ∈ withCapOmissions (cutNbrs G) {x} C K)).card)
    (hScore : (39 : ℕ).choose 25 * 20 < caps39Base m + ∑ v ∈ P, extra v) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let N := cutNbrs G
  let L : Finset V := {x}
  let O := withCapOmissions N L C
  let B (v : V) : ℕ := if hv : v ∈ P then
      nominalNumerator 39 (caps39Degree m (e.symm ⟨v,hv⟩).val) 25 + extra v
    else (37 : ℕ).choose 25
  have hLow : (37 : ℕ).choose 25 ≤ ((P.powersetCard 25).filter (fun K => x ∈ O K)).card := by
    have hF := low_nominal_lower P L N x 25 2
      (mem_singleton_self _) hx2.ge ((card_le_card inter_subset_right).trans hx2.le)
    rw [hP] at hF
    exact hF.trans (omission_incidence_mono _ _ _ (fun K _ =>
      augment_subset_withCapOmissions N L C K) x)
  have hHighSum : (∑ v ∈ P, B v) =
      (∑ i : Fin 39, nominalNumerator 39 (caps39Degree m i.val) 25) + ∑ v ∈ P, extra v := by
    calc
      _ = ∑ v : P, B v.val := (Finset.sum_coe_sort P B).symm
      _ = ∑ v : P, (nominalNumerator 39 (caps39Degree m (e.symm v).val) 25 + extra v.val) := by
        apply sum_congr rfl
        intro v _
        exact dif_pos v.prop
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_coe_sort P extra]
        apply congrArg (fun n : ℕ => n + ∑ v ∈ P, extra v)
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hDis : Disjoint P L :=
    Finset.disjoint_left.mpr fun _ hv hx => hxP (mem_singleton.mp hx ▸ hv)
  have hSum : (∑ v ∈ P∪L, B v) = caps39Base m + ∑ v ∈ P, extra v := by
    rw [Finset.sum_union hDis,hHighSum,sum_singleton,show B x = (37 : ℕ).choose 25 from dif_neg hxP]
    simp only [caps39Base,Nat.add_right_comm]
  have hNum : (P.powersetCard 25).card * 20 < ∑ v ∈ P ∪ L, B v := by
    rw [card_powersetCard,hP,hSum]
    exact hScore
  have hLocal (v : V) (hv : v ∈ P ∪ L) :
      B v ≤ ((P.powersetCard 25).filter (fun K => v ∈ O K)).card := by
    rcases mem_union.mp hv with hp | hl
    · rw [show B v = nominalNumerator 39 (caps39Degree m (e.symm ⟨v,hp⟩).val) 25 + extra v from dif_pos hp]
      exact hMarg v hp
    · have he : v = x := mem_singleton.mp hl
      subst v
      rwa [show B x = (37 : ℕ).choose 25 from dif_neg hxP]
  obtain ⟨K,hK,hCard⟩ := exists_omission_gt_of_lower_bounds (P∪L) (P.powersetCard 25)
    O (fun K hK => withCapOmissions_subset P L C K N (mem_powersetCard.mp hK).1)
    20 B hLocal hNum
  refine ⟨O K,?_,hCard⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound N L C K
    (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm)
    (by
      intro v hv w hw h
      have he : v=x := mem_singleton.mp hv
      have hf : w=x := mem_singleton.mp hw
      exact G.irrefl (mem_cutNbrs.1 (he ▸ hf ▸ h))) v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

#print axioms caps39_apply_marginals
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem caps39_sponsor_omission (G : SimpleGraph V)
    (P : Finset V) (hP : P.card = 39) (x : V) (hxP : x ∉ P)
    (hx2 : (cutNbrs G x).card = 2) (e : Fin 39 ≃ (P : Set V)) (m : Caps39)
    (C S D : Finset V)
    (hD : D ⊆ S) (hSP : S ⊆ P)
    (hAct : ∀ i : Fin 39, caps39Degree m i.val ≤ (cutNbrs G (e i).val).card)
    (hS : ∀ v ∈ S, v ∉ C ∧ ∃ a ∈ cutNbrs G v, capPromise (cutNbrs G) P C v a)
    (hDD : ∀ v ∈ D, ∃ a b, a ∈ cutNbrs G v ∧ b ∈ cutNbrs G v ∧ a ≠ b ∧
      capPromise (cutNbrs G) P C v a ∧ capPromise (cutNbrs G) P C v b)
    (hScore : (39 : ℕ).choose 25 * 20 <
      caps39Base m + caps39Gain S.card + D.card*(caps39U-oneFixedNumerator 39 10 25)) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let N := cutNbrs G
  let L : Finset V := {x}
  let dg (v : V) := if hv : v ∈ P then caps39Degree m (e.symm ⟨v,hv⟩).val else 0
  let A (d : ℕ) := oneFixedNumerator 39 d 25
  let H (d : ℕ) := nominalNumerator 39 d 25
  let U := caps39U
  let δ := U-A 10
  let Big := S.filter (fun v => 10 ≤ dg v)
  let ex1 (v : V) := if v ∈ S then A (dg v) - H (dg v) else 0
  let ex2 (v : V) := if v ∈ D then δ else 0
  let extra (v : V) := ex1 v + ex2 v
  have hd (v : V) (hv : v ∈ P) : dg v = caps39Degree m (e.symm ⟨v,hv⟩).val := dif_pos hv
  have hb (v : V) (hv : v ∈ P) : 3 ≤ dg v ∧ dg v ≤ 10 ∧
      (dg v = 10 → 34 ≤ (e.symm ⟨v,hv⟩).val) := by
    simpa only [hd v hv] using caps39_degree_numeric_bounds m (e.symm ⟨v,hv⟩)
  have hl (v : V) (hv : v ∈ P) :
      (dg v ≤ 9 → A 9-H 9 ≤ A (dg v)-H (dg v)) ∧
      A 10-H 10 ≤ A (dg v)-H (dg v) ∧ δ ≤ U-A (dg v) ∧
      H (dg v) ≤ A (dg v) ∧ A (dg v) ≤ U := by
    have hB := (hb v hv).1
    have hC := (hb v hv).2.1
    have hh := caps39_local_numeric_gains ⟨dg v,by omega⟩ hB
    simp only [fastCapOne_eq,fastNominal_eq,fastGuarded_eq] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  have hBig : Big.card ≤ 5 := by
    let T := (univ : Finset (Fin 39)).filter (fun i => 34 ≤ i.val)
    have hTc : T.card = 5 := by decide
    let f (v : V) (hv : v ∈ Big) : Fin 39 := e.symm ⟨v,hSP (mem_filter.mp hv).1⟩
    have hT : Big.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun v => if h : v ∈ Big then f v h else 0)
      · intro v hv
        change v ∈ Big at hv
        simp only [dif_pos hv]
        have hp := hSP (mem_filter.mp hv).1
        have hn := (mem_filter.mp hv).2
        have he : dg v = 10 := le_antisymm (hb v hp).2.1 hn
        exact mem_filter.mpr ⟨mem_univ _, (hb v hp).2.2 he⟩
      · intro a ha b hb h
        change a ∈ Big at ha
        change b ∈ Big at hb
        simp only [dif_pos ha,dif_pos hb] at h
        exact congrArg Subtype.val (e.symm.injective h)
    exact hT.trans hTc.le
  have hTier : caps39Gain S.card ≤ ∑ v ∈ S, (A (dg v)-H (dg v)) := by
    have hG : A 10-H 10 ≤ A 9-H 9 := by
      have hh := (caps39_local_numeric_gains (9 : Fin 11) (by decide)).2.1
      have h9 : (9 : Fin 11).val = (9 : ℕ) := by decide
      simpa only [h9,fastCapOne_eq,fastNominal_eq,A,H] using hh
    exact two_tier_gain_lower S Big (fun v => A (dg v)-H (dg v)) (A 10-H 10) (A 9-H 9) 5
      hG hBig (fun v hv => (hl v (hSP hv)).2.1)
      (fun v hv hnot => (hl v (hSP hv)).1 (by
        have h : ¬ 10 ≤ dg v := fun hh => hnot (mem_filter.mpr ⟨hv,hh⟩)
        omega))
  have hSum1 : (∑ v ∈ P, ex1 v) = ∑ v ∈ S, (A (dg v) - H (dg v)) := by
    change (∑ v ∈ P, if v∈S then A (dg v)-H (dg v) else 0) = _
    rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
  have hSum2 : (∑ v ∈ P, ex2 v) = D.card*δ := by
    change (∑ v ∈ P, if v∈D then δ else 0) = _
    rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hD.trans hSP)]
    simp
  have hExtra : caps39Gain S.card+D.card*δ ≤ ∑ v ∈ P, extra v := by
    change _ ≤ ∑ v ∈ P, (ex1 v + ex2 v)
    rw [sum_add_distrib,hSum1,hSum2]
    omega
  have hMarg (v : V) (hv : v ∈ P) :
      H (dg v) + extra v ≤
        ((P.powersetCard 25).filter (fun K => v ∈ withCapOmissions N L C K)).card := by
    have hN : dg v ≤ (N v).card := by
      rw [hd v hv]
      simpa only [Equiv.apply_symm_apply] using hAct (e.symm ⟨v,hv⟩)
    have hs0 : v ∉ N v := fun h => G.irrefl (mem_cutNbrs.1 h)
    have hCap : dg v ≤ P.card-1 := (hb v hv).2.1.trans (by omega)
    by_cases hvS : v ∈ S
    · obtain ⟨hvC,a,ha,haP⟩ := hS v hvS
      by_cases hvD : v ∈ D
      · obtain ⟨a',b',ha',hb',hab,haP',hbP'⟩ := hDD v hvD
        have hh := actual_two_cap_promises_marginal P C L N v a' b' 25 hv hvC ha' hb' hab haP' hbP'
        rw [hP] at hh
        change U ≤ _ at hh
        refine (show H (dg v) + extra v ≤ U from ?_).trans hh
        simp only [extra,ex1,ex2,hvS,hvD,if_true]
        have hh' := hl v hv
        omega
      · have hh := fixed_promise_cap_marginal P L C N v a (dg v) 25 hv hvC hs0 ha haP
          (by have := (hb v hv).1; omega) hN hCap
        rw [hP] at hh
        change A (dg v) ≤ _ at hh
        refine (show H (dg v)+extra v ≤ A (dg v) from ?_).trans hh
        simp only [extra,ex1,ex2,hvS,hvD,if_true,if_false]
        have hh' := hl v hv
        omega
    · have hND : v ∉ D := fun h => hvS (hD h)
      have hm := actual_degree_baseline P N v (dg v) 25 hv hs0 hN hCap
      rw [hP] at hm
      change H (dg v) ≤ _ at hm
      simp only [extra,ex1,ex2,hvS,hND,if_false,Nat.add_zero]
      apply hm.trans
      apply omission_incidence_mono _ _ _ (fun K _ => ?_) v
      intro _ hv
      exact augment_subset_withCapOmissions N L C K (mem_union_left _ hv)
  apply caps39_apply_marginals G P hP x hxP hx2 e m C extra
  · intro v hv
    simpa only [H,hd v hv,N,L] using hMarg v hv
  · have hh : caps39Gain S.card + D.card*(caps39U-oneFixedNumerator 39 10 25) ≤
        ∑ v ∈ P, extra v := hExtra
    exact hScore.trans_le (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hh _)

#print axioms caps39_sponsor_omission
end Wowii384b.Kernel

namespace Wowii384b.Marking
open Finset

def caps39Alive (m : Caps39) : Finset (Fin 6) := univ.filter (fun j => m j = false)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem caps39_largest_center :
    ∀ m : Caps39, caps39High m = 0 ∨
      ∃ j : Fin 6, j ∈ caps39Alive m ∧ caps39High m = j.val+3 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem caps39_pattern_shapes :
    ∀ m : Caps39,
      (caps39Code m = 0 → (caps39Alive m).card=6 ∧ 0 ∈ caps39Alive m ∧ 1 ∈ caps39Alive m) ∧
      (caps39Code m = 16 → 5 ∈ caps39Alive m) ∧
      (caps39Code m = 32 → (caps39Alive m).card=5 ∧ 0 ∈ caps39Alive m ∧ 1 ∈ caps39Alive m) ∧
      (caps39Code m = 48 → (caps39Alive m).card=4 ∧ 0 ∈ caps39Alive m ∧ 1 ∈ caps39Alive m) ∧
      (caps39Code m = 56 → (caps39Alive m).card=3 ∧ 0 ∈ caps39Alive m ∧
        1 ∈ caps39Alive m ∧ 2 ∈ caps39Alive m ∧
        ∀ j ∈ caps39Alive m, j = 0 ∨ j = 1 ∨ j = 2) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem caps39_cut_patterns (m : Caps39) :
    caps39Code m = 0 ∨ caps39Code m = 16 ∨ caps39Code m = 32 ∨ caps39Code m = 48 ∨
        caps39Code m = 56 ∨ caps39Need m = caps39High m := by
  have h : ∀ n : ℕ, n = 0 ∨ n = 16 ∨ n = 32 ∨ n = 48 ∨ n = 56 ∨
      (match n with | 0 => 10 | 16 => 9 | 32 => 9 | 48 => 8 | 56 => 6 | _ => caps39High m) =
        caps39High m := by
    intro n
    split <;> simp_all
  exact h (caps39Code m)

theorem caps39Gain_mono : Monotone caps39Gain := by
  intro a b h
  unfold caps39Gain
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (min_le_min_right _ h))
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _))

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem card_inter_ge_of_small_complement (U R A : Finset V)
    (hRU : R ⊆ U) (hAU : A ⊆ U) :
    A.card + R.card ≤ U.card + (R∩A).card := by
  have h := card_le_card (union_subset hRU hAU)
  have he := card_union_add_card_inter R A
  omega

theorem caps39_reserve_or_large (G : SimpleGraph V) (c : Fin 6 ↪ V) (I : Finset (Fin 6))
    (x : V) (hxC : x ∉ I.map c)
    (hHi : (highVertices G).card = 39)
    (hN2 : (cutNbrs G x).card = 2)
    (hI0 : 0 ∈ I) (hI1 : 1 ∈ I)
    (hIc : 4 ≤ I.card)
    (hN : ∀ j ∈ I, (cutNbrs G (c j)).card = j.val+3)
    (hAll : ∀ w ∈ insert x (I.map c), cutNbrs G w ⊆ highVertices G \ insert x (I.map c))
    (hC : ∀ w ∈ insert x (I.map c), G.IsClique (↑(cutNbrs G w) : Set V)) :
    I.card+4 ≤ ((insert x (I.map c)).biUnion (cutNbrs G)).card ∨
      ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let C := insert x (I.map c)
  let U := C.biUnion (cutNbrs G)
  let L := cutNbrs G x
  let A := cutNbrs G (c 0)
  let B := cutNbrs G (c 1)
  have hNU {w : V} (hw : w ∈ C) : cutNbrs G w ⊆ U :=
    fun _ h => mem_biUnion.mpr ⟨w,hw,h⟩
  have hx : x ∈ C := mem_insert_self _ _
  have h0 : c 0 ∈ C := mem_insert_of_mem (mem_map.mpr ⟨0,hI0,rfl⟩)
  have h1 : c 1 ∈ C := mem_insert_of_mem (mem_map.mpr ⟨1,hI1,rfl⟩)
  by_cases hBig : I.card+4 ≤ U.card
  · exact Or.inl hBig
  have hA : A.card = 3 := hN 0 hI0
  have hB : B.card = 4 := hN 1 hI1
  obtain ⟨R,hLR,hRU,hR,hRA,hRB⟩ :=
    reserve_two_hits_cardinal U L A B I.card (hNU hx) (hNU h0) (hNU h1) hN2 hA hB hIc (by omega)
  obtain ⟨T,hRT,hTU,hT⟩ := grow_reserve_to U R I.card hRU hR
  have hL : L ⊆ T := hLR.trans hRT
  have hT3 : U.card ≤ T.card+3 := by omega
  have hHit (w : V) (hw : w ∈ C) : 2 ≤ (T∩cutNbrs G w).card := by
    rcases mem_insert.mp hw with rfl | h
    · suffices hh : T∩L = L by rw [hh]; exact hN2.ge
      exact inter_eq_right.mpr hL
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      by_cases hz : j = 0
      · subst j
        exact hRA.trans (card_le_card (fun _ h => mem_inter.mpr ⟨hRT (mem_inter.mp h).1,(mem_inter.mp h).2⟩))
      · by_cases hO : j = 1
        · subst j
          exact hRB.trans (card_le_card (fun _ h => mem_inter.mpr ⟨hRT (mem_inter.mp h).1,(mem_inter.mp h).2⟩))
        · have hBig : 2 ≤ j.val := by
            by_contra hh
            have he : j = 0 ∨ j = 1 := by
              by_cases h : j.val = 0
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by omega))
            exact he.elim hz hO
          have hb := hN j hj
          have hh := card_inter_ge_of_small_complement U T _ hTU
            (hNU (mem_insert_of_mem (mem_map.mpr ⟨j,hj,rfl⟩)))
          omega
  have hCutC : C.card = I.card + 1 := by
    rw [card_insert_of_notMem hxC,card_map]
  have hCutCH : (C ∩ highVertices G).card = I.card := by
    have hs : C ∩ highVertices G = I.map c := by
      -- The caller does not need x to be high: it has degree exactly two.
      ext w
      constructor
      · intro hw
        rcases mem_insert.mp (mem_inter.mp hw).1 with rfl | h
        · have h := mem_highVertices.mp (mem_inter.mp hw).2
          omega
        · exact h
      · intro hw
        have hwC : w ∈ C := mem_insert_of_mem hw
        have hdeg : 3 ≤ (cutNbrs G w).card := by
          obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
          have := hN j hj
          omega
        exact mem_inter.mpr ⟨hwC,mem_highVertices.mpr hdeg⟩
    rw [hs,card_map]
  have hComp : (highVertices G \ C).card = 39-I.card := by
    have hh := card_sdiff_add_card_inter (highVertices G) C
    rw [inter_comm] at hh
    omega
  exact Or.inr (omission_with_center_reserve G C T 21 hAll hC hTU hHit (by omega))

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem caps39_saturation_omission (G : SimpleGraph V)
    (P : Finset V) (hP : P.card = 39) (x : V) (hxP : x ∉ P)
    (hx2 : (cutNbrs G x).card = 2) (e : Fin 39 ≃ (P : Set V)) (m : Caps39)
    (C S : Finset V) (hSc : S.card = 5) (hSP : S ⊆ P)
    (hAct : ∀ i : Fin 39, caps39Degree m i.val ≤ (cutNbrs G (e i).val).card)
    (hS : ∀ v ∈ S, v ∉ C ∧ ∃ a b, a ∈ cutNbrs G v ∧ b ∈ cutNbrs G v ∧ a ≠ b ∧
      capPromise (cutNbrs G) P C v a ∧ capPromise (cutNbrs G) P C v b)
    (h56 : caps39Code m = 56) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let N := cutNbrs G
  let L : Finset V := {x}
  let q := caps39U-nominalNumerator 39 10 25
  let extra (v : V) := if v ∈ S then q else 0
  have hExtra : (∑ v ∈ P, extra v) = 5*q := by
    change (∑ v ∈ P, if v∈S then q else 0) = _
    rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
    simp [hSc]
  apply caps39_apply_marginals G P hP x hxP hx2 e m C extra
  · intro v hv
    let i := e.symm ⟨v,hv⟩
    let d := caps39Degree m i.val
    have hdB := caps39_degree_numeric_bounds m i
    change 3 ≤ d ∧ d ≤ 10 ∧ (d = 10 → 34 ≤ i.val) at hdB
    have hn : d ≤ (N v).card := by simpa [d,i,N] using hAct i
    change nominalNumerator 39 d 25+extra v ≤ _
    by_cases hs : v ∈ S
    · obtain ⟨hvc,a,b,ha,hb,hab,hpa,hpb⟩ := hS v hs
      have h := actual_two_cap_promises_marginal P C L N v a b 25 hv hvc ha hb hab hpa hpb
      rw [hP] at h
      have hg := (caps39_local_numeric_gains ⟨d,by omega⟩ hdB.1).2.2.2
      simp only [fastGuarded_eq,fastNominal_eq,fastCapOne_eq] at hg
      have hi : q ≤ caps39U-nominalNumerator 39 d 25 := hg.1
      have hi' : nominalNumerator 39 d 25 ≤ caps39U := hg.2.1.trans hg.2.2
      have ha : nominalNumerator 39 d 25+extra v ≤ caps39U := by
        rw [show extra v = q from if_pos hs]
        omega
      exact ha.trans h
    · have h := actual_degree_baseline P N v d 25 hv (fun h => G.irrefl (mem_cutNbrs.1 h))
        hn (by omega)
      rw [hP] at h
      rw [show extra v = 0 from if_neg hs,Nat.add_zero]
      apply h.trans
      apply omission_incidence_mono _ _ _ (fun K _ => ?_) v
      intro _ hv
      exact augment_subset_withCapOmissions N L C K (mem_union_left _ hv)
  · rw [hExtra]
    exact (caps39SubsetCertificate m).2.2 h56

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem five_support_reserve (U A B L : Finset V) (hU : U.card = 5)
    (hA : A.card = 3) (hB : B.card = 4) (hL : L.card = 2)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hLU : L ⊆ U) :
    A∪B∪L = U ∨
      ∃ R : Finset V, R ⊆ B ∧ L ⊆ R ∧ R.card ≤ 3 ∧ 2 ≤ (R∩A).card := by
  classical
  let W := A∪B∪L
  by_cases hW : W = U
  · exact Or.inl hW
  · right
    have hWU : W ⊆ U := union_subset (union_subset hAU hBU) hLU
    have hWc : W.card ≤ 4 := by
      by_contra hh
      exact hW (eq_of_subset_of_card_le hWU (by omega))
    have hWB : W = B :=
      (eq_of_subset_of_card_le (show B ⊆ W from subset_union_right.trans subset_union_left) (by omega)).symm
    have hLB : L ⊆ B := hWB ▸ (show L ⊆ W from subset_union_right)
    have hAB : A ⊆ B := hWB ▸ (show A ⊆ W from subset_union_left.trans subset_union_left)
    have hMeet : 1 ≤ (L∩A).card := by
      have h := card_inter_ge_of_small_complement B L A hLB hAB
      omega
    obtain ⟨R,hLR,hRB,hRA,hRc⟩ := extend_reserve_two B L A hLB hAB (by omega)
    exact ⟨R,hRB,hLR,by omega,hRA⟩

theorem caps39_apply_reserve (G : SimpleGraph V) (C R : Finset V) (x : V)
    (hP : (highVertices G).card = 39) (hxP : x ∉ highVertices G)
    (hCP : C ⊆ highVertices G) (hR : R.card ≤ C.card)
    (hU : R ⊆ (insert x C).biUnion (cutNbrs G))
    (hAll : ∀ w ∈ insert x C, cutNbrs G w ⊆ highVertices G \ insert x C)
    (hcl : ∀ w ∈ insert x C, G.IsClique (↑(cutNbrs G w) : Set V))
    (hHit : ∀ w ∈ insert x C, 2 ≤ (R∩cutNbrs G w).card) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let P := highVertices G
  let CC := insert x C
  have hCC : CC.card = C.card+1 := card_insert_of_notMem (fun h => hxP (hCP h))
  have hPC : P∩CC = C := by
    ext v
    constructor
    · intro hv
      rcases mem_insert.mp (mem_inter.mp hv).2 with rfl | he
      · exact (hxP (mem_inter.mp hv).1).elim
      · exact he
    · intro hv
      exact mem_inter.mpr ⟨hCP hv,mem_insert_of_mem hv⟩
  have hPCC := card_sdiff_add_card_inter P CC
  rw [hPC] at hPCC
  change P.card = 39 at hP
  exact omission_with_center_reserve G CC R 21 hAll hcl hU hHit (by
    change 2*21+R.card ≤ 2*CC.card + (P\CC).card + 1
    omega)

end Wowii384b.Kernel
