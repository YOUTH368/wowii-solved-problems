/- SPDX-License-Identifier: MIT -/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Ring.Finset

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

#print axioms triangleCount_eq_of_sandwich
#print axioms countSet_eq_of_sandwich
#print axioms canOmit_compl_iff
#print axioms target_arithmetic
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

#print axioms canOmit_combineFibers
#print axioms halfUp_sum_le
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

#print axioms triangleCount_induce_eq
#print axioms triangleCount_pos_iff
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

#print axioms omission_of_fiber_witnesses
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

#print axioms countSet_induce_eq_of_keptCounts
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

#print axioms exists_crossing_zero_positive
#print axioms only_leaf_neighbor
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

#print axioms canOmit_lift_induced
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

#print axioms failure_induce_of_keptCounts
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

#print axioms failure_some_component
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

#print axioms countSet_delete_sole_zero
#print axioms ceil_half_delete_sole_zero_even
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

#print axioms exists_pruned_failure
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

#print axioms omission_without_triangles
#print axioms component_order_of_positive_reachable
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

#print axioms edgeCount_lt
#print axioms minimum_failure_canonical_shape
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

#print axioms exists_stable_cut
#print axioms triangleCount_le_choose_cutNbrs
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

#print axioms omission_of_positive_even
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

#print axioms odd_of_minimal_failure_with_zero_leaf
#print axioms minimum_failure_canonical_odd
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

#print axioms exists_canonical_odd_failure_of_failure
end Wowii384b.Kernel

