/- SPDX-License-Identifier: MIT -/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
end Wowii384b.Kernel

