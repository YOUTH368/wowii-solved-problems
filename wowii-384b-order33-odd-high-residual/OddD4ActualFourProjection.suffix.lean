/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem oddD4_adj_unique_if_ties_subsingleton
    (G : SimpleGraph V) (d e f : OddMaxColoring G) (v : V)
    (hSub : ∀ w∈oddD4Ties G d.1, w=v)
    (he : (oddD4FlipGraph G).Adj d e) (hf : (oddD4FlipGraph G).Adj d f) :
    e=f := by
  obtain ⟨u,hu,hE⟩ := he
  obtain ⟨w,hw,hF⟩ := hf
  obtain rfl := hSub u hu
  obtain rfl := hSub w hw
  exact Subtype.ext (hE.trans hF.symm)

private theorem oddD4_single_edge_closed
    (G : SimpleGraph V) (d e f : OddMaxColoring G) (v : V)
    (hD : ∀ w∈oddD4Ties G d.1, w=v) (hE : ∀ w∈oddD4Ties G e.1, w=v)
    (hEdge : (oddD4FlipGraph G).Adj d e)
    (hR : (oddD4FlipGraph G).Reachable d f) : f=d ∨ f=e := by
  rw [reachable_iff_reflTransGen] at hR
  induction hR with
  | refl => exact Or.inl rfl
  | @tail g f _ hf ih =>
    rcases ih with hg | hg
    · subst g
      exact Or.inr (oddD4_adj_unique_if_ties_subsingleton G d f e v hD hf hEdge)
    · subst g
      exact Or.inl (oddD4_adj_unique_if_ties_subsingleton G e f d v hE hf hEdge.symm)

/-- In a nontrivial component with at least two mobile sites, each mobile
site shares a state with a different tied site. The assertion no longer
requires every state in the component to have two ties. -/
theorem oddD4_mobile_has_companion_or_card_le_one
    (G : SimpleGraph V) (c : OddMaxColoring G)
    {v : V} (hv : v∈oddD4Mobile G c) :
    (∃ d : OddMaxColoring G, (oddD4FlipGraph G).Reachable c d ∧
      ∃ w ∈ oddD4Ties G d.1, v ∈ oddD4Ties G d.1 ∧ w≠v) ∨ (oddD4Mobile G c).card≤1 := by
  classical
  obtain ⟨d,hReach,hvD⟩ := mem_oddD4Mobile.mp hv
  by_cases hd : ∃ w ∈ oddD4Ties G d.1, w≠v
  · obtain ⟨w,hw,hne⟩ := hd
    exact Or.inl ⟨d,hReach,w,hw,hvD,hne⟩
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v
      (mem_oddD4Ties.mp hvD).2⟩
  have hEdge : (oddD4FlipGraph G).Adj d e := ⟨v,hvD,rfl⟩
  have hvE := oddD4_flip_preserves_tie G d e hvD rfl
  by_cases he : ∃ w ∈ oddD4Ties G e.1, w≠v
  · obtain ⟨w,hw,hne⟩ := he
    exact Or.inl ⟨e,hReach.trans hEdge.reachable,w,hw,hvE,hne⟩
  · have hD (w : V) (hw : w ∈ oddD4Ties G d.1) : w=v := by
      by_contra hn
      exact hd ⟨w,hw,hn⟩
    have hE (w : V) (hw : w ∈ oddD4Ties G e.1) : w=v := by
      by_contra hn
      exact he ⟨w,hw,hn⟩
    right
    have hSub : oddD4Mobile G c ⊆ {v} := by
      intro w hw
      obtain ⟨f,hR,hwF⟩ := mem_oddD4Mobile.mp hw
      rcases oddD4_single_edge_closed G d e f v hD hE hEdge (hReach.symm.trans hR) with
        rfl | rfl
      · exact mem_singleton.mpr (hD w hwF)
      · exact mem_singleton.mpr (hE w hwF)
    exact (card_le_card hSub).trans_eq (card_singleton _)

/-- Every actual canonical (33,31,29) flip component has at most four
mobile sites, including components with one-tie endpoints. -/
theorem odd_t31_h29_d4_mobile_card_le_four_unconditionally
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G) (c : OddMaxColoring G) :
    (oddD4Mobile G c).card≤4 := by
  have hD (v : V) (hv : v ∈ oddD4Mobile G c) : (cutNbrs G v).card = 4 := by
    obtain ⟨d,_,hT⟩ := mem_oddD4Mobile.mp hv
    exact (mem_oddD4Ties.mp hT).1
  have hM : oddD4Mobile G c ⊆ highVertices G :=
    fun _ hv => mem_highVertices.mpr (by rw [hD _ hv]; decide)
  obtain ⟨_,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  by_cases hSmall : (oddD4Mobile G c).card≤1
  · omega
  refine degree_four_adjacent_set_card_le_four G _ hD (fun _ h => hCount _ (hM h))
    (hInj.mono hM) ?_
  intro v hv
  rcases oddD4_mobile_has_companion_or_card_le_one G c hv with
    ⟨d,hR,w,hw,hvD,hne⟩ | hsmall
  · exact ⟨w,mem_oddD4Mobile.mpr ⟨d,hR,hw⟩,
      odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF d hvD hw hne.symm⟩
  · exact (hSmall hsmall).elim

#print axioms oddD4_mobile_has_companion_or_card_le_one
#print axioms odd_t31_h29_d4_mobile_card_le_four_unconditionally
/-- Any actual maximum cut of the canonical residual has at most two
degree-four tied sites. -/
theorem odd_t31_h29_d4ties_card_at_most_two
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (d : OddMaxColoring G) :
    (oddD4Ties G d.1).card≤2 := by
  obtain ⟨q,hL⟩ : ∃ q, (highSide G d.1 q).card=15 := by
    rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 true with ⟨h,_⟩|⟨_,h⟩
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h2⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF d.1 d.2 q hL
  rw [odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF d.1 d.2 q hL]
  exact h2.2

private theorem oddD4_mobile_in_some_state
    (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool) {v : V}
    (hv : v∈oddD4Mobile G c) :
    ∃ d : OddMaxColoring G, (oddD4FlipGraph G).Reachable c d ∧
      v∈oddD4State G c d b := by
  obtain ⟨d,hDR,hvD⟩ := mem_oddD4Mobile.mp hv
  by_cases hd : d.1 v=b
  · exact ⟨d,hDR,mem_filter.mpr ⟨hv,hd⟩⟩
  · let e : OddMaxColoring G :=
      ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v
        (mem_oddD4Ties.mp hvD).2⟩
    have he : (oddD4FlipGraph G).Adj d e := ⟨v,hvD,rfl⟩
    refine ⟨e,hDR.trans he.reachable,?_⟩
    rw [oddD4State_flip G c d e b hDR hvD rfl,if_neg hd]
    exact mem_insert_self _ _

private theorem oddD4_outer_levels_mobile_le_two
    (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool)
    (hDR : (oddD4FlipGraph G).Reachable c d)
    (hEmpty : (oddD4State G c d b).card=0)
    (hLev : ∀ e, (oddD4FlipGraph G).Reachable c e → (oddD4State G c e b).card≤1)
    (hTie : (oddD4Ties G d.1).card≤2) :
    (oddD4Mobile G c).card≤2 := by
  have hClosure (e : OddMaxColoring G) (hDE : (oddD4FlipGraph G).Reachable d e) :
      e=d ∨ (oddD4FlipGraph G).Adj d e := by
    rw [reachable_iff_reflTransGen] at hDE
    induction hDE with
    | refl => exact Or.inl rfl
    | @tail g e hPath hGE ih =>
      rcases ih with hg | hadj
      · subst g
        exact Or.inr hGE
      · have hGR := hDR.trans hadj.reachable
        have hER := hGR.trans hGE.reachable
        have h₁ := oddD4State_neighbors_card_ne G c d g b hDR hadj
        have h₂ := oddD4State_neighbors_card_ne G c g e b hGR hGE
        have hG := hLev g hGR
        have hE := hLev e hER
        have hEc : (oddD4State G c e b).card=0 := by omega
        exact Or.inl (oddD4State_inj G c e d b hER hDR
          ((card_eq_zero.mp hEc).trans (card_eq_zero.mp hEmpty).symm))
  have hSub : oddD4Mobile G c ⊆ oddD4Ties G d.1 := by
    intro v hv
    obtain ⟨e,hER,hvE⟩ := oddD4_mobile_in_some_state G c b hv
    rcases hClosure e (hDR.symm.trans hER) with rfl|hDE
    · rw [card_eq_zero.mp hEmpty] at hvE
      exact (notMem_empty _ hvE).elim
    · obtain ⟨w,hw,hFlip⟩ := hDE
      rw [oddD4State_flip G c d e b hDR hw hFlip,card_eq_zero.mp hEmpty] at hvE
      split at hvE
      · simp at hvE
      · have he : v=w := by simpa using hvE
        exact he.symm ▸ hw
  exact (card_le_card hSub).trans hTie

/-- Four-site actual components, even with endpoints, project onto levels
one and two for a suitable choice of the fixed color. -/
theorem odd_t31_h29_four_mobile_inner_levels
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=4) :
    ∃ b : Bool, ∀ d, (oddD4FlipGraph G).Reachable c d →
      (oddD4State G c d b).card=1 ∨ (oddD4State G c d b).card=2 := by
  classical
  have hTie d := odd_t31_h29_d4ties_card_at_most_two G hc hShape hn hh ht hF d
  let k := (highSide G c.1 true\oddD4Mobile G c).card
  have hNum (d : OddMaxColoring G) (hD : (oddD4FlipGraph G).Reachable c d) :
      (oddD4State G c d true).card+k=14 ∨ (oddD4State G c d true).card+k=15 := by
    change (oddD4State G c d true).card+(highSide G c.1 true\oddD4Mobile G c).card=14 ∨ _
    rw [oddD4State_card_add_fixed G c d true hD]
    rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 true with ⟨h,_⟩|⟨h,_⟩
    · exact Or.inr h
    · exact Or.inl h
  have hBound (d : OddMaxColoring G) : (oddD4State G c d true).card≤4 :=
    (card_le_card (oddD4State_sub G c d true)).trans_eq hM
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [hM]; decide : 0 < (oddD4Mobile G c).card)
  obtain ⟨d,hDR,hvD⟩ := mem_oddD4Mobile.mp hv
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v
      (mem_oddD4Ties.mp hvD).2⟩
  have hDE : (oddD4FlipGraph G).Adj d e := ⟨v,hvD,rfl⟩
  have hER := hDR.trans hDE.reachable
  have hNe := oddD4State_neighbors_card_ne G c d e true hDR hDE
  have hBd := hBound d
  have hBe := hBound e
  have hNd := hNum d hDR
  have hNe' := hNum e hER
  have hPoss : k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by rcases hNd with h|h <;> rcases hNe' with h'|h' <;> omega
  rcases hPoss with h11|h12|h13|h14
  · have hSmall (f : OddMaxColoring G) (hFR : (oddD4FlipGraph G).Reachable c f) :
        (oddD4State G c f false).card≤1 := by
      have hS := oddD4State_card_sum G c f true
      change (oddD4State G c f true).card+(oddD4State G c f false).card=_ at hS
      rw [hM] at hS
      rcases hNum f hFR with h|h <;> omega
    have hEmp : ∃ f, (oddD4FlipGraph G).Reachable c f ∧ (oddD4State G c f false).card=0 := by
      have hd := oddD4State_card_sum G c d true
      have he := oddD4State_card_sum G c e true
      change (oddD4State G c d true).card+(oddD4State G c d false).card=_ at hd
      change (oddD4State G c e true).card+(oddD4State G c e false).card=_ at he
      rw [hM] at hd he
      have hEmp : (oddD4State G c d false).card=0 ∨ (oddD4State G c e false).card=0 := by omega
      exact hEmp.elim (fun h=>⟨d,hDR,h⟩) (fun h=>⟨e,hER,h⟩)
    obtain ⟨f,hFR,hEmp⟩ := hEmp
    have h := oddD4_outer_levels_mobile_le_two G c f false hFR hEmp hSmall (hTie f)
    omega
  · refine ⟨false,fun f hFR=>?_⟩
    have hS := oddD4State_card_sum G c f true
    change (oddD4State G c f true).card+(oddD4State G c f false).card=_ at hS
    rw [hM] at hS
    rcases hNum f hFR with h|h <;> omega
  · exact ⟨true,fun f hFR=>by rcases hNum f hFR with h|h <;> omega⟩
  · have hSmall (f : OddMaxColoring G) (hFR : (oddD4FlipGraph G).Reachable c f) :
        (oddD4State G c f true).card≤1 := by rcases hNum f hFR with h|h <;> omega
    have hEmp : (oddD4State G c d true).card=0 ∨ (oddD4State G c e true).card=0 := by omega
    rcases hEmp with he|he
    · have h := oddD4_outer_levels_mobile_le_two G c d true hDR he hSmall (hTie d)
      omega
    · have h := oddD4_outer_levels_mobile_le_two G c e true hER he hSmall (hTie e)
      omega

#print axioms odd_t31_h29_d4ties_card_at_most_two
#print axioms odd_t31_h29_four_mobile_inner_levels

private theorem oddD4State_singleton_cross_of_neighbor (G : SimpleGraph V) (c d : OddMaxColoring G)
    (b : Bool) (hD : (oddD4FlipGraph G).Reachable c d)
    {u v : V} (hAdj : G.Adj v u)
    (hS : oddD4State G c d b = {u}) (hv : v ∈ oddD4Mobile G c) (hne : v ≠ u) :
    crossNbrs G d.1 v = insert u (oddD4FixedNbr G c b v) := by
  classical
  have huS : u ∈ oddD4State G c d b := hS.symm ▸ mem_singleton_self _
  have huB := (mem_filter.mp huS).2
  have hvB : d.1 v ≠ b := by
    intro e
    exact hne (mem_singleton.mp (hS ▸ mem_filter.mpr ⟨hv,e⟩))
  have hBool (t : Bool) : d.1 v ≠ t ↔ t = b := by
    cases heb : d.1 v <;> cases t <;> cases b <;> simp_all
  ext x
  rw [mem_crossNbrs,mem_insert,oddD4FixedNbr,mem_filter,mem_sdiff,hBool]
  constructor
  · rintro ⟨he,hxb⟩
    by_cases hxM : x ∈ oddD4Mobile G c
    · exact Or.inl (mem_singleton.mp (hS ▸ mem_filter.mpr ⟨hxM,hxb⟩))
    · exact Or.inr ⟨⟨mem_cutNbrs.mpr he,hxM⟩,
        (oddD4_flip_colors_constant_outside_mobile G hD hxM).symm.trans hxb⟩
  · rintro (rfl | ⟨⟨hx,hxM⟩,hxb⟩)
    · exact ⟨hAdj,huB⟩
    · exact ⟨mem_cutNbrs.mp hx,(oddD4_flip_colors_constant_outside_mobile G hD hxM).trans hxb⟩
private theorem oddD4_tie_transport_between_neighbor_singletons
    (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool)
    (hD : (oddD4FlipGraph G).Reachable c d) (hE : (oddD4FlipGraph G).Reachable c e)
    {u w v : V} (hDS : oddD4State G c d b={u}) (hES : oddD4State G c e b={w})
    (hv : v∈oddD4Ties G d.1) (hvu : G.Adj v u) (hvw : G.Adj v w) :
    v∈oddD4Ties G e.1 := by
  have hvM := mem_oddD4Mobile.mpr ⟨d,hD,hv⟩
  have hA := oddD4State_singleton_cross_of_neighbor G c d b hD hvu hDS hvM hvu.ne
  have hB := oddD4State_singleton_cross_of_neighbor G c e b hE hvw hES hvM hvw.ne
  have hNone (x : V) (hx : x∈oddD4Mobile G c) : x∉oddD4FixedNbr G c b v :=
    fun he=>(mem_sdiff.mp (mem_filter.mp he).1).2 hx
  have huM : u∈oddD4Mobile G c := oddD4State_sub G c d b (hDS.symm ▸ mem_singleton_self _)
  have hwM : w∈oddD4Mobile G c := oddD4State_sub G c e b (hES.symm ▸ mem_singleton_self _)
  have hEq : (crossNbrs G d.1 v).card = (crossNbrs G e.1 v).card := by
    rw [hA,hB,card_insert_of_notMem (hNone u huM),card_insert_of_notMem (hNone w hwM)]
  obtain ⟨hd,ht⟩ := mem_oddD4Ties.mp hv
  exact mem_oddD4Ties.mpr ⟨hd,hEq ▸ ht⟩

private theorem oddD4_pair_witness_of_insertion
    (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool)
    (hDR : (oddD4FlipGraph G).Reachable c d) (hER : (oddD4FlipGraph G).Reachable c e)
    {v : V} (hv : v∉oddD4State G c d b)
    (he : oddD4State G c e b = insert v (oddD4State G c d b)) :
    v∈oddD4Ties G d.1 ∧ v∈oddD4Ties G e.1 := by
  have hvD := oddD4State_insert_gives_tie G c d e b hDR hER hv he
  let f : OddMaxColoring G :=
    ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v
      (mem_oddD4Ties.mp hvD).2⟩
  have hfE : (oddD4FlipGraph G).Adj d f := ⟨v,hvD,rfl⟩
  have hNe : d.1 v≠b := fun h=>hv (mem_filter.mpr ⟨mem_oddD4Mobile.mpr ⟨d,hDR,hvD⟩,h⟩)
  have hfS : oddD4State G c f b = oddD4State G c e b := by
    rw [oddD4State_flip G c d f b hDR hvD rfl,if_neg hNe,he]
  have hfe := oddD4State_inj G c f e b (hDR.trans hfE.reachable) hER hfS
  exact ⟨hvD,hfe ▸ oddD4_flip_preserves_tie G d f hvD rfl⟩

/-- Two singleton-to-singleton pair bridges cannot meet at one singleton:
the three singletons and three pairs would form a closed 2-tie component. -/
theorem odd_t31_h29_no_v_of_projected_singletons
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G) (b : Bool)
    (m : Fin 3 ↪ V) (d : Fin 3 → OddMaxColoring G)
    (hDR : ∀ i, (oddD4FlipGraph G).Reachable c (d i))
    (hDS : ∀ i, oddD4State G c (d i) b={m i})
    (e01 e12 : OddMaxColoring G)
    (hR01 : (oddD4FlipGraph G).Reachable c e01)
    (hR12 : (oddD4FlipGraph G).Reachable c e12)
    (hS01 : oddD4State G c e01 b={m 0,m 1})
    (hS12 : oddD4State G c e12 b={m 1,m 2}) : False := by
  classical
  have hNe {i j : Fin 3} (h : i≠j) : m i≠m j := fun he=>h (m.injective he)
  have hN01 := hNe (by decide : (0 : Fin 3)≠1)
  have hN02 := hNe (by decide : (0 : Fin 3)≠2)
  have hN12 := hNe (by decide : (1 : Fin 3)≠2)
  have hB01 := oddD4_pair_witness_of_insertion G c (d 0) e01 b (hDR 0) hR01
    (v:=m 1) (by rw [hDS 0]; simp [hN01.symm])
    (by rw [hDS 0,hS01,pair_comm])
  have hB10 := oddD4_pair_witness_of_insertion G c (d 1) e01 b (hDR 1) hR01
    (v:=m 0) (by rw [hDS 1]; simp [hN01]) (by rw [hDS 1,hS01])
  have hB12 := oddD4_pair_witness_of_insertion G c (d 1) e12 b (hDR 1) hR12
    (v:=m 2) (by rw [hDS 1]; simp [hN12.symm])
    (by rw [hDS 1,hS12,pair_comm])
  have hB21 := oddD4_pair_witness_of_insertion G c (d 2) e12 b (hDR 2) hR12
    (v:=m 1) (by rw [hDS 2]; simp [hN12]) (by rw [hDS 2,hS12])
  have hCli x := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF x
  have ha01 : G.Adj (m 0) (m 1) := hCli e01 hB10.2 hB01.2 hN01
  have ha12 : G.Adj (m 1) (m 2) := hCli e12 hB21.2 hB12.2 hN12
  have ha02 : G.Adj (m 0) (m 2) := hCli (d 1) hB10.1 hB12.1 hN02
  have hB20 : m 0 ∈ oddD4Ties G (d 2).1 :=
    oddD4_tie_transport_between_neighbor_singletons G c (d 1) (d 2) b
      (hDR 1) (hDR 2) (hDS 1) (hDS 2) hB10.1 ha01 ha02
  have hB02 : m 2 ∈ oddD4Ties G (d 0).1 :=
    oddD4_tie_transport_between_neighbor_singletons G c (d 1) (d 0) b
      (hDR 1) (hDR 0) (hDS 1) (hDS 0) hB12.1 ha12.symm ha02.symm
  have hST (i j : Fin 3) (hij : i≠j) : m j ∈ oddD4Ties G (d i).1 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | exact hB01.1 | exact hB10.1 | exact hB12.1 | exact hB21.1 | exact hB20 | exact hB02
  have hFlipState (i j : Fin 3) (hij : i≠j) :
      ∃ f : OddMaxColoring G, (oddD4FlipGraph G).Adj (d i) f ∧
        oddD4State G c f b={m j,m i} := by
    have hvD := hST i j hij
    let f : OddMaxColoring G :=
      ⟨Function.update (d i).1 (m j) (!(d i).1 (m j)),
        odd_tie_profile_flip_max G (d i).1 (d i).2 (m j) (mem_oddD4Ties.mp hvD).2⟩
    have hnB : (d i).1 (m j) ≠ b := by
      intro he
      exact hNe hij.symm (mem_singleton.mp (hDS i ▸
        mem_filter.mpr ⟨mem_oddD4Mobile.mpr ⟨d i,hDR i,hvD⟩,he⟩))
    exact ⟨f,⟨m j,hvD,rfl⟩,by rw [oddD4State_flip G c (d i) f b (hDR i) hvD rfl,
      if_neg hnB,hDS i]⟩
  let M : Finset V := Finset.univ.map m
  have hCap x := odd_t31_h29_d4ties_card_at_most_two G hc hShape hn hh ht hF x
  have hSingleton (i : Fin 3) : oddD4Ties G (d i).1 = M.erase (m i) := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hvi,hvM⟩ := mem_erase.mp hv
      obtain ⟨j,_,rfl⟩ := mem_map.mp hvM
      exact hST i j (fun he=>hvi (congrArg m he.symm))
    · have hMi : m i ∈ M := mem_map.mpr ⟨i,mem_univ _,rfl⟩
      have hMc : M.card=3 := by change (Finset.univ.map m).card=3; rw [card_map]; decide
      rw [card_erase_of_mem hMi,hMc]
      exact hCap (d i)
  have hPair (f : OddMaxColoring G) (hFR : (oddD4FlipGraph G).Reachable c f)
      (i j : Fin 3) (hij : i≠j) (hFS : oddD4State G c f b={m i,m j}) :
      oddD4Ties G f.1 = {m i,m j} := by
    have hh₁ := (oddD4_pair_witness_of_insertion G c (d j) f b (hDR j) hFR
      (v:=m i) (by rw [hDS j]; simpa using hNe hij)
      (by rw [hDS j,hFS])).2
    have hh₂ := (oddD4_pair_witness_of_insertion G c (d i) f b (hDR i) hFR
      (v:=m j) (by rw [hDS i]; simpa using hNe hij.symm)
      (by rw [hDS i,hFS,pair_comm])).2
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hh₁,singleton_subset_iff.mpr hh₂⟩)
    rw [card_pair (hNe hij)]
    exact hCap f
  have hClosed (f : OddMaxColoring G) (hF0 : (oddD4FlipGraph G).Reachable (d 0) f) :
      (∃ i, f=d i) ∨ ∃ i j : Fin 3, i≠j ∧ oddD4State G c f b={m i,m j} := by
    rw [reachable_iff_reflTransGen] at hF0
    induction hF0 with
    | refl => exact Or.inl ⟨0,rfl⟩
    | @tail g f hPath hGF ih =>
      have hGR := (hDR 0).trans ((reachable_iff_reflTransGen _ _).mpr hPath)
      have hFR := hGR.trans hGF.reachable
      obtain ⟨v,hv,hFlip⟩ := hGF
      rcases ih with ⟨i,rfl⟩|⟨i,j,hij,hGS⟩
      · rw [hSingleton i] at hv
        obtain ⟨hvi,hvM⟩ := mem_erase.mp hv
        obtain ⟨j,_,rfl⟩ := mem_map.mp hvM
        have hij : i≠j := fun he=>hvi (congrArg m he.symm)
        obtain ⟨f',hgf',hS⟩ := hFlipState i j hij
        have hEq : f=f' := by
          have hvB : (d i).1 (m j) ≠ b := by
            intro he
            exact hvi (mem_singleton.mp (hDS i ▸ mem_filter.mpr ⟨mem_oddD4Mobile.mpr ⟨d i,hDR i,hST i j hij⟩,he⟩))
          have hfs : oddD4State G c f b = {m j,m i} := by
            rw [oddD4State_flip G c (d i) f b (hDR i) (hST i j hij) hFlip,
              if_neg hvB,hDS i]
          exact oddD4State_inj G c f f' b hFR ((hDR i).trans hgf'.reachable) (hfs.trans hS.symm)
        exact Or.inr ⟨j,i,hij.symm,hEq.symm ▸ hS⟩
      · have hV : v=m i ∨ v=m j := by
          have h := hv
          rw [hPair g hGR i j hij hGS] at h
          simpa only [mem_insert,mem_singleton] using h
        have hIn : v∈oddD4State G c g b := by
          rw [hGS]
          exact mem_insert.mpr (hV.imp id mem_singleton.mpr)
        have hFS := oddD4State_flip G c g f b hGR hv hFlip
        rw [if_pos (mem_filter.mp hIn).2,hGS] at hFS
        rcases hV with rfl|rfl
        · have hEq : ({m i,m j} : Finset V).erase (m i) = {m j} :=
            erase_insert (by simpa only [mem_singleton] using hNe hij)
          exact Or.inl ⟨j,oddD4State_inj G c f (d j) b hFR (hDR j) (hFS.trans (hEq.trans (hDS j).symm))⟩
        · have hEq : ({m i,m j} : Finset V).erase (m j) = {m i} := by
            rw [pair_comm]
            exact erase_insert (by simpa only [mem_singleton] using hNe hij.symm)
          exact Or.inl ⟨i,oddD4State_inj G c f (d i) b hFR (hDR i) (hFS.trans (hEq.trans (hDS i).symm))⟩
  apply odd_t31_h29_pure_two_ties_impossible G hc hShape hn hh ht hF c
  intro f hFR
  rcases hClosed f ((hDR 0).symm.trans hFR) with ⟨i,rfl⟩|⟨i,j,hij,hFS⟩
  · have hMi : m i ∈ M := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have hMc : M.card=3 := by change (Finset.univ.map m).card=3; rw [card_map]; decide
    rw [hSingleton,card_erase_of_mem hMi,hMc]
  · rw [hPair f hFR i j hij hFS,card_pair (hNe hij)]

#print axioms odd_t31_h29_no_v_of_projected_singletons

def OddD4SingletonWitness (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (u : V) : Prop :=
  ∃ d, (oddD4FlipGraph G).Reachable c d ∧ oddD4State G c d b={u}

def OddD4PairWitness (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (u v : V) : Prop :=
  ∃ d, (oddD4FlipGraph G).Reachable c d ∧ oddD4State G c d b={u,v}

def OddD4SingletonBridge (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (u v : V) : Prop :=
  u≠v ∧ OddD4SingletonWitness G c b u ∧ OddD4SingletonWitness G c b v ∧
    OddD4PairWitness G c b u v

private theorem oddD4_bridge_symm (G : SimpleGraph V) (c : OddMaxColoring G)
    (b : Bool) {u v : V} (h : OddD4SingletonBridge G c b u v) :
    OddD4SingletonBridge G c b v u := by
  obtain ⟨hne,hu,hv,d,hd,hs⟩ := h
  exact ⟨hne.symm,hv,hu,d,hd,hs.trans (pair_comm _ _)⟩

private theorem oddD4_no_two_distinct_bridge_neighbors
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G) (b : Bool)
    {u v w : V} (huv : OddD4SingletonBridge G c b u v)
    (huw : OddD4SingletonBridge G c b u w) : v=w := by
  classical
  by_contra hne
  obtain ⟨hUV,hu,hv,hpair⟩ := huv
  obtain ⟨du,hdu,hsu⟩ := hu
  obtain ⟨dv,hdv,hsv⟩ := hv
  obtain ⟨e1,he1,hs1⟩ := hpair
  obtain ⟨hUW,_,hw,e2,he2,hs2⟩ := huw
  obtain ⟨dw,hdw,hsw⟩ := hw
  let ms : Fin 3 → V := ![v,u,w]
  have hm : Function.Injective ms := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [ms]
  let m : Fin 3 ↪ V := ⟨ms,hm⟩
  let d : Fin 3 → OddMaxColoring G := ![dv,du,dw]
  have hDR (i : Fin 3) : (oddD4FlipGraph G).Reachable c (d i) := by
    fin_cases i <;> first | exact hdv | exact hdu | exact hdw
  have hDS (i : Fin 3) : oddD4State G c (d i) b={m i} := by
    fin_cases i <;> first | exact hsv | exact hsu | exact hsw
  exact odd_t31_h29_no_v_of_projected_singletons G hc hShape hn hh ht hF c b m d hDR hDS
    e1 e2 he1 he2 (hs1.trans (pair_comm _ _)) hs2

private theorem oddD4_adjacent_singleton_pair_shapes
    (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool)
    (hDR : (oddD4FlipGraph G).Reachable c d) (hEdge : (oddD4FlipGraph G).Adj d e)
    (hLev : ∀ x, (oddD4FlipGraph G).Reachable c x →
      (oddD4State G c x b).card=1 ∨ (oddD4State G c x b).card=2) :
    ∃ u v : V, u≠v ∧
      ((oddD4State G c d b={u} ∧ oddD4State G c e b={u,v}) ∨
       (oddD4State G c e b={u} ∧ oddD4State G c d b={u,v})) := by
  classical
  have hs (x y : OddMaxColoring G) (hx : (oddD4FlipGraph G).Reachable c x)
      (hxy : (oddD4FlipGraph G).Adj x y) (h1 : (oddD4State G c x b).card=1) :
      ∃ u v : V, u≠v ∧ (oddD4State G c x b={u} ∧ oddD4State G c y b={u,v}) := by
    obtain ⟨u,hu⟩ := card_eq_one.mp h1
    obtain ⟨v,hv,hy⟩ := hxy
    have hnv : v∉oddD4State G c x b :=
      Finset.disjoint_left.mp (oddD4State_singleton_ties_outside G c x b hx hLev h1) hv
    have hcolor : x.1 v≠b := fun he=>hnv (mem_filter.mpr ⟨mem_oddD4Mobile.mpr ⟨x,hx,hv⟩,he⟩)
    have hne : u≠v := fun he=>hnv (hu.symm ▸ mem_singleton.mpr he.symm)
    refine ⟨u,v,hne,hu,?_⟩
    rw [oddD4State_flip G c x y b hx hv hy,if_neg hcolor,hu,pair_comm]
  have hER := hDR.trans hEdge.reachable
  rcases hLev d hDR with h1|h2
  · obtain ⟨u,v,hne,h⟩ := hs d e hDR hEdge h1
    exact ⟨u,v,hne,Or.inl h⟩
  · have hne := oddD4State_neighbors_card_ne G c d e b hDR hEdge
    have h1 : (oddD4State G c e b).card=1 := by rcases hLev e hER with h|h <;> omega
    obtain ⟨u,v,hne,h⟩ := hs e d hER hEdge.symm h1
    exact ⟨u,v,hne,Or.inr h⟩

private theorem oddD4_bridge_closed_anchors_hit_every_state
    (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (hLev : ∀ x, (oddD4FlipGraph G).Reachable c x →
      (oddD4State G c x b).card=1 ∨ (oddD4State G c x b).card=2)
    (R : Finset V) {u : V} (hu : u∈R) (huS : OddD4SingletonWitness G c b u)
    (hRsing : ∀ x∈R, OddD4SingletonWitness G c b x)
    (hRclosed : ∀ x∈R, ∀ y, OddD4SingletonBridge G c b x y → y∈R) :
    ∀ e, (oddD4FlipGraph G).Reachable c e → ∃ z∈R, z∈oddD4State G c e b := by
  classical
  obtain ⟨d,hDR,hDS⟩ := huS
  intro e hER
  have hPath := hDR.symm.trans hER
  rw [reachable_iff_reflTransGen] at hPath
  induction hPath with
  | refl => exact ⟨u,hu,hDS.symm ▸ mem_singleton_self _⟩
  | @tail g f hDG hGF ih =>
    have hGR := hDR.trans ((reachable_iff_reflTransGen _ _).mpr hDG)
    obtain ⟨z,hzR,hzG⟩ := ih hGR
    have hFR := hGR.trans hGF.reachable
    obtain ⟨x,y,hne,⟨hGS,hFS⟩|⟨hFS,hGS⟩⟩ :=
      oddD4_adjacent_singleton_pair_shapes G c g f b hGR hGF hLev
    · have he : z=x := mem_singleton.mp (hGS ▸ hzG)
      exact ⟨z,hzR,hFS.symm ▸ mem_insert.mpr (Or.inl he)⟩
    · have he : z=x ∨ z=y := by
        rw [hGS] at hzG
        simpa only [mem_insert,mem_singleton] using hzG
      rcases he with rfl|rfl
      · exact ⟨z,hzR,hFS.symm ▸ mem_singleton_self _⟩
      · have hBridge : OddD4SingletonBridge G c b z x :=
          ⟨hne.symm,hRsing z hzR,⟨f,hFR,hFS⟩,⟨g,hGR,hGS.trans (pair_comm _ _)⟩⟩
        exact ⟨x,hRclosed z hzR x hBridge,hFS.symm ▸ mem_singleton_self _⟩

/-- The level-1 labels form a unique bridged pair in a four-mobile actual
component; every state contains at least one of the two anchor labels. -/
theorem odd_t31_h29_four_mobile_two_singleton_anchors
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=4) (b : Bool)
    (hLev : ∀ x, (oddD4FlipGraph G).Reachable c x →
      (oddD4State G c x b).card=1 ∨ (oddD4State G c x b).card=2) :
    ∃ u v : V, OddD4SingletonBridge G c b u v ∧
      ∀ e, (oddD4FlipGraph G).Reachable c e →
        u∈oddD4State G c e b ∨ v∈oddD4State G c e b := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (by rw [hM]; decide : 0 < (oddD4Mobile G c).card)
  obtain ⟨d,hDR,hwd⟩ := mem_oddD4Mobile.mp hw
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 w (!d.1 w),odd_tie_profile_flip_max G d.1 d.2 w
      (mem_oddD4Ties.mp hwd).2⟩
  have hDE : (oddD4FlipGraph G).Adj d e := ⟨w,hwd,rfl⟩
  have hER := hDR.trans hDE.reachable
  obtain ⟨u,huS⟩ : ∃ u, OddD4SingletonWitness G c b u := by
    obtain ⟨u,v,_,⟨hs,_⟩|⟨hs,_⟩⟩ :=
      oddD4_adjacent_singleton_pair_shapes G c d e b hDR hDE hLev
    · exact ⟨u,d,hDR,hs⟩
    · exact ⟨u,e,hER,hs⟩
  obtain ⟨v,hBridge⟩ : ∃ v, OddD4SingletonBridge G c b u v := by
    by_contra! hNo
    have huS' := huS
    obtain ⟨f,hFR,hFS⟩ := huS'
    have huM := oddD4State_sub G c f b (hFS.symm ▸ mem_singleton_self _)
    have hAll := oddD4_bridge_closed_anchors_hit_every_state G c b hLev {u}
      (mem_singleton_self _) huS
      (fun x hx=>(mem_singleton.mp hx).symm ▸ huS)
      (fun x hx y h=> (hNo y (mem_singleton.mp hx ▸ h)).elim)
    obtain ⟨g,hGR,huG⟩ := mem_oddD4Mobile.mp huM
    let g' : OddMaxColoring G :=
      ⟨Function.update g.1 u (!g.1 u),odd_tie_profile_flip_max G g.1 g.2 u
        (mem_oddD4Ties.mp huG).2⟩
    have hGG' : (oddD4FlipGraph G).Adj g g' := ⟨u,huG,rfl⟩
    obtain ⟨z,hz,hzS⟩ := hAll g hGR
    have huS₁ : u∈oddD4State G c g b := mem_singleton.mp hz ▸ hzS
    obtain ⟨z',hz',hzS'⟩ := hAll g' (hGR.trans hGG'.reachable)
    have huS₂ : u∈oddD4State G c g' b := mem_singleton.mp hz' ▸ hzS'
    rw [oddD4State_flip G c g g' b hGR huG rfl, if_pos (mem_filter.mp huS₁).2] at huS₂
    exact (mem_erase.mp huS₂).1 rfl
  have hvs := hBridge.2.2.1
  have hRsing (x : V) (hx : x∈({u,v}:Finset V)) : OddD4SingletonWitness G c b x := by
    rcases ((by simpa only [mem_insert,mem_singleton] using hx) : x=u∨x=v) with rfl|rfl
    · exact huS
    · exact hvs
  have hRclosed (x : V) (hx : x∈({u,v}:Finset V)) (y : V)
      (hy : OddD4SingletonBridge G c b x y) : y∈({u,v}:Finset V) := by
    rcases ((by simpa only [mem_insert,mem_singleton] using hx) : x=u∨x=v) with hx'|hx'
    · subst x
      have he := oddD4_no_two_distinct_bridge_neighbors G hc hShape hn hh ht hF c b hy hBridge
      exact he.symm ▸ mem_insert_of_mem (mem_singleton_self v)
    · subst x
      have he := oddD4_no_two_distinct_bridge_neighbors G hc hShape hn hh ht hF c b hy
        (oddD4_bridge_symm G c b hBridge)
      exact he.symm ▸ mem_insert_self u {v}
  refine ⟨u,v,hBridge,fun e hER=>?_⟩
  obtain ⟨x,hx,hxS⟩ := oddD4_bridge_closed_anchors_hit_every_state G c b hLev {u,v}
    (mem_insert_self _ _) huS hRsing hRclosed e hER
  rcases ((by simpa only [mem_insert,mem_singleton] using hx) : x=u∨x=v) with rfl|rfl
  · exact Or.inl hxS
  · exact Or.inr hxS

#print axioms odd_t31_h29_four_mobile_two_singleton_anchors

def oddD4PathStateIdx (i : Fin 5) : Finset (Fin 4) :=
  if i=0 then {0,1} else if i=1 then {1} else if i=2 then {1,2}
  else if i=3 then {2} else {2,3}

def oddD4PathTiesIdx (i : Fin 5) : Finset (Fin 4) :=
  if i=0 then {0} else if i=1 then {0,2} else if i=2 then {1,2}
  else if i=3 then {1,3} else {3}

private theorem oddD4_outer_mobile_pair_attaches
    (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (hLev : ∀ x, (oddD4FlipGraph G).Reachable c x →
      (oddD4State G c x b).card=1 ∨ (oddD4State G c x b).card=2)
    {u v a : V} (ha : a∈oddD4Mobile G c) (hau : a≠u) (hav : a≠v)
    (hAll : ∀ e, (oddD4FlipGraph G).Reachable c e →
      u∈oddD4State G c e b ∨ v∈oddD4State G c e b) :
    OddD4PairWitness G c b u a ∨ OddD4PairWitness G c b v a := by
  classical
  obtain ⟨e,hER,haE⟩ := oddD4_mobile_in_some_state G c b ha
  have hSize : (oddD4State G c e b).card=2 := by
    rcases hLev e hER with hOne|hTwo
    · obtain ⟨z,hZ⟩ := card_eq_one.mp hOne
      have he : a=z := mem_singleton.mp (hZ ▸ haE)
      rcases hAll e hER with huE|hvE
      · exact (hau (he.trans (mem_singleton.mp (hZ ▸ huE)).symm)).elim
      · exact (hav (he.trans (mem_singleton.mp (hZ ▸ hvE)).symm)).elim
    · exact hTwo
  rcases hAll e hER with huE|hvE
  · exact Or.inl ⟨e,hER,(eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨huE,singleton_subset_iff.mpr haE⟩)
      (by rw [hSize,card_pair hau.symm])).symm⟩
  · exact Or.inr ⟨e,hER,(eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hvE,singleton_subset_iff.mpr haE⟩)
      (by rw [hSize,card_pair hav.symm])).symm⟩

private theorem oddD4_singleton_does_not_attach_both_outer
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : OddMaxColoring G) (b : Bool) {u v a z : V}
    (hBridge : OddD4SingletonBridge G c b u v)
    (hau : a≠u) (hzu : z≠u) (hav : a≠v) (hzv : z≠v) (haz : a≠z)
    (hA : OddD4PairWitness G c b u a) (hZ : OddD4PairWitness G c b u z) : False := by
  obtain ⟨huv,hu,_,hv⟩ := hBridge
  obtain ⟨du,hdU,hsU⟩ := hu
  obtain ⟨ev,hev,hsv⟩ := hv
  obtain ⟨ea,hea,hsa⟩ := hA
  obtain ⟨ez,hez,hsz⟩ := hZ
  have hv := (oddD4_pair_witness_of_insertion G c du ev b hdU hev
    (v:=v) (by rw [hsU]; exact (fun h=>huv.symm (mem_singleton.mp h)))
    (by rw [hsU,hsv,pair_comm])).1
  have ha := (oddD4_pair_witness_of_insertion G c du ea b hdU hea
    (v:=a) (by rw [hsU]; exact (fun h=>hau (mem_singleton.mp h)))
    (by rw [hsU,hsa,pair_comm])).1
  have hz := (oddD4_pair_witness_of_insertion G c du ez b hdU hez
    (v:=z) (by rw [hsU]; exact (fun h=>hzu (mem_singleton.mp h)))
    (by rw [hsU,hsz,pair_comm])).1
  have hsub : ({v,a,z} : Finset V) ⊆ oddD4Ties G du.1 :=
    insert_subset_iff.mpr ⟨hv,insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hz⟩⟩
  have hs := card_le_card hsub
  have h3 : ({v,a,z} : Finset V).card=3 := by
    have hnv : v ∉ ({a,z} : Finset V) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨hav.symm,hzv.symm⟩
    rw [card_insert_of_notMem hnv,card_pair haz]
  rw [h3] at hs
  have h2 := odd_t31_h29_d4ties_card_at_most_two G hc hShape hn hh ht hF du
  omega

private theorem oddD4_leaf_pair_ties_eq
    (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool) {u v a : V}
    (hDR : (oddD4FlipGraph G).Reachable c d) (hER : (oddD4FlipGraph G).Reachable c e)
    (hDS : oddD4State G c d b={u}) (hES : oddD4State G c e b={u,a})
    (hau : a≠u) (hav : a≠v)
    (hLev : ∀ x, (oddD4FlipGraph G).Reachable c x →
      (oddD4State G c x b).card=1 ∨ (oddD4State G c x b).card=2)
    (hAll : ∀ x, (oddD4FlipGraph G).Reachable c x →
      u∈oddD4State G c x b ∨ v∈oddD4State G c x b) :
    oddD4Ties G e.1={a} := by
  classical
  have ha := (oddD4_pair_witness_of_insertion G c d e b hDR hER
    (v:=a) (by rw [hDS]; exact (fun h=>hau (mem_singleton.mp h)))
    (by rw [hDS,hES,pair_comm])).2
  ext z
  constructor
  · intro hz
    let f : OddMaxColoring G :=
      ⟨Function.update e.1 z (!e.1 z),odd_tie_profile_flip_max G e.1 e.2 z
        (mem_oddD4Ties.mp hz).2⟩
    have hEF : (oddD4FlipGraph G).Adj e f := ⟨z,hz,rfl⟩
    have hFR := hER.trans hEF.reachable
    have hFS := oddD4State_flip G c e f b hER hz rfl
    have hEc : (oddD4State G c e b).card=2 := by rw [hES,card_pair hau.symm]
    have hZ : e.1 z=b := by
      by_contra h
      have hm : z∉oddD4State G c e b := fun he=>h (mem_filter.mp he).2
      rw [if_neg h] at hFS
      have h3 : (oddD4State G c f b).card=3 := by rw [hFS,card_insert_of_notMem hm,hEc]
      rcases hLev f hFR with h|h <;> omega
    have hzIn : z ∈ oddD4State G c e b := mem_filter.mpr ⟨mem_oddD4Mobile.mpr ⟨e,hER,hz⟩,hZ⟩
    rw [hES] at hzIn
    rcases ((by simpa only [mem_insert,mem_singleton] using hzIn) : z=u∨z=a) with rfl|rfl
    · rw [if_pos hZ,hES,erase_insert (by simpa only [mem_singleton] using hau.symm)] at hFS
      rcases hAll f hFR with h|h
      · exact (hau (mem_singleton.mp (hFS ▸ h)).symm).elim
      · exact (hav (mem_singleton.mp (hFS ▸ h)).symm).elim
    · exact mem_singleton_self _
  · intro hz
    rw [mem_singleton.mp hz]
    exact ha

/-- A four-mobile actual component supplies the exact five projected
maximum colorings and their tie lists (no mobile adjacency assumed). -/
theorem odd_t31_h29_four_mobile_five_projected_states
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=4) :
    ∃ (b : Bool) (m : Fin 4 ↪ V) (d : Fin 5 → OddMaxColoring G),
      (∀ i, (oddD4FlipGraph G).Reachable c (d i)) ∧
      oddD4Mobile G c=Finset.univ.map m ∧
      (∀ i, oddD4State G c (d i) b=(oddD4PathStateIdx i).map m) ∧
      (∀ i, oddD4Ties G (d i).1=(oddD4PathTiesIdx i).map m) := by
  classical
  obtain ⟨b,hLev⟩ := odd_t31_h29_four_mobile_inner_levels G hc hShape hn hh ht hF c hM
  obtain ⟨u,v,hBridge,hAll⟩ :=
    odd_t31_h29_four_mobile_two_singleton_anchors G hc hShape hn hh ht hF c hM b hLev
  have hBridge' := hBridge
  obtain ⟨huv,hu,hv,hC⟩ := hBridge'
  obtain ⟨du,hRU,hSU⟩ := hu
  obtain ⟨dv,hRV,hSV⟩ := hv
  obtain ⟨ec,hRC,hSC⟩ := hC
  have huM := oddD4State_sub G c du b (hSU.symm ▸ mem_singleton_self u)
  have hvM := oddD4State_sub G c dv b (hSV.symm ▸ mem_singleton_self v)
  have huvM : ({u,v} : Finset V) ⊆ oddD4Mobile G c :=
    insert_subset_iff.mpr ⟨huM,singleton_subset_iff.mpr hvM⟩
  have hD : (oddD4Mobile G c\{u,v}).card=2 := by rw [card_sdiff_of_subset huvM,hM,card_pair huv]
  obtain ⟨a,z,haz,hAZ⟩ := card_eq_two.mp hD
  have haD : a ∈ oddD4Mobile G c\{u,v} := hAZ.symm ▸ mem_insert_self a {z}
  have hzD : z ∈ oddD4Mobile G c\{u,v} := hAZ.symm ▸ mem_insert_of_mem (mem_singleton_self z)
  obtain ⟨haM,haN⟩ := mem_sdiff.mp haD
  obtain ⟨hzM,hzN⟩ := mem_sdiff.mp hzD
  have hau : a≠u := fun he=>haN (he.symm ▸ mem_insert_self u {v})
  have hav : a≠v := fun he=>haN (he.symm ▸ mem_insert_of_mem (mem_singleton_self v))
  have hzu : z≠u := fun he=>hzN (he.symm ▸ mem_insert_self u {v})
  have hzv : z≠v := fun he=>hzN (he.symm ▸ mem_insert_of_mem (mem_singleton_self v))
  have hAa := oddD4_outer_mobile_pair_attaches G c b hLev haM hau hav hAll
  have hAz := oddD4_outer_mobile_pair_attaches G c b hLev hzM hzu hzv hAll
  have hFrame (x y : V) (hxy : x≠y) (hxu : x≠u) (hxv : x≠v)
      (hyu : y≠u) (hyv : y≠v) (hX : x∈oddD4Mobile G c) (hY : y∈oddD4Mobile G c)
      (hU : OddD4PairWitness G c b u x) (hV : OddD4PairWitness G c b v y) :
      ∃ (b : Bool) (m : Fin 4 ↪ V) (d : Fin 5 → OddMaxColoring G),
        (∀ i, (oddD4FlipGraph G).Reachable c (d i)) ∧
        oddD4Mobile G c=Finset.univ.map m ∧
        (∀ i, oddD4State G c (d i) b=(oddD4PathStateIdx i).map m) ∧
        (∀ i, oddD4Ties G (d i).1=(oddD4PathTiesIdx i).map m) := by
    obtain ⟨ea,hRA,hSA⟩ := hU
    obtain ⟨ez,hRZ,hSZ⟩ := hV
    have hTA := oddD4_leaf_pair_ties_eq G c du ea b hRU hRA hSU hSA hxu hxv hLev hAll
    have hTZ := oddD4_leaf_pair_ties_eq G c dv ez b hRV hRZ hSV hSZ hyv hyu hLev
      (fun f hf => (hAll f hf).elim Or.inr Or.inl)
    have hCX := (oddD4_pair_witness_of_insertion G c du ea b hRU hRA
      (v:=x) (by rw [hSU]; exact (fun h=>hxu (mem_singleton.mp h)))
      (by rw [hSU,hSA,pair_comm])).1
    have hCY := (oddD4_pair_witness_of_insertion G c dv ez b hRV hRZ
      (v:=y) (by rw [hSV]; exact (fun h=>hyv (mem_singleton.mp h)))
      (by rw [hSV,hSZ,pair_comm])).1
    have hCU := oddD4_pair_witness_of_insertion G c dv ec b hRV hRC
      (v:=u) (by rw [hSV]; exact (fun h=>huv (mem_singleton.mp h))) (by rw [hSV,hSC])
    have hCV := oddD4_pair_witness_of_insertion G c du ec b hRU hRC
      (v:=v) (by rw [hSU]; exact (fun h=>huv.symm (mem_singleton.mp h)))
      (by rw [hSU,hSC,pair_comm])
    have hCap f := odd_t31_h29_d4ties_card_at_most_two G hc hShape hn hh ht hF f
    have hTU : oddD4Ties G du.1={x,v} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hCX,singleton_subset_iff.mpr hCV.1⟩)
      ((hCap du).trans_eq (card_pair hxv).symm)).symm
    have hTV : oddD4Ties G dv.1={u,y} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hCU.1,singleton_subset_iff.mpr hCY⟩)
      ((hCap dv).trans_eq (card_pair hyu.symm).symm)).symm
    have hTC : oddD4Ties G ec.1={u,v} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hCU.2,singleton_subset_iff.mpr hCV.2⟩)
      ((hCap ec).trans_eq (card_pair huv).symm)).symm
    let ms : Fin 4 → V := ![x,u,v,y]
    have hm : Function.Injective ms := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [ms]
    let m : Fin 4 ↪ V := ⟨ms,hm⟩
    let d : Fin 5 → OddMaxColoring G := ![ea,du,ec,dv,ez]
    have hR (i : Fin 5) : (oddD4FlipGraph G).Reachable c (d i) := by
      fin_cases i <;> first | exact hRA | exact hRU | exact hRC | exact hRV | exact hRZ
    have hIM : Finset.univ.map m ⊆ oddD4Mobile G c := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := mem_map.mp hw
      fin_cases i <;> first | exact hX | exact huM | exact hvM | exact hY
    have hIMc : (Finset.univ.map m).card=4 := by rw [card_map]; decide
    refine ⟨b,m,d,hR,(eq_of_subset_of_card_le hIM (hM.trans hIMc.symm).le).symm,?_,?_⟩
    · intro i
      fin_cases i
      · have hh : oddD4State G c ea b={x,u} := hSA.trans (pair_comm _ _)
        simpa [d,m,ms,oddD4PathStateIdx] using hh
      · simpa [d,m,ms,oddD4PathStateIdx] using hSU
      · simpa [d,m,ms,oddD4PathStateIdx] using hSC
      · simpa [d,m,ms,oddD4PathStateIdx] using hSV
      · simpa [d,m,ms,oddD4PathStateIdx] using hSZ
    · intro i
      fin_cases i
      · simpa [d,m,ms,oddD4PathTiesIdx] using hTA
      · simpa [d,m,ms,oddD4PathTiesIdx] using hTU
      · simpa [d,m,ms,oddD4PathTiesIdx] using hTC
      · simpa [d,m,ms,oddD4PathTiesIdx] using hTV
      · simpa [d,m,ms,oddD4PathTiesIdx] using hTZ
  rcases hAa with hAu|hAv <;> rcases hAz with hZu|hZv
  · exact (oddD4_singleton_does_not_attach_both_outer G hc hShape hn hh ht hF c b
      hBridge hau hzu hav hzv haz hAu hZu).elim
  · exact hFrame a z haz hau hav hzu hzv haM hzM hAu hZv
  · exact hFrame z a haz.symm hzu hzv hau hav hzM haM hZu hAv
  · exact (oddD4_singleton_does_not_attach_both_outer G hc hShape hn hh ht hF c b
      (oddD4_bridge_symm G c b hBridge) hav hzv hau hzu haz hAv hZv).elim

#print axioms odd_t31_h29_four_mobile_five_projected_states

end Wowii384b.Kernel
