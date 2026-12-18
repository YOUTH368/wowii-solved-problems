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

end Wowii384b.Kernel
