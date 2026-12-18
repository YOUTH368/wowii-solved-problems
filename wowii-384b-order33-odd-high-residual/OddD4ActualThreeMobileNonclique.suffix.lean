/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For three mobile sites, the two inner levels are 1/2 for either color. -/
theorem odd_t31_h29_three_mobile_inner_levels
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=3) (b : Bool) :
    ∀ d, (oddD4FlipGraph G).Reachable c d →
      (oddD4State G c d b).card=1 ∨ (oddD4State G c d b).card=2 := by
  classical
  have hTie d := odd_t31_h29_d4ties_card_at_most_two G hc hShape hn hh ht hF d
  let k := (highSide G c.1 b\oddD4Mobile G c).card
  have hNum (d : OddMaxColoring G) (hD : (oddD4FlipGraph G).Reachable c d) :
      (oddD4State G c d b).card+k=14 ∨ (oddD4State G c d b).card+k=15 := by
    change (oddD4State G c d b).card+(highSide G c.1 b\oddD4Mobile G c).card=14 ∨
      (oddD4State G c d b).card+(highSide G c.1 b\oddD4Mobile G c).card=15
    rw [oddD4State_card_add_fixed G c d b hD]
    rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 b with ⟨h,_⟩|⟨h,_⟩
    · exact Or.inr h
    · exact Or.inl h
  have hBound (d : OddMaxColoring G) : (oddD4State G c d b).card≤3 :=
    (card_le_card (oddD4State_sub G c d b)).trans_eq hM
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [hM]; decide : 0 < (oddD4Mobile G c).card)
  obtain ⟨d,hDR,hvD⟩ := mem_oddD4Mobile.mp hv
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v
      (mem_oddD4Ties.mp hvD).2⟩
  have hDE : (oddD4FlipGraph G).Adj d e := ⟨v,hvD,rfl⟩
  have hER := hDR.trans hDE.reachable
  have hNe := oddD4State_neighbors_card_ne G c d e b hDR hDE
  have hBd := hBound d
  have hBe := hBound e
  have hNd := hNum d hDR
  have hNe' := hNum e hER
  have hPoss : k=12 ∨ k=13 ∨ k=14 := by rcases hNd with h|h <;> rcases hNe' with h'|h' <;> omega
  rcases hPoss with h12|h13|h14
  · have hSmall (f : OddMaxColoring G) (hFR : (oddD4FlipGraph G).Reachable c f) :
        (oddD4State G c f (!b)).card≤1 := by
      have hS := oddD4State_card_sum G c f b
      rw [hM] at hS
      rcases hNum f hFR with h|h <;> omega
    have hEmp : ∃ f, (oddD4FlipGraph G).Reachable c f ∧ (oddD4State G c f (!b)).card=0 := by
      have hd := oddD4State_card_sum G c d b
      have he := oddD4State_card_sum G c e b
      rw [hM] at hd he
      have hEmp : (oddD4State G c d (!b)).card=0 ∨ (oddD4State G c e (!b)).card=0 := by omega
      exact hEmp.elim (fun h=>⟨d,hDR,h⟩) (fun h=>⟨e,hER,h⟩)
    obtain ⟨f,hFR,hEmp⟩ := hEmp
    have h := oddD4_outer_levels_mobile_le_two G c f (!b) hFR hEmp hSmall (hTie f)
    omega
  · exact fun f hFR=>by rcases hNum f hFR with h|h <;> omega
  · have hSmall (f : OddMaxColoring G) (hFR : (oddD4FlipGraph G).Reachable c f) :
        (oddD4State G c f b).card≤1 := by rcases hNum f hFR with h|h <;> omega
    have hEmp : (oddD4State G c d b).card=0 ∨ (oddD4State G c e b).card=0 := by omega
    rcases hEmp with he|he
    · have h := oddD4_outer_levels_mobile_le_two G c d b hDR he hSmall (hTie d)
      omega
    · have h := oddD4_outer_levels_mobile_le_two G c e b hER he hSmall (hTie e)
      omega

private theorem oddD4_mobile_tied_at_some_singleton_of_levels
    (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (hLev : ∀ d, (oddD4FlipGraph G).Reachable c d →
      (oddD4State G c d b).card=1 ∨ (oddD4State G c d b).card=2)
    (v : V) (hv : v∈oddD4Mobile G c) :
    ∃ d, (oddD4FlipGraph G).Reachable c d ∧ (oddD4State G c d b).card=1 ∧
      v∈oddD4Ties G d.1 := by
  classical
  obtain ⟨d,hDR,hvD⟩ := mem_oddD4Mobile.mp hv
  rcases hLev d hDR with h1|h2
  · exact ⟨d,hDR,h1,hvD⟩
  · let e : OddMaxColoring G :=
      ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v
        (mem_oddD4Ties.mp hvD).2⟩
    have hDE : (oddD4FlipGraph G).Adj d e := ⟨v,hvD,rfl⟩
    have hER := hDR.trans hDE.reachable
    have h1 : (oddD4State G c e b).card=1 := by
      have hNe := oddD4State_neighbors_card_ne G c d e b hDR hDE
      rcases hLev e hER with h|h <;> omega
    exact ⟨e,hER,h1,oddD4_flip_preserves_tie G d e hvD rfl⟩

/-- An actual three-mobile component cannot induce a triangle, even if
one of its cuts has just one tied site (unlike the older pure-two bridge). -/
theorem odd_t31_h29_three_mobile_not_clique
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=3) :
    ¬ G.IsClique ((oddD4Mobile G c) : Set V) := by
  classical
  intro hCli
  have hLev b := odd_t31_h29_three_mobile_inner_levels G hc hShape hn hh ht hF c hM b
  have hFixed (b : Bool) (v : V) (hv : v∈oddD4Mobile G c) :
      (oddD4FixedNbr G c b v).card=1 := by
    obtain ⟨d,hDR,h1,hvD⟩ := oddD4_mobile_tied_at_some_singleton_of_levels G c b (hLev b) v hv
    obtain ⟨u,hu⟩ := card_eq_one.mp h1
    have hUd : u∈oddD4State G c d b := hu.symm ▸ mem_singleton_self _
    have hvu : v≠u := fun he=>
      Finset.disjoint_left.mp (oddD4State_singleton_ties_outside G c d b hDR (hLev b) h1)
        hvD (he.symm ▸ hUd)
    have huM := oddD4State_sub G c d b hUd
    have hCross := oddD4State_singleton_cross_neighbors G c d b hDR hCli hu hv hvu
    have hNu : u∉oddD4FixedNbr G c b v := fun he=>(mem_sdiff.mp (mem_filter.mp he).1).2 huM
    obtain ⟨hDeg,hTie⟩ := mem_oddD4Ties.mp hvD
    rw [hDeg,hCross,card_insert_of_notMem hNu] at hTie
    omega
  apply odd_t31_h29_pure_two_ties_impossible G hc hShape hn hh ht hF c
  intro e hER
  obtain ⟨b,h1⟩ : ∃ b, (oddD4State G c e b).card=1 := by
    rcases hLev true e hER with h|h
    · exact ⟨true,h⟩
    · have hS := oddD4State_card_sum G c e true
      change (oddD4State G c e true).card+(oddD4State G c e false).card=_ at hS
      rw [hM] at hS
      exact ⟨false,by omega⟩
  obtain ⟨u,hu⟩ := card_eq_one.mp h1
  have huM := oddD4State_sub G c e b (hu.symm ▸ mem_singleton_self u)
  have hSub : (oddD4Mobile G c).erase u ⊆ oddD4Ties G e.1 := by
    intro v hv
    obtain ⟨hvu,hvM⟩ := mem_erase.mp hv
    have hCross := oddD4State_singleton_cross_neighbors G c e b hER hCli hu hvM hvu
    have hNu : u∉oddD4FixedNbr G c b v := fun he=>(mem_sdiff.mp (mem_filter.mp he).1).2 huM
    obtain ⟨f,_,hvF⟩ := mem_oddD4Mobile.mp hvM
    have hDeg := (mem_oddD4Ties.mp hvF).1
    apply mem_oddD4Ties.mpr
    exact ⟨hDeg,by rw [hCross,card_insert_of_notMem hNu,hFixed b v hvM,hDeg]⟩
  have hLower := card_le_card hSub
  rw [card_erase_of_mem huM,hM] at hLower
  have hUpper := odd_t31_h29_d4ties_card_at_most_two G hc hShape hn hh ht hF e
  omega

#print axioms odd_t31_h29_three_mobile_inner_levels
#print axioms odd_t31_h29_three_mobile_not_clique
end Wowii384b.Kernel
