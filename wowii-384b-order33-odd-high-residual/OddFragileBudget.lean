import OddSplitForcesFragile

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_flip_tie_is_maximum
    (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (v : V)
    (heq : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    ∀ f, cutScore G f ≤ cutScore G (Function.update c v (!c v)) := by
  let d := Function.update c v (!c v)
  have hsum := flip_row_sum G c v
  have hr : rowCost G c v = rowCost G d v := by
    rw [←rowCost_eq_card] at heq
    change rowCost G c v + rowCost G d v = _ at hsum
    omega
  have hs : cutScore G c = cutScore G d := by
    rw [cutScore_split G c v, cutScore_split G d v, maxCut_flip_sub G c v, hr]
  intro f
  exact (hMax f).trans_eq hs

theorem odd_small_side_strict_if_large_one_below
    (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (q : Bool)
    (hAs : (highSide G c q).card+1 = ((countSet G).card+1)/2)
    (hF : Fails G) {v : V} (hv : v ∈ highSide G c (!q)) :
    (cutNbrs G v).card < 2*(crossNbrs G c v).card := by
  by_contra hn
  have hMaxV := maximal_cut_stable G c hMax v
  have heq : (cutNbrs G v).card = 2*(crossNbrs G c v).card := by omega
  let d := Function.update c v (!c v)
  have hdMax : ∀ f, cutScore G f ≤ cutScore G d := odd_flip_tie_is_maximum G c hMax v heq
  obtain ⟨hvH,hvc⟩ := highSide_mem.mp hv
  have hnew : highSide G d q = insert v (highSide G c q) := by
    ext x
    rw [highSide_mem,mem_insert]
    by_cases hx : x=v
    · subst x
      simp [d,hvH,hvc]
    · simp [d,hx,highSide_mem]
  have hvNot : v ∉ highSide G c q := by
    intro hv'
    have he := (highSide_mem.mp hv').2.symm.trans hvc
    cases q <;> contradiction
  exact hF ⟨_,highSide_omit G d hdMax q,by rw [hnew,card_insert_of_notMem hvNot,hAs]⟩

theorem odd_large_ties_clique
    (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (q : Bool)
    (hBs : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2)
    (hF : Fails G) {u v : V} (hu : u ∈ highSide G c q) (hv : v ∈ highSide G c q)
    (huv : u ≠ v)
    (huTie : (cutNbrs G u).card = 2*(crossNbrs G c u).card)
    (hvTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) : G.Adj u v := by
  by_contra hNot
  let d := Function.update c u (!c u)
  have hdMax : ∀ f, cutScore G f ≤ cutScore G d := odd_flip_tie_is_maximum G c hMax u huTie
  obtain ⟨huH,huc⟩ := highSide_mem.mp hu
  obtain ⟨hvH,hvc⟩ := highSide_mem.mp hv
  have hnew : highSide G d (!q) = insert u (highSide G c (!q)) := by
    ext x
    rw [highSide_mem,mem_insert]
    by_cases hx : x=u
    · subst x
      simp [d,huH,huc]
    · simp [d,hx,highSide_mem]
  have huNot : u ∉ highSide G c (!q) := by
    intro hu'
    have he := huc.symm.trans (highSide_mem.mp hu').2
    cases q <;> contradiction
  have hNs : (highSide G d (!q)).card+1 = ((countSet G).card+1)/2 := by
    rw [hnew,card_insert_of_notMem huNot]
    omega
  have hvNew : v ∈ highSide G d (!(!q)) := highSide_mem.mpr ⟨hvH, by simp [d,huv.symm,hvc]⟩
  have hStrict := odd_small_side_strict_if_large_one_below G d hdMax (!q) hNs hF hvNew
  have hc : crossNbrs G d v = crossNbrs G c v := by
    ext x
    by_cases he : x=u
    · subst x
      rw [mem_crossNbrs,mem_crossNbrs]
      have hn : ¬G.Adj v u := fun e => hNot e.symm
      simp [hn]
    · simp [mem_crossNbrs,d,he,huv.symm]
  rw [hc] at hStrict
  omega

noncomputable def oddEffectiveFragile (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    Finset V :=
  (highSide G c b).filter (fun v => ((cutNbrs G v) \ highSide G c b).card=2)

theorem odd_fragile_degree_at_most_four (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (b : Bool)
    {v : V} (hv : v ∈ oddEffectiveFragile G c b) :
    (cutNbrs G v).card ≤ 4 := by
  obtain ⟨hvS,hvR⟩ := mem_filter.mp hv
  have hSub : crossNbrs G c v ⊆ (cutNbrs G v) \ highSide G c b := by
    intro w hw
    obtain ⟨had,hd⟩ := mem_crossNbrs.mp hw
    exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,fun h =>
      hd ((highSide_mem.mp hvS).2.trans (highSide_mem.mp h).2.symm)⟩
  have hC := card_le_card hSub
  have hD := maximal_cut_stable G c hMax v
  omega

private theorem odd_fragile_cross_at_most_two (G : SimpleGraph V) (c : V → Bool)
    (b : Bool) {v : V} (hv : v ∈ oddEffectiveFragile G c b) :
    (crossNbrs G c v).card ≤ 2 := by
  obtain ⟨hvS,hvR⟩ := mem_filter.mp hv
  have hSub : crossNbrs G c v ⊆ (cutNbrs G v) \ highSide G c b := by
    intro w hw
    obtain ⟨had,hd⟩ := mem_crossNbrs.mp hw
    exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,fun h =>
      hd ((highSide_mem.mp hvS).2.trans (highSide_mem.mp h).2.symm)⟩
  exact (card_le_card hSub).trans_eq hvR

theorem odd_small_fragile_degree_three (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (q : Bool)
    (hAs : (highSide G c q).card+1 = ((countSet G).card+1)/2)
    (hF : Fails G) {v : V} (hv : v ∈ oddEffectiveFragile G c (!q)) :
    (cutNbrs G v).card = 3 := by
  have hvS := (mem_filter.mp hv).1
  have hDeg := mem_highVertices.mp (highSide_mem.mp hvS).1
  have hStrict := odd_small_side_strict_if_large_one_below G c hMax q hAs hF hvS
  have hCross := odd_fragile_cross_at_most_two G c (!q) hv
  omega

theorem odd_large_degree_four_fragiles_clique_and_cap
    (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (q : Bool)
    (hBs : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2)
    (hF : Fails G) :
    let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
    G.IsClique (D : Set V) ∧ D.card ≤ 3 := by
  dsimp only
  let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
  have hCliq : G.IsClique (D : Set V) := by
    intro u hu v hv huv
    have huD : u ∈ D := mem_coe.mp hu
    have hvD : v ∈ D := mem_coe.mp hv
    obtain ⟨huF,huC⟩ := mem_filter.mp huD
    obtain ⟨hvF,hvC⟩ := mem_filter.mp hvD
    have huS := (mem_filter.mp huF).1
    have hvS := (mem_filter.mp hvF).1
    have huX := odd_fragile_cross_at_most_two G c q huF
    have hvX := odd_fragile_cross_at_most_two G c q hvF
    have huSt := maximal_cut_stable G c hMax u
    have hvSt := maximal_cut_stable G c hMax v
    exact odd_large_ties_clique G c hMax q hBs hF huS hvS huv (by omega) (by omega)
  refine ⟨hCliq,?_⟩
  change D.card ≤ 3
  by_cases hempty : D.Nonempty
  · obtain ⟨v,hv⟩ := hempty
    obtain ⟨hvF,hvC⟩ := mem_filter.mp hv
    obtain ⟨_,hvR⟩ := mem_filter.mp hvF
    have hSub : D.erase v ⊆ cutNbrs G v ∩ highSide G c q := by
      intro w hw
      obtain ⟨hwv,hwD⟩ := mem_erase.mp hw
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr (hCliq (mem_coe.mpr hv) (mem_coe.mpr hwD) hwv.symm),
        (mem_filter.mp (mem_filter.mp hwD).1).1⟩
    have hLe := card_le_card hSub
    have hCard : ((cutNbrs G v) \ highSide G c q).card +
        (cutNbrs G v ∩ highSide G c q).card = (cutNbrs G v).card :=
      card_sdiff_add_card_inter _ _
    rw [card_erase_of_mem hv] at hLe
    omega
  · rw [not_nonempty_iff_eq_empty.mp hempty]
    simp

theorem odd_order33_t31_h29_fragile_budget
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 31)
    (hh : (highVertices G).card = 29)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hLarge : (highSide G c q).card = 15)
    (x y l : Fin 3 → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hl : Function.Injective l)
    (hxSide : ∀ i, x i ∈ highSide G c q) (hySide : ∀ i, y i ∈ highSide G c (!q))
    (hL : ∀ i, cutNbrs G (l i) = {x i,y i}) :
    let F := oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)
    let D := F.filter (fun v => (cutNbrs G v).card=4)
    let O := F.filter (fun v => (cutNbrs G v).card=3)
    (oddEffectiveFragile G c q).Nonempty ∧ F = O ∪ D ∧
      O.card ≤ 2 ∧ D.card ≤ 3 ∧ G.IsClique (D : Set V) := by
  dsimp only
  let F := oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)
  let D := F.filter (fun v => (cutNbrs G v).card=4)
  let O := F.filter (fun v => (cutNbrs G v).card=3)
  have hLargeNon : (oddEffectiveFragile G c q).Nonempty := by
    obtain ⟨v,hv,hR⟩ := odd_order33_t31_h29_disjoint_split_forces_large_fragile G hF hShape
      hn ht hh c hMax q hLarge x y l hx hy hl hxSide hySide hL
    exact ⟨v,mem_filter.mpr ⟨hv,hR⟩⟩
  have hSides := highSide_card_add G c q
  have hAs : (highSide G c q).card+1 = ((countSet G).card+1)/2 := by omega
  have hBs : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2 := by omega
  have hDH : D = (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4) := by
    ext v
    simp only [D,F,mem_filter,mem_union]
    constructor
    · rintro ⟨h|h,hc⟩
      · exact ⟨h,hc⟩
      · have hh := odd_small_fragile_degree_three G c hMax q hAs hF h
        omega
    · rintro ⟨h,hc⟩
      exact ⟨Or.inl h,hc⟩
  have hFO : F = O ∪ D := by
    ext v
    simp only [O,D,mem_union,mem_filter]
    constructor
    · intro h
      rcases mem_union.mp h with hv | hv
      · have hC := odd_fragile_degree_at_most_four G c hMax q hv
        have hD := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hv).1).1
        have hd : (cutNbrs G v).card=3 ∨ (cutNbrs G v).card=4 := by omega
        exact hd.elim (fun g => Or.inl ⟨h,g⟩) (fun g => Or.inr ⟨h,g⟩)
      · exact Or.inl ⟨h,odd_small_fragile_degree_three G c hMax q hAs hF hv⟩
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  obtain ⟨_,hCounts,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hFH : F ⊆ highVertices G := by
    intro v hv
    rcases mem_union.mp hv with hv | hv <;> exact (highSide_mem.mp (mem_filter.mp hv).1).1
  have hOI : O.image (triangleCount G) ⊆ ({2,3} : Finset ℕ) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    have hL := hCounts v (hFH (mem_filter.mp hv).1)
    have hU := triangleCount_le_choose_cutNbrs G v
    rw [(mem_filter.mp hv).2] at hU
    have hFour : (3 : ℕ).choose 2 = 3 := by decide
    rw [hFour] at hU
    simp only [mem_insert,mem_singleton]
    omega
  have hOO : O.card ≤ 2 := by
    have hCard := card_le_card hOI
    rw [card_image_of_injOn (hInj.mono (show (O : Set V) ⊆ highVertices G from
      fun _ hv => hFH (mem_filter.mp (mem_coe.mp hv)).1))] at hCard
    simpa using hCard
  change (oddEffectiveFragile G c q).Nonempty ∧ F = O ∪ D ∧
    O.card ≤ 2 ∧ D.card ≤ 3 ∧ G.IsClique (D : Set V)
  rw [hDH]
  obtain ⟨hCliq,hDC⟩ := odd_large_degree_four_fragiles_clique_and_cap G c hMax q hBs hF
  exact ⟨hLargeNon,by simpa only [← hDH] using hFO,hOO,hDC,hCliq⟩

private theorem odd_pendant_row_of_max
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    {z v : V} (hZ : cutNbrs G z = {v}) : c z ≠ c v := by
  intro hSame
  have hEmpty : crossNbrs G c z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨had,hc⟩ := mem_crossNbrs.mp hw
    have hN := mem_cutNbrs.mpr had
    rw [hZ,mem_singleton] at hN
    exact hc (hN.symm ▸ hSame)
  have hStable := maximal_cut_stable G c hMax z
  simp [hEmpty,hZ] at hStable

theorem odd_tied_does_not_support_pendant
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    {v : V} (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    ¬∃ z : V, cutNbrs G z = {v} := by
  rintro ⟨z,hZ⟩
  have hzN : v ∈ cutNbrs G z := by rw [hZ]; exact mem_singleton_self _
  have hzv : z ≠ v := (mem_cutNbrs.mp hzN).ne
  have hDiff := odd_pendant_row_of_max G c hMax hZ
  let d := Function.update c v (!c v)
  have hdMax : ∀ f, cutScore G f ≤ cutScore G d := odd_flip_tie_is_maximum G c hMax v hTie
  have hdSame : d z = d v := by
    change Function.update c v (!c v) z = Function.update c v (!c v) v
    rw [Function.update_of_ne hzv,Function.update_self]
    exact Bool.eq_not_of_ne hDiff
  exact odd_pendant_row_of_max G d hdMax hZ hdSame

theorem odd_degree_four_fragile_avoids_pendant_and_split_lows
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (b : Bool) {v : V} (hv : v ∈ oddEffectiveFragile G c b)
    (hD : (cutNbrs G v).card=4) :
    ((cutNbrs G v).card = 2*(crossNbrs G c v).card) ∧
    (¬ ∃ z : V, cutNbrs G z={v}) ∧
    (∀ l ∈ lowTwo G, ∀ x y : V, cutNbrs G l={x,y} → c x≠c y → ¬ G.Adj v l) := by
  have hCut := odd_fragile_cross_at_most_two G c b hv
  have hSt := maximal_cut_stable G c hMax v
  have hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card := by omega
  refine ⟨hTie,odd_tied_does_not_support_pendant G c hMax hTie,?_⟩
  intro l hl x y hN hC had
  obtain ⟨hvS,hR⟩ := mem_filter.mp hv
  obtain ⟨hvH,hvC⟩ := highSide_mem.mp hvS
  have hThree := lowTwo_support_effective_outside_at_least_three G c hMax hl hvH hN hC had.symm
  rw [hvC,hR] at hThree
  omega

#print axioms odd_tied_does_not_support_pendant
#print axioms odd_degree_four_fragile_avoids_pendant_and_split_lows
#print axioms odd_small_fragile_degree_three
#print axioms odd_large_degree_four_fragiles_clique_and_cap
#print axioms odd_order33_t31_h29_fragile_budget
#print axioms odd_small_side_strict_if_large_one_below
#print axioms odd_large_ties_clique
#print axioms odd_fragile_degree_at_most_four
end Wowii384b.Kernel
