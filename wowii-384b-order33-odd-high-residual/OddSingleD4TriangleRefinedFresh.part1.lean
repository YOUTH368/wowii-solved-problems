/- SPDX-License-Identifier: MIT -/
import OddOrder33SupportGeometry
import OddOrdinaryTwoFreshBound
import OddOneOrdinaryExclusion
import OddOrdinaryCaseClosed

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_transport_flip_maximum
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

private theorem odd_transport_flip_to_small
    (G : SimpleGraph V) (c : V → Bool) (q : Bool) {v : V}
    (hv : v ∈ highSide G c q) :
    highSide G (Function.update c v (!c v)) (!q) = insert v (highSide G c (!q)) := by
  obtain ⟨hvH,hvc⟩ := highSide_mem.mp hv
  ext x
  rw [highSide_mem,mem_insert]
  by_cases hx : x=v
  · subst x
    simp [hvH,hvc]
  · simp [hx,highSide_mem]

private theorem odd_transport_split_all
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {l : V} (hl : l ∈ lowTwo G) {v w : V}
    (hv : v ∈ cutNbrs G l) (hw : w ∈ cutNbrs G l) (hvw : v ≠ w) :
    c v ≠ c w := by
  obtain ⟨a,b,L,_,hIm,_,_,ha,hb,_,hN,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hIm.symm ▸ hl)
  rw [hN i,mem_insert,mem_singleton] at hv hw
  rcases hv with he | he <;> rcases hw with hf | hf <;> rw [he,hf] at hvw ⊢
  · exact (hvw rfl).elim
  · rw [(highSide_mem.mp (ha i)).2,(highSide_mem.mp (hb i)).2]
    cases q <;> decide
  · rw [(highSide_mem.mp (ha i)).2,(highSide_mem.mp (hb i)).2]
    cases q <;> decide
  · exact (hvw rfl).elim

theorem odd_order33_t31_h29_support_strict_cross_margin
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {l v : V} (hl : l ∈ lowTwo G) (hvH : v ∈ highVertices G) (hlv : G.Adj l v) :
    (cutNbrs G v).card < 2*(crossNbrs G c v).card := by
  have hAs : (highSide G c q).card+1 = ((countSet G).card+1)/2 := by omega
  by_cases hvc : c v = q
  · by_contra hnt
    have heq : (cutNbrs G v).card = 2*(crossNbrs G c v).card := by
      have := maximal_cut_stable G c hMax v
      omega
    let d := Function.update c v (!c v)
    have hdMax : ∀ f, cutScore G f ≤ cutScore G d := odd_transport_flip_maximum G c hMax v heq
    have hB : (highSide G c (!q)).card = 14 := by
      have := highSide_card_add G c q
      omega
    have hvOut : v ∉ highSide G c (!q) := by
      intro h
      have := (highSide_mem.mp h).2
      cases q <;> simp_all
    have hD : (highSide G d (!q)).card = 15 := by
      rw [odd_transport_flip_to_small G c q (highSide_mem.mpr ⟨hvH,hvc⟩),
        card_insert_of_notMem hvOut,hB]
    have hvN := mem_cutNbrs.mpr hlv
    have hE : ((cutNbrs G l).erase v).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hvN, mem_lowTwo.mp hl]
      decide
    obtain ⟨w,hwN⟩ := hE
    obtain ⟨hwv,hw⟩ := mem_erase.mp hwN
    have hCross := odd_transport_split_all G hc hShape hn hh ht hF c hMax q hA hl hvN hw hwv.symm
    have hdCross := odd_transport_split_all G hc hShape hn hh ht hF d hdMax (!q) hD hl hvN hw hwv.symm
    have hdEq : d v = d w := by
      change Function.update c v (!c v) v = Function.update c v (!c v) w
      rw [Function.update_self,Function.update_of_ne hwv]
      exact (Bool.eq_not_of_ne hCross.symm).symm
    exact hdCross hdEq
  · have hvc' : c v = !q := by
      cases q <;> cases hvC : c v <;> simp_all
    exact odd_small_side_strict_if_large_one_below G c hMax q hAs hF
      (highSide_mem.mpr ⟨hvH,hvc'⟩)

private theorem odd_transport_second_flip_cross_erase
    (G : SimpleGraph V) (c : V → Bool) {v w : V} (hC : c w ≠ c v) :
    crossNbrs G (Function.update c v (!c v)) w = (crossNbrs G c w).erase v := by
  have hwv : w ≠ v := fun h => hC (congrArg c h)
  ext z
  rw [mem_crossNbrs,mem_erase,mem_crossNbrs]
  by_cases hZ : z = v
  · subst z
    simp [hwv, Bool.eq_not_of_ne hC]
  · simp [hZ,hwv]

theorem odd_order33_t31_h29_cross_neighbor_of_large_tie_margin
    (G : SimpleGraph V) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool)
    {v w : V} (hv : v ∈ highSide G c q) (hw : w ∈ highSide G c (!q))
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) (hwv : G.Adj w v) :
    (cutNbrs G w).card + 2 ≤ 2*(crossNbrs G c w).card := by
  let d := Function.update c v (!c v)
  have hC : c w ≠ c v := by
    rw [(highSide_mem.mp hw).2,(highSide_mem.mp hv).2]
    cases q <;> decide
  have hX : v ∈ crossNbrs G c w := mem_crossNbrs.mpr ⟨hwv,hC⟩
  have hS := maximal_cut_stable G d (odd_transport_flip_maximum G c hMax v hTie) w
  change (cutNbrs G w).card ≤ 2*(crossNbrs G (Function.update c v (!c v)) w).card at hS
  rw [odd_transport_second_flip_cross_erase G c hC,card_erase_of_mem hX] at hS
  have hPos := card_pos.mpr (show (crossNbrs G c w).Nonempty from ⟨v,hX⟩)
  omega

theorem odd_order33_t31_h29_cross_support_neighbor_of_large_tie_margin
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {v w l : V} (hv : v ∈ highSide G c q) (hw : w ∈ highSide G c (!q))
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) (hwv : G.Adj w v)
    (hl : l ∈ lowTwo G) (hlw : G.Adj l w) :
    (cutNbrs G w).card + 3 ≤ 2*(crossNbrs G c w).card := by
  let d := Function.update c v (!c v)
  have hdMax : ∀ f, cutScore G f ≤ cutScore G d := odd_transport_flip_maximum G c hMax v hTie
  have hB : (highSide G c (!q)).card = 14 := by
    have := highSide_card_add G c q
    omega
  have hC : c w ≠ c v := by
    rw [(highSide_mem.mp hw).2,(highSide_mem.mp hv).2]
    cases q <;> decide
  have hvOut : v ∉ highSide G c (!q) := by
    intro h
    have := (highSide_mem.mp h).2
    have := (highSide_mem.mp hv).2
    cases q <;> simp_all
  have hD : (highSide G d (!q)).card = 15 := by
    rw [odd_transport_flip_to_small G c q hv,card_insert_of_notMem hvOut,hB]
  have hX : v ∈ crossNbrs G c w := mem_crossNbrs.mpr ⟨hwv,hC⟩
  have hS := odd_order33_t31_h29_support_strict_cross_margin G hc hShape hn hh ht hF
    d hdMax (!q) hD hl (highSide_mem.mp hw).1 hlw
  change (cutNbrs G w).card < 2*(crossNbrs G (Function.update c v (!c v)) w).card at hS
  rw [odd_transport_second_flip_cross_erase G c hC,card_erase_of_mem hX] at hS
  have hPos := card_pos.mpr (show (crossNbrs G c w).Nonempty from ⟨v,hX⟩)
  omega

theorem odd_order33_t31_h29_high_tie_all_neighbors_high
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {v : V} (hvH : v ∈ highVertices G)
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    cutNbrs G v ⊆ highVertices G := by
  intro l hl
  have hAdj := (mem_cutNbrs.mp hl).symm
  have hvN := mem_cutNbrs.mpr hAdj
  have hPos := card_pos.mpr (show (cutNbrs G l).Nonempty from ⟨v,hvN⟩)
  by_contra hNot
  have hLe : (cutNbrs G l).card < 3 := by
    simpa only [mem_highVertices,not_le] using hNot
  by_cases hOne : (cutNbrs G l).card = 1
  · obtain ⟨u,hu⟩ := card_eq_one.mp hOne
    have hVU : v = u := by simpa only [hu,mem_singleton] using hvN
    exact odd_tied_does_not_support_pendant G c hMax hTie ⟨l,by simpa only [hVU] using hu⟩
  · have hTwo : l ∈ lowTwo G := mem_lowTwo.mpr (by omega)
    have hStrict := odd_order33_t31_h29_support_strict_cross_margin G hc hShape hn hh ht hF
      c hMax q hA hTwo hvH hAdj
    omega

private theorem odd_transport_outside_eq_cross
    (G : SimpleGraph V) (c : V → Bool) (q : Bool) {v : V} (hvc : c v = q)
    (hNbr : cutNbrs G v ⊆ highVertices G) :
    (cutNbrs G v) \ highSide G c q = crossNbrs G c v := by
  ext u
  rw [mem_sdiff,mem_crossNbrs,highSide_mem]
  constructor
  · rintro ⟨hu,hNot⟩
    exact ⟨mem_cutNbrs.mp hu,fun h => hNot ⟨hNbr hu,h.symm.trans hvc⟩⟩
  · rintro ⟨hu,hd⟩
    exact ⟨mem_cutNbrs.mpr hu,fun h => hd (hvc.trans h.2.symm)⟩

theorem odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {v : V} (hv : v ∈ oddEffectiveFragile G c q) (hv4 : (cutNbrs G v).card=4) :
    let d := Function.update c v (!c v)
    let B := highSide G c (!q)
    let candidates := B.filter (fun w => (cutNbrs G w).card=4 ∧
       (crossNbrs G c w).card=3 ∧ w ∈ cutNbrs G v)
    (∀ e, cutScore G e ≤ cutScore G d) ∧ (highSide G d (!q)).card=15 ∧
      ((oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)) =
        insert v candidates ∧ candidates.card ≤ 1 := by
  classical
  dsimp only
  let d := Function.update c v (!c v)
  let B := highSide G c (!q)
  let candidates := B.filter (fun w => (cutNbrs G w).card=4 ∧
       (crossNbrs G c w).card=3 ∧ w ∈ cutNbrs G v)
  let D := (oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)
  change (∀ e, cutScore G e ≤ cutScore G d) ∧ (highSide G d (!q)).card=15 ∧
      D = insert v candidates ∧ candidates.card ≤ 1
  have hvA := (mem_filter.mp hv).1
  have hTie := (odd_degree_four_fragile_avoids_pendant_and_split_lows G c hMax q hv hv4).1
  have hdMax : ∀ e, cutScore G e ≤ cutScore G d := odd_transport_flip_maximum G c hMax v hTie
  have hB : B.card = 14 := by
    have := highSide_card_add G c q
    dsimp [B]
    omega
  have hvOut : v ∉ B := by
    intro h
    have h1 := (highSide_mem.mp h).2
    have h2 := (highSide_mem.mp hvA).2
    cases q <;> simp_all
  have hDside : highSide G d (!q) = insert v B := odd_transport_flip_to_small G c q hvA
  have hd15 : (highSide G d (!q)).card = 15 := by rw [hDside,card_insert_of_notMem hvOut,hB]
  have hdFragTie (w : V) (hw : w ∈ D) :
     (cutNbrs G w).card = 2*(crossNbrs G d w).card :=
    (odd_degree_four_fragile_avoids_pendant_and_split_lows G d hdMax (!q)
      (mem_filter.mp hw).1 (mem_filter.mp hw).2).1
  have hdIn (w : V) (hw : w ∈ highSide G d (!q)) (hw4 : (cutNbrs G w).card=4)
      (hwTie : (cutNbrs G w).card = 2*(crossNbrs G d w).card) : w ∈ D := by
    have hwH := (highSide_mem.mp hw).1
    have hwNbr := odd_order33_t31_h29_high_tie_all_neighbors_high G hc hShape hn hh ht hF
      d hdMax (!q) hd15 hwH hwTie
    have hOut := odd_transport_outside_eq_cross G d (!q) (highSide_mem.mp hw).2 hwNbr
    have hX : (crossNbrs G d w).card = 2 := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,hOut.symm ▸ hX⟩,hw4⟩
  have hvD : v ∈ D := by
    have hNew : v ∈ highSide G d (!q) := hDside.symm ▸ mem_insert_self _ _
    have hsum := flip_row_sum G c v
    rw [rowCost_eq_card,rowCost_eq_card] at hsum
    change (crossNbrs G c v).card + (crossNbrs G d v).card = (cutNbrs G v).card at hsum
    exact hdIn v hNew hv4 (by omega)
  have hEq : D = insert v candidates := by
    ext w
    rw [mem_insert]
    by_cases hwv : w=v
    · subst w
      simp [hvD]
    · have hChange (hwB : w ∈ B) :
          crossNbrs G d w = (crossNbrs G c w).erase v := by
        have hC : c w ≠ c v := by
          rw [(highSide_mem.mp hwB).2,(highSide_mem.mp hvA).2]
          cases q <;> decide
        exact odd_transport_second_flip_cross_erase G c hC
      simp only [hwv,false_or]
      constructor
      · intro hw
        have hwNew := (mem_filter.mp (mem_filter.mp hw).1).1
        rw [hDside,mem_insert] at hwNew
        have hwB := hwNew.resolve_left hwv
        have hw4 := (mem_filter.mp hw).2
        have hNewRow := hdFragTie w hw
        rw [hChange hwB] at hNewRow
        have hX : v ∈ crossNbrs G c w := by
          by_contra hX
          rw [erase_eq_of_notMem hX] at hNewRow
          have hAs : (highSide G c q).card+1 = ((countSet G).card+1)/2 := by omega
          have hStrict := odd_small_side_strict_if_large_one_below G c hMax q hAs hF hwB
          omega
        rw [card_erase_of_mem hX] at hNewRow
        have hPos := card_pos.mpr (show (crossNbrs G c w).Nonempty from ⟨v,hX⟩)
        exact mem_filter.mpr ⟨hwB,hw4,by omega,mem_cutNbrs.mpr (mem_crossNbrs.mp hX).1.symm⟩
      · intro hw
        obtain ⟨hwB,hw4,hX3,hwN⟩ := mem_filter.mp hw
        have hX : v ∈ crossNbrs G c w := by
          refine mem_crossNbrs.mpr ⟨(mem_cutNbrs.mp hwN).symm,?_⟩
          rw [(highSide_mem.mp hwB).2,(highSide_mem.mp hvA).2]
          cases q <;> decide
        exact hdIn w (hDside.symm ▸ mem_insert_of_mem hwB) hw4 (by
          rw [hChange hwB,card_erase_of_mem hX,hX3,hw4])
  have hNo : v ∉ candidates := fun hv => hvOut (mem_filter.mp hv).1
  have hBound : D.card ≤ 2 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ :=
      odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF d hdMax (!q) hd15
    exact h.2
  rw [hEq,card_insert_of_notMem hNo] at hBound
  exact ⟨hdMax,hd15,hEq,by omega⟩

private theorem odd_transport_highSide_recolor_low
    (G : SimpleGraph V) (c : V → Bool) (a b : Bool) {l : V} (hl : l ∈ lowTwo G) :
    highSide G (Function.update c l a) b = highSide G c b := by
  have hlH : l ∉ highVertices G := by
    rw [mem_highVertices,mem_lowTwo.mp hl]
    decide
  ext v
  rw [highSide_mem,highSide_mem]
  by_cases h : v = l
  · subst v
    simp [hlH]
  · simp [h]

private theorem odd_transport_split_low_tie
    (G : SimpleGraph V) (c : V → Bool) {l a b : V}
    (hl : l ∈ lowTwo G) (ha : a ∈ cutNbrs G l) (hb : b ∈ cutNbrs G l)
    (hC : c a ≠ c b) :
    (cutNbrs G l).card = 2*(crossNbrs G c l).card := by
  have hab : a ≠ b := fun h => hC (congrArg c h)
  have hN : cutNbrs G l = {a,b} := by
    apply eq_of_subset_of_card_le
    · intro w hw
      by_contra hNot
      have hsub : ({a,b,w} : Finset V) ⊆ cutNbrs G l := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        · exact ha
        · exact hb
        · exact hw
      have h3 := card_le_card hsub
      have hwa : w ≠ a := fun h => hNot (by simp [h])
      have hwb : w ≠ b := fun h => hNot (by simp [h])
      rw [card_insert_of_notMem (by simpa using And.intro hab hwa.symm),
        card_insert_of_notMem (by simpa using hwb.symm),card_singleton,mem_lowTwo.mp hl] at h3
      omega
    · rw [mem_lowTwo.mp hl,card_insert_of_notMem (by simpa using hab),card_singleton]
  have hXd (v : V) : v ∈ crossNbrs G c l ↔ v ∈ ({a,b}:Finset V) ∧ c l ≠ c v := by
    rw [mem_crossNbrs,←mem_cutNbrs,hN]
  by_cases hL : c l = c a
  · have hN' : crossNbrs G c l = {b} := by
      ext v
      simp only [hXd,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl|rfl,hd⟩
        · exact (hd hL).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl,hL.trans_ne hC⟩
    rw [mem_lowTwo.mp hl,hN',card_singleton]
  · have hLb : c l = c b := by
      rw [Bool.eq_not_of_ne hL,Bool.eq_not_of_ne hC.symm]
    have hN' : crossNbrs G c l = {a} := by
      ext v
      simp only [hXd,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl|rfl,hd⟩
        · rfl
        · exact (hd hLb).elim
      · rintro rfl
        exact ⟨Or.inl rfl,hL⟩
    rw [mem_lowTwo.mp hl,hN',card_singleton]

theorem odd_order33_t31_h29_cross_support_of_large_tie_degree_ge_five
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {v w l : V} (hv : v ∈ highSide G c q) (hw : w ∈ highSide G c (!q))
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) (hwv : G.Adj w v)
    (hl : l ∈ lowTwo G) (hlw : G.Adj l w) :
    5 ≤ (cutNbrs G w).card := by
  have hNo : l ∉ cutNbrs G v := by
    intro hL
    have hH := odd_order33_t31_h29_high_tie_all_neighbors_high G hc hShape hn hh ht hF
      c hMax q hA (highSide_mem.mp hv).1 hTie hL
    have := mem_highVertices.mp hH
    have := mem_lowTwo.mp hl
    omega
  have hlW : l ≠ w := hlw.ne
  let d := Function.update c l (c w)
  have hDS (b : Bool) : highSide G d b = highSide G c b :=
    odd_transport_highSide_recolor_low G c (c w) b hl
  have hwN := mem_cutNbrs.mpr hlw
  have hDMax : ∀ f, cutScore G f ≤ cutScore G d := by
    by_cases hLc : c l = c w
    · simpa [d,←hLc] using hMax
    · have hPair : ((cutNbrs G l).erase w).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem hwN,mem_lowTwo.mp hl]
        decide
      obtain ⟨z,hz⟩ := hPair
      obtain ⟨hzw,hzN⟩ := mem_erase.mp hz
      have hC := odd_transport_split_all G hc hShape hn hh ht hF c hMax q hA hl hwN hzN hzw.symm
      have hhT := odd_transport_split_low_tie G c hl hwN hzN hC
      have hflip : c w = !c l := Bool.eq_not_of_ne (Ne.symm hLc)
      simpa only [d,hflip] using odd_transport_flip_maximum G c hMax l hhT
  have hXd : crossNbrs G d v = crossNbrs G c v := by
    have hvl : v ≠ l := by
      intro he
      have h1 := mem_lowTwo.mp hl
      have h2 := mem_highVertices.mp (highSide_mem.mp hv).1
      rw [←he] at h1
      omega
    ext z
    rw [mem_crossNbrs,mem_crossNbrs]
    by_cases hz : z=l
    · subst z
      have hna : ¬ G.Adj v l := fun ha => hNo (mem_cutNbrs.mpr ha)
      simp [hna]
    · simp [d,hz,hvl]
  have hD15 : (highSide G d q).card=15 := by rw [hDS,hA]
  have hv' : v ∈ highSide G d q := (hDS q).symm ▸ hv
  have hw' : w ∈ highSide G d (!q) := (hDS (!q)).symm ▸ hw
  have hT' : (cutNbrs G v).card = 2*(crossNbrs G d v).card := hXd.symm ▸ hTie
  have hStrict := odd_order33_t31_h29_cross_support_neighbor_of_large_tie_margin
    G hc hShape hn hh ht hF d hDMax q hD15 hv' hw' hT' hwv hl hlw
  have hSub : crossNbrs G d w ⊆ (cutNbrs G w).erase l := by
    intro z hz
    obtain ⟨ha,hd⟩ := mem_crossNbrs.mp hz
    refine mem_erase.mpr ⟨?_,mem_cutNbrs.mpr ha⟩
    intro he
    subst z
    exact hd (by simp [d,hlW.symm])
  have hBound := card_le_card hSub
  rw [card_erase_of_mem (mem_cutNbrs.mpr hlw.symm)] at hBound
  omega

theorem odd_order33_t31_h29_support_adjacent_to_large_tie_degree_ge_five
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {v w l : V} (hv : v ∈ highSide G c q) (hwH : w ∈ highVertices G)
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) (hwv : G.Adj w v)
    (hl : l ∈ lowTwo G) (hlw : G.Adj l w) :
    5 ≤ (cutNbrs G w).card := by
  by_cases hcW : c w = q
  · let d := Function.update c v (!c v)
    have hB : (highSide G c (!q)).card=14 := by
      have := highSide_card_add G c q
      omega
    have hVNot : v ∉ highSide G c (!q) := by
      intro he
      have h1 := (highSide_mem.mp hv).2
      have h2 := (highSide_mem.mp he).2
      cases q <;> simp_all
    have hDS : highSide G d (!q) = insert v (highSide G c (!q)) :=
      odd_transport_flip_to_small G c q hv
    have hD15 : (highSide G d (!q)).card = 15 := by
      rw [hDS,card_insert_of_notMem hVNot,hB]
    have hv' : v ∈ highSide G d (!q) := hDS.symm ▸ mem_insert_self _ _
    have hw' : w ∈ highSide G d (!(!q)) := by
      apply highSide_mem.mpr
      refine ⟨hwH,?_⟩
      simp [d,hwv.ne,hcW]
    have hsum := flip_row_sum G c v
    rw [rowCost_eq_card,rowCost_eq_card] at hsum
    change (crossNbrs G c v).card + (crossNbrs G d v).card = (cutNbrs G v).card at hsum
    have hdTie : (cutNbrs G v).card = 2*(crossNbrs G d v).card := by omega
    exact odd_order33_t31_h29_cross_support_of_large_tie_degree_ge_five G hc hShape hn hh ht hF
      d (odd_transport_flip_maximum G c hMax v hTie) (!q) hD15 hv' hw' hdTie hwv hl hlw
  · have hcW' : c w = !q := by
      cases q <;> cases he : c w <;> simp_all
    exact odd_order33_t31_h29_cross_support_of_large_tie_degree_ge_five G hc hShape hn hh ht hF
      c hMax q hA hv (highSide_mem.mpr ⟨hwH,hcW'⟩) hTie hwv hl hlw

theorem odd_order33_t31_h29_one_to_two_degree_four_fragiles
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {v w : V} (hv : v ∈ oddEffectiveFragile G c q) (hv4 : (cutNbrs G v).card=4)
    (hw : w ∈ highSide G c (!q)) (hw4 : (cutNbrs G w).card=4)
    (hw3 : (crossNbrs G c w).card=3) (hwv : G.Adj w v) :
    ∃ d : V → Bool, (∀ e, cutScore G e ≤ cutScore G d) ∧ (highSide G d (!q)).card=15 ∧
      ((oddEffectiveFragile G d (!q)).filter (fun x => (cutNbrs G x).card=4)).card=2 := by
  classical
  obtain ⟨hd,hA',heq,hC⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF c hMax q hA hv hv4
  let candidates := (highSide G c (!q)).filter (fun u =>
    (cutNbrs G u).card=4 ∧ (crossNbrs G c u).card=3 ∧ u ∈ cutNbrs G v)
  change ((oddEffectiveFragile G (Function.update c v (!c v)) (!q)).filter
    (fun x => (cutNbrs G x).card=4)) = insert v candidates at heq
  change candidates.card ≤ 1 at hC
  have hW : w ∈ candidates := mem_filter.mpr ⟨hw,hw4,hw3,mem_cutNbrs.mpr hwv.symm⟩
  have hCard := card_pos.mpr (show candidates.Nonempty from ⟨w,hW⟩)
  have hvNot : v ∉ candidates := by
    intro h
    have hBad := mem_cutNbrs.mp (mem_filter.mp h).2.2.2
    exact hBad.ne rfl
  refine ⟨Function.update c v (!c v), hd,hA',?_⟩
  rw [heq,card_insert_of_notMem hvNot]
  omega

#print axioms odd_order33_t31_h29_support_adjacent_to_large_tie_degree_ge_five
#print axioms odd_order33_t31_h29_one_to_two_degree_four_fragiles
#print axioms odd_order33_t31_h29_cross_support_of_large_tie_degree_ge_five
#print axioms odd_order33_t31_h29_support_strict_cross_margin
#print axioms odd_order33_t31_h29_cross_neighbor_of_large_tie_margin
#print axioms odd_order33_t31_h29_cross_support_neighbor_of_large_tie_margin
#print axioms odd_order33_t31_h29_high_tie_all_neighbors_high
#print axioms odd_order33_t31_h29_large_degree_four_fragile_flip_profile
private theorem odd_single_d4_three_row_after_flip
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoTwo : ∀ d : V → Bool, (∀ e, cutScore G e ≤ cutScore G d) →
      (highSide G d (!q)).card=15 →
      ((oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)).card ≠ 2)
    {x b : V} (hx : x ∈ oddEffectiveFragile G c q) (hx4 : (cutNbrs G x).card=4)
    (hb : b ∈ highSide G c (!q))
    (hB3 : ((cutNbrs G b) \ highSide G c (!q)).card=3) (hbx : G.Adj b x) :
    (cutNbrs G b).card=3 := by
  classical
  let d := Function.update c x (!c x)
  let B := highSide G c (!q)
  let F := (oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)
  let C := B.filter (fun w => (cutNbrs G w).card=4 ∧
       (crossNbrs G c w).card=3 ∧ w ∈ cutNbrs G x)
  obtain ⟨hd,hd15,hEq,hCap⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF c hMax q hA hx hx4
  change F = insert x C at hEq
  change C.card ≤ 1 at hCap
  have hvA := (mem_filter.mp hx).1
  have hBOut : x ∉ B := by
    intro h
    have h1 := (highSide_mem.mp hvA).2
    have h2 := (highSide_mem.mp h).2
    cases q <;> simp_all
  have hSide : highSide G d (!q) = insert x B := odd_transport_flip_to_small G c q hvA
  have hSub : cutNbrs G b \ highSide G d (!q) = ((cutNbrs G b) \ B).erase x := by
    ext w
    simp only [hSide, mem_sdiff, mem_insert, mem_erase, not_or]
    tauto
  have hN : x ∈ ((cutNbrs G b) \ B) := mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbx,hBOut⟩
  have h2 : (cutNbrs G b \ highSide G d (!q)).card=2 := by
    rw [hSub,card_erase_of_mem hN,hB3]
  have hbF : b ∈ oddEffectiveFragile G d (!q) :=
    mem_filter.mpr ⟨hSide.symm ▸ mem_insert_of_mem hb,h2⟩
  have hDeg := odd_fragile_degree_at_most_four G d hd (!q) hbF
  have h3 := mem_highVertices.mp (highSide_mem.mp hb).1
  by_contra hnt
  have hb4 : (cutNbrs G b).card=4 := by omega
  have hbC : b ∈ C := (mem_insert.mp (hEq ▸ mem_filter.mpr ⟨hbF,hb4⟩)).resolve_left hbx.ne
  have hCard := card_pos.mpr (show C.Nonempty from ⟨b,hbC⟩)
  have hxNot : x ∉ C := fun g => hBOut (mem_filter.mp g).1
  apply hNoTwo d hd hd15
  change F.card=2
  rw [hEq,card_insert_of_notMem hxNot]
  omega

private theorem odd_single_d4_degree3_triangle_formula
    (G : SimpleGraph V) {b x y z : V} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hN : cutNbrs G b = insert x ({y,z}:Finset V)) :
    triangleCount G b =
      (by classical exact (if G.Adj x y then 1 else 0) +
        (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0)) := by
  classical
  have hCl : Disjoint ({x}:Finset V) ({y,z}:Finset V) := by
    simp [hxy,hxz]
  have hX : ({x}:Finset V) ∪ {y,z} = insert x ({y,z}:Finset V) := by
    ext k
    simp only [mem_union,mem_insert,mem_singleton]
  have hS : (oddEdgePairs G ({x}:Finset V)).card=0 :=
    Nat.eq_zero_of_le_zero ((odd_edgePairs_card_le_choose G _).trans_eq (by simp))
  have hSub (a : V) : (cutNbrs G a ∩ ({y,z}:Finset V)).card =
    (if G.Adj a y then 1 else 0) + (if G.Adj a z then 1 else 0) := by
    by_cases hy : G.Adj a y <;> by_cases hz : G.Adj a z
    · have he : cutNbrs G a ∩ ({y,z}:Finset V) = {y,z} := by
        ext k
        simp only [mem_inter,mem_insert,mem_singleton,mem_cutNbrs]
        exact and_iff_right_of_imp (fun hk => by rcases hk with rfl|rfl <;> assumption)
      rw [he,card_pair hyz,if_pos hy,if_pos hz]
    · have he : cutNbrs G a ∩ ({y,z}:Finset V) = {y} := by
        ext k
        simp only [mem_inter,mem_insert,mem_singleton,mem_cutNbrs]
        exact ⟨fun h => h.2.resolve_right (fun e => hz (e ▸ h.1)),
          fun e => ⟨e.symm ▸ hy,Or.inl e⟩⟩
      rw [he,card_singleton,if_pos hy,if_neg hz]
    · have he : cutNbrs G a ∩ ({y,z}:Finset V) = {z} := by
        ext k
        simp only [mem_inter,mem_insert,mem_singleton,mem_cutNbrs]
        exact ⟨fun h => h.2.resolve_left (fun e => hy (e ▸ h.1)),
          fun e => ⟨e.symm ▸ hz,Or.inr e⟩⟩
      rw [he,card_singleton,if_neg hy,if_pos hz]
    · have he : cutNbrs G a ∩ ({y,z}:Finset V) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        simp only [mem_inter,mem_insert,mem_singleton,mem_cutNbrs] at hk
        exact hk.2.elim (fun e => hy (e ▸ hk.1)) (fun e => hz (e ▸ hk.1))
      rw [he,card_empty,if_neg hy,if_neg hz]
  rw [odd_triangleCount_eq_edgePairs,hN,←hX,odd_edgePairs_card_union G _ _ hCl,hS,
    zero_add,sum_singleton,odd_two_vertex_edgePairs_card G hyz,hSub]
  omega

private theorem odd_single_d4_degree3_row (G : SimpleGraph V) {b x y : V}
    (hN : (cutNbrs G b).card=3) (hxy : x≠y) (hbx : G.Adj b x) (hby : G.Adj b y) :
    ∃ z : V, x≠z ∧ y≠z ∧ cutNbrs G b = insert x ({y,z}:Finset V) := by
  have hXN := mem_cutNbrs.mpr hbx
  have hYN : y ∈ (cutNbrs G b).erase x := mem_erase.mpr ⟨hxy.symm,mem_cutNbrs.mpr hby⟩
  have hE : (((cutNbrs G b).erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hYN,card_erase_of_mem hXN,hN]
  obtain ⟨z,hz⟩ := card_eq_one.mp hE
  have hzM : z ∈ ((cutNbrs G b).erase x).erase y := hz.symm ▸ mem_singleton_self _
  have hZN := mem_erase.mp hzM
  have hzE := mem_erase.mp hZN.2
  refine ⟨z,hzE.1.symm,hZN.1.symm,?_⟩
  rw [←insert_erase hXN,←insert_erase hYN,hz]

theorem odd_order33_t31_h29_single_d4_at_most_one_fresh_added_site
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoTwo : ∀ d : V → Bool, (∀ e, cutScore G e ≤ cutScore G d) →
      (highSide G d (!q)).card=15 →
      ((oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)).card ≠ 2)
    {x : V} (hx : x ∈ oddEffectiveFragile G c q) (hx4 : (cutNbrs G x).card=4)
    (T : Finset V)
    (hT : T ⊆ highSide G c q)
    (hFresh : ∀ y ∈ T, x≠y ∧ ¬G.Adj x y ∧
      (∀ w ∈ highSide G c (!q), ((cutNbrs G w) \ highSide G c (!q)).card=2 → ¬G.Adj y w) ∧
      2 ≤ ((cutNbrs G y) \ highSide G c (!q)).card) :
    T.card ≤ 1 := by
  classical
  let B := highSide G c (!q)
  let d := Function.update c x (!c x)
  have hA' := (mem_filter.mp hx).1
  have hxOut : x ∉ B := by
    intro h
    have h1 := (highSide_mem.mp hA').2
    have h2 := (highSide_mem.mp h).2
    cases q <;> simp_all
  have hBw : B.card+2=((countSet G).card+1)/2 := by
    have := highSide_card_add G c q
    dsimp [B]
    omega
  have hBase := highSide_omit G c hMax (!q)
  obtain ⟨hd,hd15,_,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF c hMax q hA hx hx4
  have hDS : highSide G d (!q) = insert x B := odd_transport_flip_to_small G c q hA'
  have hBase' := highSide_omit G d hd (!q)
  rw [hDS] at hBase'
  have hxRetain : 2 ≤ ((cutNbrs G x) \ B).card := by
    obtain ⟨a,b,ha,hb,hab,haA,hbA⟩ := hBase' x (mem_insert_self _ _)
    exact one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr haA,fun h=>ha (mem_insert_of_mem h)⟩,
      b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbA,fun h=>hb (mem_insert_of_mem h)⟩,hab⟩
  have hLow : ∀ w∈B, (cutNbrs G w\B).card=2 → ¬ G.Adj w x := by
    intro w hw h2 had
    obtain ⟨a,b,ha,hb,hab,haA,hbA⟩ := hBase' w (mem_insert_of_mem hw)
    have hI : ({a,b,x}:Finset V) ⊆ cutNbrs G w \ B := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr haA,fun h=>ha (mem_insert_of_mem h)⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbA,fun h=>hb (mem_insert_of_mem h)⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,hxOut⟩
    have hCnt := card_le_card hI
    have hax : a ≠ x := fun e => ha (e.symm ▸ mem_insert_self _ _)
    have hbx : b ≠ x := fun e => hb (e.symm ▸ mem_insert_self _ _)
    rw [card_insert_of_notMem (by simpa using And.intro hab hax),
      card_insert_of_notMem (by simpa using hbx),card_singleton,h2] at hCnt
    omega
  have hBlock (y : V) (hy : y∈T) :
      ∃ b∈B, (cutNbrs G b).card=3 ∧ triangleCount G b=2 ∧ G.Adj b x ∧ G.Adj b y := by
    obtain ⟨hxy,hNot,hNo,hYRetain⟩ := hFresh y hy
    have hyOut : y ∉ B := by
      intro h
      have h1 := (highSide_mem.mp (hT hy)).2
      have h2 := (highSide_mem.mp h).2
      cases q <;> simp_all
    have hNew : ∀ w∈({x,y}:Finset V), 1<((cutNbrs G w\B)\({x,y}:Finset V)).card := by
      intro w hw
      rw [mem_insert,mem_singleton] at hw
      rcases hw with hw|hw
      · subst w
        have hEq : (cutNbrs G x\B)\({x,y}:Finset V) = cutNbrs G x\B := by
          ext z
          simp only [mem_sdiff,mem_insert,mem_singleton]
          refine and_iff_left_of_imp ?_
          rintro ⟨h,_⟩ (rfl|rfl)
          · exact (mem_cutNbrs.mp h).ne rfl
          · exact hNot (mem_cutNbrs.mp h)
        rwa [hEq]
      · subst w
        have hEq : (cutNbrs G y\B)\({x,y}:Finset V) = cutNbrs G y\B := by
          ext z
          simp only [mem_sdiff,mem_insert,mem_singleton]
          refine and_iff_left_of_imp ?_
          rintro ⟨h,_⟩ (rfl|rfl)
          · exact hNot (mem_cutNbrs.mp h).symm
          · exact (mem_cutNbrs.mp h).ne rfl
        rwa [hEq]
    obtain ⟨b,hb,hRow,hbx,hby⟩ := odd_eligible_pair_requires_original_three G B hBase hBw hF
      hxOut hyOut hxy hNew (fun w hw h2=>⟨hLow w hw h2,fun h=>hNo w hw h2 h.symm⟩)
    have hDeg := odd_single_d4_three_row_after_flip G hc hShape hn hh ht hF c hMax q hA
      hNoTwo hx hx4 hb hRow hbx
    obtain ⟨z,hxz,hyz,hN⟩ := odd_single_d4_degree3_row G hDeg hxy hbx hby
    have hTc := odd_single_d4_degree3_triangle_formula G hxy hxz hyz hN
    obtain ⟨_,hCounts,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
    have hMin := hCounts b (highSide_mem.mp hb).1
    rw [if_neg hNot] at hTc
    have hT2 : triangleCount G b=2 := by split at hTc <;> split at hTc <;> omega
    exact ⟨b,hb,hDeg,hT2,hbx,hby⟩
  by_contra hToo
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (by omega : 1<T.card)
  obtain ⟨b,hb,hbD,hbTau,hbx,hby⟩ := hBlock y hy
  obtain ⟨b',hb',_,hb'Tau,_,hb'z⟩ := hBlock z hz
  obtain ⟨_,_,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have he : b = b' := hInj (highSide_mem.mp hb).1 (highSide_mem.mp hb').1
    (hbTau.trans hb'Tau.symm)
  subst b'
  have hxy := (hFresh y hy).1
  have hxz := (hFresh z hz).1
  have hyN := mem_cutNbrs.mpr hby
  have hzN := mem_cutNbrs.mpr hb'z
  have hxN := mem_cutNbrs.mpr hbx
  have hSub : insert x ({y,z}:Finset V) ⊆ cutNbrs G b := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have hN : cutNbrs G b = insert x ({y,z}:Finset V) :=
    (eq_of_subset_of_card_le hSub (by
      rw [hbD,card_insert_of_notMem (by simpa using And.intro hxy hxz),card_pair hyz])).symm
  have hcN := odd_single_d4_degree3_triangle_formula G hxy hxz hyz hN
  rw [hbTau,if_neg (hFresh y hy).2.1,if_neg (hFresh z hz).2.1] at hcN
  split at hcN <;> omega

#print axioms odd_order33_t31_h29_single_d4_at_most_one_fresh_added_site

