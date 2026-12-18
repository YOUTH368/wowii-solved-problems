  have hvC : c v = q := by
    by_contra he
    have hvB : v ∈ highSide G c (!q) :=
      highSide_mem.mpr ⟨hvH,by cases q <;> cases hcv : c v <;> simp_all⟩
    have hlt := odd_small_side_strict_if_large_one_below G c hMax q hAs hF hvB
    omega
  obtain ⟨x,y,L,hL,hIm,hX,hY,hXs,hYs,_,hN,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨⟨z,w,hZ,hCov⟩,_⟩ := odd_order33_t31_h29_split_neighborhood_cover G hShape
    hn ht hh c q x y L hX hY hL hXs hYs hN
  have hHigh : cutNbrs G v ⊆ highVertices G := by
    intro u hu
    rcases hCov u with huH | ⟨i,rfl⟩ | huZ
    · exact huH
    · have hl : L i ∈ lowTwo G := hIm ▸ mem_image_of_mem L (mem_univ i)
      have hVu := mem_cutNbrs.mpr (mem_cutNbrs.mp hu).symm
      have hCases : v = x i ∨ v = y i := by
        rw [hN] at hVu
        simpa only [mem_insert,mem_singleton] using hVu
      rcases hCases with rfl | rfl
      · exact (odd_t31_h29_maxcut_tie_avoids_low_two G hc hShape hn hh ht hF c hMax
          hTie hl (hN i)).elim
      · exact (odd_t31_h29_maxcut_tie_avoids_low_two G hc hShape hn hh ht hF c hMax
          hTie hl ((hN i).trans (pair_comm _ _))).elim
    · rw [huZ] at hu
      have hv : v ∈ cutNbrs G z := mem_cutNbrs.mpr (mem_cutNbrs.mp hu).symm
      have hEq : v = w := mem_singleton.mp (hZ ▸ hv)
      exact (odd_tied_does_not_support_pendant G c hMax hTie
        ⟨z,hEq.symm ▸ hZ⟩).elim
  have hEqR : cutNbrs G v \ highSide G c q = crossNbrs G c v := by
    ext u
    rw [mem_sdiff,mem_crossNbrs]
    constructor
    · rintro ⟨hu,hnU⟩
      exact ⟨mem_cutNbrs.mp hu,fun e => hnU (highSide_mem.mpr ⟨hHigh hu,e.symm.trans hvC⟩)⟩
    · rintro ⟨hu,he⟩
      exact ⟨mem_cutNbrs.mpr hu,fun hx => he (hvC.trans (highSide_mem.mp hx).2.symm)⟩
  exact ⟨mem_filter.mpr ⟨highSide_mem.mpr ⟨hvH,hvC⟩,by rw [hEqR]; omega⟩,hHigh⟩

#print axioms odd_t31_h29_degree_four_tie_actual

/-- The degree-four true ties of a coloring. -/
noncomputable def oddD4Ties (G : SimpleGraph V) (c : V → Bool) : Finset V := by
  classical
  exact univ.filter (fun v => (cutNbrs G v).card = 4 ∧
    (cutNbrs G v).card = 2*(crossNbrs G c v).card)

omit [DecidableEq V] in
theorem mem_oddD4Ties {G : SimpleGraph V} {c : V → Bool} {v : V} :
    v ∈ oddD4Ties G c ↔ (cutNbrs G v).card = 4 ∧
      (cutNbrs G v).card = 2*(crossNbrs G c v).card := by
  classical
  simp [oddD4Ties]

theorem odd_t31_h29_d4ties_eq_fragiles
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (q : Bool) (hA : (highSide G c q).card = 15) :
    oddD4Ties G c = (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4) := by
  classical
  ext v
  rw [mem_oddD4Ties,mem_filter]
  constructor
  · rintro ⟨hD,hTie⟩
    exact ⟨(odd_t31_h29_degree_four_tie_actual G hc hShape hn hh ht hF c hMax q hA hD hTie).1,hD⟩
  · rintro ⟨hf,hD⟩
    exact ⟨hD,(odd_degree_four_fragile_avoids_pendant_and_split_lows G c hMax q hf hD).1⟩

abbrev OddMaxColoring (G : SimpleGraph V) :=
  {c : V → Bool // ∀ f, cutScore G f ≤ cutScore G c}

noncomputable def oddD4FlipGraph (G : SimpleGraph V) : SimpleGraph (OddMaxColoring G) where
  Adj c d := ∃ v ∈ oddD4Ties G c.1, d.1 = Function.update c.1 v (!c.1 v)
  symm := ⟨by
    rintro c d ⟨v,hv,hd⟩
    obtain ⟨hD,hTie⟩ := mem_oddD4Ties.mp hv
    have hsum := flip_row_sum G c.1 v
    change rowCost G c.1 v + rowCost G (Function.update c.1 v (!c.1 v)) v = _ at hsum
    rw [rowCost_eq_card,rowCost_eq_card,←hd] at hsum
    have hTieD : (cutNbrs G v).card = 2*(crossNbrs G d.1 v).card := by omega
    refine ⟨v,mem_oddD4Ties.mpr ⟨hD,hTieD⟩,?_⟩
    rw [hd]
    funext x
    by_cases hx : x=v
    · subst x
      simp
    · simp [Function.update_of_ne hx]⟩
  loopless := ⟨by
    rintro c ⟨v,_,hc⟩
    have hi := congrFun hc v
    rw [Function.update_self] at hi
    exact Bool.not_ne_self _ hi.symm⟩

theorem oddD4_flip_is_adj (G : SimpleGraph V) (c : OddMaxColoring G)
    (v : V) (hv : v ∈ oddD4Ties G c.1) :
    (oddD4FlipGraph G).Adj c
      (⟨Function.update c.1 v (!c.1 v),
        odd_tie_profile_flip_max G c.1 c.2 v (mem_oddD4Ties.mp hv).2⟩ : OddMaxColoring G) := by
  exact ⟨v,hv,rfl⟩

noncomputable def oddD4Mobile (G : SimpleGraph V) (c : OddMaxColoring G) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ d : OddMaxColoring G,
    (oddD4FlipGraph G).Reachable c d ∧ v ∈ oddD4Ties G d.1)

theorem mem_oddD4Mobile {G : SimpleGraph V} {c : OddMaxColoring G} {v : V} :
    v ∈ oddD4Mobile G c ↔ ∃ d : OddMaxColoring G,
    (oddD4FlipGraph G).Reachable c d ∧ v ∈ oddD4Ties G d.1 := by
  classical
  simp [oddD4Mobile]

theorem oddD4_flip_colors_constant_outside_mobile (G : SimpleGraph V)
    {c d : OddMaxColoring G} (hReach : (oddD4FlipGraph G).Reachable c d) {v : V}
    (hv : v ∉ oddD4Mobile G c) : d.1 v = c.1 v := by
  rw [reachable_eq_reflTransGen] at hReach
  induction hReach with
  | refl => rfl
  | @tail y z hp e ih =>
    obtain ⟨w,hw,he⟩ := e
    have hne : v ≠ w := by
      intro h
      subst w
      exact hv (mem_oddD4Mobile.mpr ⟨y,by rwa [reachable_eq_reflTransGen],hw⟩)
    exact (congrFun he v).trans ((Function.update_of_ne hne _ _).trans ih)

#print axioms odd_t31_h29_d4ties_eq_fragiles
#print axioms oddD4_flip_is_adj
#print axioms oddD4_flip_colors_constant_outside_mobile

theorem odd_t31_h29_d4tie_clique
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : OddMaxColoring G) :
    G.IsClique ((oddD4Ties G c.1) : Set V) := by
  obtain ⟨q,hA⟩ : ∃ q, (highSide G c.1 q).card = 15 := by
    rcases odd_maxcut_15_14 G hF hh ht c.1 c.2 true with ⟨h,_⟩ | ⟨_,h⟩
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have hSum := highSide_card_add G c.1 q
  have hB : (highSide G c.1 (!q)).card+2 = ((countSet G).card+1)/2 := by omega
  rw [odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF c.1 c.2 q hA]
  exact (odd_large_degree_four_fragiles_clique_and_cap G c.1 c.2 q hB hF).1

theorem odd_t31_h29_d4_mobile_card_le_four
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : OddMaxColoring G)
    (hTwo : ∀ d, (oddD4FlipGraph G).Reachable c d → (oddD4Ties G d.1).card = 2) :
    (oddD4Mobile G c).card ≤ 4 := by
  have hD (v : V) (hv : v ∈ oddD4Mobile G c) : (cutNbrs G v).card = 4 := by
    obtain ⟨d,_,hT⟩ := mem_oddD4Mobile.mp hv
    exact (mem_oddD4Ties.mp hT).1
  have hM : oddD4Mobile G c ⊆ highVertices G :=
    fun _ hv => mem_highVertices.mpr (by rw [hD _ hv]; decide)
  obtain ⟨_,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  refine degree_four_adjacent_set_card_le_four G _ hD (fun _ h => hCount _ (hM h))
    (hInj.mono hM) ?_
  intro v hv
  obtain ⟨d,hReach,hT⟩ := mem_oddD4Mobile.mp hv
  have h2 := card_eq_two.mp (hTwo d hReach)
  obtain ⟨a,b,hab,hEq⟩ := h2
  have hA : a ∈ oddD4Ties G d.1 := hEq.symm ▸ mem_insert_self _ _
  have hB : b ∈ oddD4Ties G d.1 := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hvab : v = a ∨ v = b := by rw [hEq] at hT; simpa only [mem_insert,mem_singleton] using hT
  have he := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF d hA hB hab
  rcases hvab with rfl|rfl
  · exact ⟨b,mem_oddD4Mobile.mpr ⟨d,hReach,hB⟩,he⟩
  · exact ⟨a,mem_oddD4Mobile.mpr ⟨d,hReach,hA⟩,he.symm⟩

/-- If all cuts in a flip component have exactly two degree-four ties,
the mobile sites of this component number at most four. -/
theorem odd_t31_h29_reachable_one_tie_or_mobile_cap
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : OddMaxColoring G) :
    (∃ d, (oddD4FlipGraph G).Reachable c d ∧ (oddD4Ties G d.1).card = 1) ∨
    (oddD4Mobile G c).card ≤ 4 := by
  by_cases h : ∃ d, (oddD4FlipGraph G).Reachable c d ∧ (oddD4Ties G d.1).card = 1
  · exact Or.inl h
  apply Or.inr
  apply odd_t31_h29_d4_mobile_card_le_four G hc hShape hn hh ht hF c
  intro d hReach
  obtain ⟨q,hA⟩ : ∃ q, (highSide G d.1 q).card = 15 := by
    rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 true with ⟨h,_⟩ | ⟨_,h⟩
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  rw [odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF d.1 d.2 q hA]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h2⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF d.1 d.2 q hA
  obtain ⟨v,hv,hD⟩ :=
    odd_order33_t31_h29_maxcut_large_has_degree_four_fragile G hc hShape hn hh ht hF d.1 d.2 q hA
  have hPositive : 0 < ((oddEffectiveFragile G d.1 q).filter (fun v => (cutNbrs G v).card=4)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hD⟩⟩
  have hNotOne : ((oddEffectiveFragile G d.1 q).filter (fun v => (cutNbrs G v).card=4)).card ≠ 1 := by
    intro h1
    exact h ⟨d,hReach,(congrArg Finset.card (odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF d.1 d.2 q hA)).trans h1⟩
  omega

#print axioms odd_t31_h29_d4tie_clique
#print axioms odd_t31_h29_d4_mobile_card_le_four
#print axioms odd_t31_h29_reachable_one_tie_or_mobile_cap

noncomputable def oddD4State (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool) : Finset V :=
  (oddD4Mobile G c).filter (fun v => d.1 v = b)

theorem oddD4State_sub (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool) :
    oddD4State G c d b ⊆ oddD4Mobile G c := filter_subset _ _

theorem oddD4State_inj (G : SimpleGraph V) (c d₁ d₂ : OddMaxColoring G) (b : Bool)
    (h₁ : (oddD4FlipGraph G).Reachable c d₁) (h₂ : (oddD4FlipGraph G).Reachable c d₂)
    (he : oddD4State G c d₁ b = oddD4State G c d₂ b) : d₁ = d₂ := by
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ oddD4Mobile G c
  · have h := congrArg (fun a : Finset V => v ∈ a) he
    simp only [oddD4State,mem_filter,hv,true_and] at h
    cases h1 : d₁.1 v <;> cases h2 : d₂.1 v <;> cases b <;> simp_all
  · exact (oddD4_flip_colors_constant_outside_mobile G h₁ hv).trans
      (oddD4_flip_colors_constant_outside_mobile G h₂ hv).symm

theorem oddD4State_flip (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool)
    (hD : (oddD4FlipGraph G).Reachable c d) {v : V} (hv : v ∈ oddD4Ties G d.1)
    (he : e.1 = Function.update d.1 v (!d.1 v)) :
    oddD4State G c e b =
      if d.1 v = b then (oddD4State G c d b).erase v else insert v (oddD4State G c d b) := by
  classical
  have hM := mem_oddD4Mobile.mpr ⟨d,hD,hv⟩
  ext w
  by_cases hw : w = v
  · subst w
    unfold oddD4State
    rw [he,mem_filter,Function.update_self]
    cases hdv : d.1 v <;> cases b <;> simp [hdv,hM]
  · unfold oddD4State
    rw [mem_filter,he,Function.update_of_ne hw]
    by_cases hC : d.1 v=b <;> simp [hC,hw]

/-- Number of vertices of a chosen color outside the mobile component
stays constant. The result also identifies the two projection sizes. -/
theorem oddD4State_card_add_fixed (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool)
    (hD : (oddD4FlipGraph G).Reachable c d) :
    (oddD4State G c d b).card + (highSide G c.1 b \ oddD4Mobile G c).card =
      (highSide G d.1 b).card := by
  have hHigh : oddD4Mobile G c ⊆ highVertices G := by
    intro v hv
    obtain ⟨e,_,ht⟩ := mem_oddD4Mobile.mp hv
    exact mem_highVertices.mpr (by rw [(mem_oddD4Ties.mp ht).1]; decide)
  have hS : oddD4State G c d b = highSide G d.1 b ∩ oddD4Mobile G c := by
    ext x
    rw [oddD4State,mem_filter,mem_inter,highSide_mem]
    exact ⟨fun ⟨h,cx⟩ => ⟨⟨hHigh h,cx⟩,h⟩,fun ⟨⟨_,cx⟩,h⟩ => ⟨h,cx⟩⟩
  have hF : highSide G c.1 b \ oddD4Mobile G c = highSide G d.1 b \ oddD4Mobile G c := by
    ext x
    simp only [mem_sdiff,highSide_mem]
    constructor <;> rintro ⟨⟨hx,he⟩,hn⟩
    · exact ⟨⟨hx,(oddD4_flip_colors_constant_outside_mobile G hD hn).trans he⟩,hn⟩
    · exact ⟨⟨hx,(oddD4_flip_colors_constant_outside_mobile G hD hn).symm.trans he⟩,hn⟩
  rw [hS,hF,card_inter_add_card_sdiff]

theorem oddD4State_card_sum (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool) :
    (oddD4State G c d b).card + (oddD4State G c d (!b)).card =
      (oddD4Mobile G c).card := by
  have hC : oddD4State G c d (!b) = oddD4Mobile G c \ oddD4State G c d b := by
    ext x
    simp only [mem_sdiff,oddD4State,mem_filter]
    cases hc : d.1 x <;> cases b <;> simp
  rw [hC,card_sdiff_of_subset (oddD4State_sub G c d b)]
  exact Nat.add_sub_of_le (card_le_card (oddD4State_sub G c d b))

#print axioms oddD4State_inj
#print axioms oddD4State_flip
#print axioms oddD4State_card_add_fixed
#print axioms oddD4State_card_sum

theorem oddD4State_neighbors_card_ne (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool)
    (hD : (oddD4FlipGraph G).Reachable c d) (hde : (oddD4FlipGraph G).Adj d e) :
    (oddD4State G c d b).card ≠ (oddD4State G c e b).card := by
  classical
  obtain ⟨v,hv,he⟩ := hde
  have hM := mem_oddD4Mobile.mpr ⟨d,hD,hv⟩
  rw [oddD4State_flip G c d e b hD hv he]
  by_cases heB : d.1 v=b
  · have hm : v ∈ oddD4State G c d b := mem_filter.mpr ⟨hM,heB⟩
    rw [if_pos heB,card_erase_of_mem hm]
    have hp := card_pos.mpr ⟨v,hm⟩
    omega
  · have hn : v ∉ oddD4State G c d b := fun hx => heB (mem_filter.mp hx).2
    rw [if_neg heB,card_insert_of_notMem hn]
    omega

theorem oddD4_has_two_neighbors (G : SimpleGraph V) (c : OddMaxColoring G)
    (hTwo : (oddD4Ties G c.1).card = 2) :
    ∃ d e : OddMaxColoring G, d ≠ e ∧
      (oddD4FlipGraph G).Adj c d ∧ (oddD4FlipGraph G).Adj c e := by
  classical
  obtain ⟨u,v,huv,hE⟩ := card_eq_two.mp hTwo
  have hu : u ∈ oddD4Ties G c.1 := hE.symm ▸ mem_insert_self _ _
  have hv : v ∈ oddD4Ties G c.1 := hE.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  refine ⟨_,_,?_,oddD4_flip_is_adj G c u hu,oddD4_flip_is_adj G c v hv⟩
  intro h
  have he := congrFun (congrArg Subtype.val h) u
  change Function.update c.1 u (!c.1 u) u = Function.update c.1 v (!c.1 v) u at he
  rw [Function.update_self,Function.update_of_ne huv] at he
  exact Bool.not_ne_self _ he

/-- Under the pure two-tie assumption every reachable projected state
has another reachable projected state at the same cardinality level. -/
theorem oddD4_two_states_each_level (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool)
    (hF : Fails G) (hh : (highVertices G).card=29) (ht : (countSet G).card=31)
    (hTwo : ∀ e, (oddD4FlipGraph G).Reachable c e → (oddD4Ties G e.1).card=2)
    (hD : (oddD4FlipGraph G).Reachable c d) :
    ∃ e, (oddD4FlipGraph G).Reachable c e ∧
      (oddD4State G c e b).card = (oddD4State G c d b).card ∧
      oddD4State G c e b ≠ oddD4State G c d b := by
  obtain ⟨f,_,_,hdf,_⟩ := oddD4_has_two_neighbors G d (hTwo d hD)
  have hFreach := hD.trans hdf.reachable
  obtain ⟨e₁,e₂,he,hfe₁,hfe₂⟩ := oddD4_has_two_neighbors G f (hTwo f hFreach)
  have hE₁ := hFreach.trans hfe₁.reachable
  have hE₂ := hFreach.trans hfe₂.reachable
  have hConst (g : OddMaxColoring G) :=
    odd_maxcut_15_14 G hF hh ht g.1 g.2 b
  have hCompare (g : OddMaxColoring G) (hg : (oddD4FlipGraph G).Reachable c g)
      (hfg : (oddD4FlipGraph G).Adj f g) :
      (oddD4State G c g b).card = (oddD4State G c d b).card := by
    have hdc := oddD4State_neighbors_card_ne G c d f b hD hdf
    have hgc := oddD4State_neighbors_card_ne G c f g b hFreach hfg
    have hdS := oddD4State_card_add_fixed G c d b hD
    have hfS := oddD4State_card_add_fixed G c f b hFreach
    have hgS := oddD4State_card_add_fixed G c g b hg
    rcases hConst d with ⟨a,_⟩|⟨a,_⟩ <;>
      rcases hConst f with ⟨b',_⟩|⟨b',_⟩ <;>
      rcases hConst g with ⟨c',_⟩|⟨c',_⟩ <;> omega
  by_cases h : oddD4State G c e₁ b = oddD4State G c d b
  · refine ⟨e₂,hE₂,hCompare e₂ hE₂ hfe₂,fun h₂ => ?_⟩
    exact he (oddD4State_inj G c e₁ e₂ b hE₁ hE₂ (h.trans h₂.symm))
  · exact ⟨e₁,hE₁,hCompare e₁ hE₁ hfe₁,h⟩

#print axioms oddD4State_neighbors_card_ne
#print axioms oddD4_has_two_neighbors
#print axioms oddD4_two_states_each_level

theorem oddD4State_inner_levels (G : SimpleGraph V) (c : OddMaxColoring G)
    (hF : Fails G) (hh : (highVertices G).card=29) (ht : (countSet G).card=31)
    (hTwo : ∀ e, (oddD4FlipGraph G).Reachable c e → (oddD4Ties G e.1).card=2)
    (hM : (oddD4Mobile G c).card ≤ 4) :
    ∃ b : Bool, ∀ d, (oddD4FlipGraph G).Reachable c d →
      (oddD4State G c d b).card = 1 ∨ (oddD4State G c d b).card = 2 := by
  have hInterior (d : OddMaxColoring G) (hD : (oddD4FlipGraph G).Reachable c d) :
      0 < (oddD4State G c d true).card ∧
        (oddD4State G c d true).card < (oddD4Mobile G c).card := by
    obtain ⟨e,_,hEq,hNe⟩ := oddD4_two_states_each_level G c d true hF hh ht hTwo hD
    constructor
    · by_contra! h
      have h1 := card_eq_zero.mp (show (oddD4State G c d true).card=0 by omega)
      have h2 := card_eq_zero.mp (hEq.trans (show (oddD4State G c d true).card=0 by omega))
      exact hNe (h2.trans h1.symm)
    · by_contra! h
      have h1 := eq_of_subset_of_card_le (oddD4State_sub G c d true) h
      have h2 := eq_of_subset_of_card_le (oddD4State_sub G c e true) (by rwa [hEq])
      exact hNe (h2.trans h1.symm)
  have hC : (oddD4FlipGraph G).Reachable c c := Reachable.refl _
  obtain ⟨e,_,_,hCe,_⟩ := oddD4_has_two_neighbors G c (hTwo c hC)
  have hE := hCe.reachable
  let k := (highSide G c.1 true \ oddD4Mobile G c).card
  have hcF : (oddD4State G c c true).card + k = (highSide G c.1 true).card :=
    oddD4State_card_add_fixed G c c true hC
  have heF : (oddD4State G c e true).card + k = (highSide G e.1 true).card :=
    oddD4State_card_add_fixed G c e true hE
  have hCeNe := oddD4State_neighbors_card_ne G c c e true hC hCe
  obtain ⟨hcPos,hcSmall⟩ := hInterior c hC
  obtain ⟨hePos,heSmall⟩ := hInterior e hE
  have hK : k=13 ∨ k=12 := by
    rcases odd_maxcut_15_14 G hF hh ht c.1 c.2 true with ⟨a,_⟩|⟨a,_⟩ <;>
      rcases odd_maxcut_15_14 G hF hh ht e.1 e.2 true with ⟨b,_⟩|⟨b,_⟩ <;> omega
  rcases hK with h13 | h12
  · refine ⟨true,?_⟩
    intro d hD
    have h := oddD4State_card_add_fixed G c d true hD
    change (oddD4State G c d true).card + k = _ at h
    rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 true with ⟨a,_⟩|⟨a,_⟩ <;> omega
  · refine ⟨false,?_⟩
    intro d hD
    have h := oddD4State_card_add_fixed G c d true hD
    change (oddD4State G c d true).card + k = _ at h
    have hs := oddD4State_card_sum G c d true
    have hm4 : (oddD4Mobile G c).card = 4 := by
      rcases odd_maxcut_15_14 G hF hh ht c.1 c.2 true with ⟨a,_⟩|⟨a,_⟩ <;>
        rcases odd_maxcut_15_14 G hF hh ht e.1 e.2 true with ⟨b,_⟩|⟨b,_⟩ <;> omega
    change (oddD4State G c d true).card + (oddD4State G c d false).card = _ at hs
    rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 true with ⟨a,_⟩|⟨a,_⟩ <;> omega

theorem oddD4State_insert_gives_tie (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool)
    (hD : (oddD4FlipGraph G).Reachable c d) (hE : (oddD4FlipGraph G).Reachable c e)
    {v : V} (hv : v ∉ oddD4State G c d b)
    (he : oddD4State G c e b = insert v (oddD4State G c d b)) :
    v ∈ oddD4Ties G d.1 := by
  classical
  have hve : v ∈ oddD4State G c e b := he.symm ▸ mem_insert_self _ _
  obtain ⟨hvM,hvE⟩ := mem_filter.mp hve
  have hvD : d.1 v ≠ b := fun hc => hv (mem_filter.mpr ⟨hvM,hc⟩)
  have H : e.1 = Function.update d.1 v (!d.1 v) := by
    funext x
    by_cases hx : x=v
    · subst x
      rw [Function.update_self,hvE]
      cases hv' : d.1 v <;> cases b <;> simp_all
    · rw [Function.update_of_ne hx]
      by_cases hxM : x ∈ oddD4Mobile G c
      · have h : x ∈ oddD4State G c e b ↔ x ∈ oddD4State G c d b := by
          rw [he,mem_insert]
          simp [hx]
        simp only [oddD4State,mem_filter,hxM,true_and] at h
        cases hxD : d.1 x <;> cases hxE : e.1 x <;> cases b <;> simp_all
      · exact (oddD4_flip_colors_constant_outside_mobile G hE hxM).trans
          (oddD4_flip_colors_constant_outside_mobile G hD hxM).symm
  obtain ⟨f,_,hvT⟩ := mem_oddD4Mobile.mp hvM
  have hDeg := (mem_oddD4Ties.mp hvT).1
  have hCut : cutScore G d.1 = cutScore G e.1 := le_antisymm (e.2 _) (d.2 _)
  rw [H,cutScore_split G (Function.update d.1 v (!d.1 v)) v,
    cutScore_split G d.1 v,maxCut_flip_sub G d.1 v] at hCut
  have hsum := flip_row_sum G d.1 v
  have hTie : (cutNbrs G v).card = 2*(crossNbrs G d.1 v).card := by
    rw [←rowCost_eq_card]
    change rowCost G d.1 v + rowCost G (Function.update d.1 v (!d.1 v)) v = _ at hsum
    omega
  exact mem_oddD4Ties.mpr ⟨hDeg,hTie⟩

#print axioms oddD4State_inner_levels
#print axioms oddD4State_insert_gives_tie

theorem oddD4State_pair_ties_eq (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool)
    (hD : (oddD4FlipGraph G).Reachable c d)
    (hTwo : ∀ e, (oddD4FlipGraph G).Reachable c e → (oddD4Ties G e.1).card = 2)
    (hLevels : ∀ e, (oddD4FlipGraph G).Reachable c e →
      (oddD4State G c e b).card = 1 ∨ (oddD4State G c e b).card = 2)
    (hS : (oddD4State G c d b).card = 2) :
    oddD4Ties G d.1 = oddD4State G c d b := by
  classical
  refine eq_of_subset_of_card_le ?_ (by rw [hS,hTwo d hD])
  intro v hv
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v (mem_oddD4Ties.mp hv).2⟩
  have hE : (oddD4FlipGraph G).Reachable c e := hD.trans (oddD4_flip_is_adj G d v hv).reachable
  have hf := oddD4State_flip G c d e b hD hv rfl
  by_cases he : d.1 v=b
  · exact mem_filter.mpr ⟨mem_oddD4Mobile.mpr ⟨d,hD,hv⟩,he⟩
  · have hn : v ∉ oddD4State G c d b := fun h => he (mem_filter.mp h).2
    have p := hLevels e hE
    rw [hf,if_neg he,card_insert_of_notMem hn,hS] at p
    omega

theorem oddD4State_singleton_ties_outside (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool)
    (hD : (oddD4FlipGraph G).Reachable c d)
    (hLevels : ∀ e, (oddD4FlipGraph G).Reachable c e →
      (oddD4State G c e b).card = 1 ∨ (oddD4State G c e b).card = 2)
    (hS : (oddD4State G c d b).card = 1) :
    Disjoint (oddD4Ties G d.1) (oddD4State G c d b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hs
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v (mem_oddD4Ties.mp hv).2⟩
  have hE : (oddD4FlipGraph G).Reachable c e := hD.trans (oddD4_flip_is_adj G d v hv).reachable
  have hf := oddD4State_flip G c d e b hD hv rfl
  have p := hLevels e hE
  rw [hf,if_pos (mem_filter.mp hs).2,card_erase_of_mem hs,hS] at p
  omega

theorem oddD4State_all_mobile_singletons (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (hTwo : ∀ e, (oddD4FlipGraph G).Reachable c e → (oddD4Ties G e.1).card = 2)
    (hLevels : ∀ e, (oddD4FlipGraph G).Reachable c e →
      (oddD4State G c e b).card = 1 ∨ (oddD4State G c e b).card = 2) :
    ∀ v ∈ oddD4Mobile G c, ∃ d, (oddD4FlipGraph G).Reachable c d ∧ oddD4State G c d b = {v} := by
  classical
  intro v hv
  obtain ⟨d,hD,hvT⟩ := mem_oddD4Mobile.mp hv
  have pair_case (e : OddMaxColoring G) (hE : (oddD4FlipGraph G).Reachable c e)
      (hE2 : (oddD4State G c e b).card = 2) (hvE : v ∈ oddD4State G c e b) :
      ∃ f, (oddD4FlipGraph G).Reachable c f ∧ oddD4State G c f b = {v} := by
    obtain ⟨a,a',haa',he⟩ := card_eq_two.mp hE2
    have haV : v = a ∨ v = a' := by rw [he] at hvE; simpa only [mem_insert,mem_singleton] using hvE
    have hex : ∃ w, w ≠ v ∧ oddD4State G c e b = {w,v} := by
      rcases haV with rfl | rfl
      · exact ⟨a',haa'.symm,he.trans (pair_comm _ _)⟩
      · exact ⟨a,haa',he⟩
    obtain ⟨w,hwv,hwe⟩ := hex
    have hwE : w ∈ oddD4State G c e b := hwe.symm ▸ mem_insert_self _ _
    have hwT := (oddD4State_pair_ties_eq G c e b hE hTwo hLevels hE2).symm ▸ hwE
    let f : OddMaxColoring G :=
      ⟨Function.update e.1 w (!e.1 w),odd_tie_profile_flip_max G e.1 e.2 w (mem_oddD4Ties.mp hwT).2⟩
    have hf := oddD4State_flip G c e f b hE hwT rfl
    refine ⟨f,hE.trans (oddD4_flip_is_adj G e w hwT).reachable,?_⟩
    rw [hf,if_pos (mem_filter.mp hwE).2,hwe,erase_insert (by simpa)]
  rcases hLevels d hD with h1 | h2
  · have hvN : v ∉ oddD4State G c d b := fun hx =>
      (Finset.disjoint_left.mp (oddD4State_singleton_ties_outside G c d b hD hLevels h1)) hvT hx
    have hvC : d.1 v ≠ b := fun he => hvN (mem_filter.mpr ⟨hv,he⟩)
    let e : OddMaxColoring G :=
      ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v (mem_oddD4Ties.mp hvT).2⟩
    have he := oddD4State_flip G c d e b hD hvT rfl
    rw [if_neg hvC] at he
    apply pair_case e (hD.trans (oddD4_flip_is_adj G d v hvT).reachable)
    · rw [he,card_insert_of_notMem hvN,h1]
    · rw [he]; exact mem_insert_self _ _
  · exact pair_case d hD h2 ((oddD4State_pair_ties_eq G c d b hD hTwo hLevels h2) ▸ hvT)

#print axioms oddD4State_pair_ties_eq
#print axioms oddD4State_singleton_ties_outside
#print axioms oddD4State_all_mobile_singletons

theorem odd_t31_h29_pure_mobile_clique
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : OddMaxColoring G)
