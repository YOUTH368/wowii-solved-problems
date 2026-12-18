    (hTwo : ∀ d, (oddD4FlipGraph G).Reachable c d → (oddD4Ties G d.1).card = 2) :
    let M := oddD4Mobile G c
    G.IsClique (M : Set V) ∧ 3 ≤ M.card ∧ M.card ≤ 4 ∧
      ∃ b, (∀ d, (oddD4FlipGraph G).Reachable c d →
        (oddD4State G c d b).card = 1 ∨ (oddD4State G c d b).card = 2) ∧
        (∀ u ∈ M, ∃ d, (oddD4FlipGraph G).Reachable c d ∧ oddD4State G c d b = {u}) := by
  classical
  let M := oddD4Mobile G c
  have hMC := odd_t31_h29_d4_mobile_card_le_four G hc hShape hn hh ht hF c hTwo
  obtain ⟨b,hLevels⟩ := oddD4State_inner_levels G c hF hh ht hTwo hMC
  have hSingle := oddD4State_all_mobile_singletons G c b hTwo hLevels
  have hN : M.Nonempty := by
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [hTwo c (Reachable.refl _)]; decide : 0 < (oddD4Ties G c.1).card)
    exact ⟨v,mem_oddD4Mobile.mpr ⟨c,Reachable.refl _,hv⟩⟩
  have hPairs (u : V) (hu : u ∈ M) : ∃ d, (oddD4FlipGraph G).Reachable c d ∧ oddD4State G c d b = {u} :=
    hSingle u hu
  let d (u : V) := if hu : u ∈ M then Classical.choose (hPairs u hu) else c
  have hd (u : V) (hu : u ∈ M) : (oddD4FlipGraph G).Reachable c (d u) ∧
      oddD4State G c (d u) b = {u} := by
    simpa only [d,dif_pos hu] using Classical.choose_spec (hPairs u hu)
  let R (u : V) := oddD4Ties G (d u).1
  have hSize (u : V) (hu : u ∈ M) : (R u).card = 2 := hTwo (d u) (hd u hu).1
  have hSub (u : V) (hu : u ∈ M) : R u ⊆ M :=
    fun _ hx => mem_oddD4Mobile.mpr ⟨d u,(hd u hu).1,hx⟩
  have hOutside (u : V) (hu : u ∈ M) (v : V) (hv : v ∈ R u) :
      v ∉ oddD4State G c (d u) b :=
    (Finset.disjoint_left.mp (oddD4State_singleton_ties_outside G c (d u) b
      (hd u hu).1 hLevels (by rw [(hd u hu).2,card_singleton]))) hv
  have hPair (u : V) (hu : u ∈ M) (v : V) (hv : v ∈ R u) :
      ∃ e, (oddD4FlipGraph G).Reachable c e ∧ oddD4State G c e b = {u,v} ∧
        oddD4Ties G e.1 = {u,v} := by
    have hvM := hSub u hu hv
    have hvN := hOutside u hu v hv
    have hvB : (d u).1 v ≠ b := fun he => hvN (mem_filter.mpr ⟨hvM,he⟩)
    let e : OddMaxColoring G :=
      ⟨Function.update (d u).1 v (!(d u).1 v),odd_tie_profile_flip_max G (d u).1 (d u).2 v
        (mem_oddD4Ties.mp hv).2⟩
    have hE := (hd u hu).1.trans (oddD4_flip_is_adj G (d u) v hv).reachable
    have hF' := oddD4State_flip G c (d u) e b (hd u hu).1 hv rfl
    rw [if_neg hvB,(hd u hu).2,pair_comm] at hF'
    have hne : u ≠ v := fun he => hvN ((hd u hu).2.symm ▸ (he ▸ mem_singleton_self u))
    have hT := oddD4State_pair_ties_eq G c e b hE hTwo hLevels (by rw [hF',card_pair hne])
    exact ⟨e,hE,hF',hT.trans hF'⟩
  have hSym (u : V) (hu : u ∈ M) (v : V) (hv : v ∈ M) (h : u ∈ R v) : v ∈ R u := by
    obtain ⟨e,hE,hS,_⟩ := hPair v hv u h
    have hne : v ≠ u := by
      intro he
      exact (hOutside v hv u h) ((hd v hv).2.symm ▸ (he ▸ mem_singleton_self v))
    exact oddD4State_insert_gives_tie G c (d u) e b (hd u hu).1 hE
      (by rw [(hd u hu).2]; simpa only [mem_singleton] using hne)
      (by rw [hS,(hd u hu).2])
  have hEdge (u : V) (hu : u ∈ M) (v : V) (hv : v ∈ R u) : G.Adj u v := by
    obtain ⟨e,_,_,hT⟩ := hPair u hu v hv
    have hCli := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF e
    rw [hT] at hCli
    apply hCli (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    intro he
    exact (hOutside u hu v hv) ((hd u hu).2.symm ▸ (he ▸ mem_singleton_self u))
  have hAngle (v : V) (_ : v ∈ M) (u : V) (hu : u ∈ R v) (w : V) (hw : w ∈ R v)
      (he : u ≠ w) : G.Adj u w :=
    odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF (d v) hu hw he
  have hCli := four_site_two_neighbor_clique G M R hMC hSize hSub hSym hEdge hAngle
  obtain ⟨u,hu⟩ := hN
  have hBig : 3 ≤ M.card := by
    have hsub : insert u (R u) ⊆ M := insert_subset hu (hSub u hu)
    have huN : u ∉ R u := fun ht => G.irrefl (hEdge u hu u ht)
    have h := card_le_card hsub
    rw [card_insert_of_notMem huN,hSize u hu] at h
    exact h
  exact ⟨hCli,hBig,hMC,b,hLevels,hSingle⟩

#print axioms odd_t31_h29_pure_mobile_clique

theorem oddD4_flip_preserves_tie (G : SimpleGraph V) (d e : OddMaxColoring G)
    {v : V} (hv : v ∈ oddD4Ties G d.1)
    (he : e.1 = Function.update d.1 v (!d.1 v)) : v ∈ oddD4Ties G e.1 := by
  obtain ⟨hD,hTie⟩ := mem_oddD4Ties.mp hv
  have hsum := flip_row_sum G d.1 v
  change rowCost G d.1 v + rowCost G (Function.update d.1 v (!d.1 v)) v = _ at hsum
  rw [rowCost_eq_card,rowCost_eq_card,←he] at hsum
  exact mem_oddD4Ties.mpr ⟨hD,by omega⟩

theorem oddD4_mobile_tied_at_some_singleton (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (hTwo : ∀ e, (oddD4FlipGraph G).Reachable c e → (oddD4Ties G e.1).card = 2)
    (hLevels : ∀ e, (oddD4FlipGraph G).Reachable c e →
      (oddD4State G c e b).card = 1 ∨ (oddD4State G c e b).card = 2) :
    ∀ v ∈ oddD4Mobile G c, ∃ d, (oddD4FlipGraph G).Reachable c d ∧
      (oddD4State G c d b).card = 1 ∧ v ∈ oddD4Ties G d.1 := by
  classical
  intro v hvM
  obtain ⟨d,hD,hv⟩ := mem_oddD4Mobile.mp hvM
  rcases hLevels d hD with h1|h2
  · exact ⟨d,hD,h1,hv⟩
  · have he := oddD4State_pair_ties_eq G c d b hD hTwo hLevels h2
    have hvS := he ▸ hv
    let e : OddMaxColoring G :=
      ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v (mem_oddD4Ties.mp hv).2⟩
    refine ⟨e,hD.trans (oddD4_flip_is_adj G d v hv).reachable,?_,oddD4_flip_preserves_tie G d e hv rfl⟩
    rw [oddD4State_flip G c d e b hD hv rfl,if_pos (mem_filter.mp hvS).2,
      card_erase_of_mem hvS,h2]

noncomputable def oddD4FixedNbr (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool) (v : V) : Finset V :=
  (cutNbrs G v \ oddD4Mobile G c).filter (fun x => c.1 x=b)

theorem oddD4State_singleton_cross_neighbors (G : SimpleGraph V) (c d : OddMaxColoring G)
    (b : Bool) (hD : (oddD4FlipGraph G).Reachable c d)
    (hCli : G.IsClique ((oddD4Mobile G c) : Set V)) {u v : V}
    (hS : oddD4State G c d b = {u}) (hv : v ∈ oddD4Mobile G c) (hne : v ≠ u) :
    crossNbrs G d.1 v = insert u (oddD4FixedNbr G c b v) := by
  classical
  have huS : u ∈ oddD4State G c d b := hS.symm ▸ mem_singleton_self _
  obtain ⟨huM,huB⟩ := mem_filter.mp huS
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
    · exact ⟨hCli hv huM hne,huB⟩
    · exact ⟨mem_cutNbrs.mp hx,(oddD4_flip_colors_constant_outside_mobile G hD hxM).trans hxb⟩

theorem odd_t31_h29_pure_mobile_triangle
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : OddMaxColoring G)
    (hTwo : ∀ d, (oddD4FlipGraph G).Reachable c d → (oddD4Ties G d.1).card = 2) :
    let M := oddD4Mobile G c
    G.IsClique (M : Set V) ∧ M.card = 3 ∧
      ∃ b, (∀ d, (oddD4FlipGraph G).Reachable c d →
        (oddD4State G c d b).card = 1 ∨ (oddD4State G c d b).card = 2) ∧
        (∀ u ∈ M, ∃ d, (oddD4FlipGraph G).Reachable c d ∧ oddD4State G c d b = {u}) ∧
        (∀ v ∈ M, (oddD4FixedNbr G c b v).card = 1 ∧
          (oddD4FixedNbr G c (!b) v).card = 1) := by
  classical
  let M := oddD4Mobile G c
  obtain ⟨hCli,h3,h4,b,hLevels,hSingles⟩ :=
    odd_t31_h29_pure_mobile_clique G hc hShape hn hh ht hF c hTwo
  change 3 ≤ M.card at h3
  change M.card ≤ 4 at h4
  have hFixed (v : V) (hv : v ∈ M) : (oddD4FixedNbr G c b v).card = 1 := by
    obtain ⟨d,hD,hS,hT⟩ := oddD4_mobile_tied_at_some_singleton G c b hTwo hLevels v hv
    obtain ⟨u,hu⟩ := card_eq_one.mp hS
    have hNe : v ≠ u := fun he =>
      (Finset.disjoint_left.mp (oddD4State_singleton_ties_outside G c d b hD hLevels hS))
        hT (hu.symm ▸ (he ▸ mem_singleton_self u))
    have huM : u ∈ M := oddD4State_sub G c d b (hu.symm ▸ mem_singleton_self _)
    have hNOT : u ∉ oddD4FixedNbr G c b v := fun h =>
      (mem_sdiff.mp (mem_filter.mp h).1).2 huM
    have hC := congrArg Finset.card (oddD4State_singleton_cross_neighbors G c d b hD hCli hu hv hNe)
    rw [card_insert_of_notMem hNOT] at hC
    obtain ⟨hDeg,hTie⟩ := mem_oddD4Ties.mp hT
    omega
  have hM3 : M.card = 3 := by
    by_contra hNot
    have hM4 : M.card = 4 := by omega
    obtain ⟨u,hu⟩ := card_pos.mp (by rw [hM4]; decide : 0 < M.card)
    obtain ⟨d,hD,hS⟩ := hSingles u hu
    have hs : M.erase u ⊆ oddD4Ties G d.1 := by
      intro v hv
      obtain ⟨hne,hvM⟩ := mem_erase.mp hv
      have hU : u ∉ oddD4FixedNbr G c b v := fun h =>
        (mem_sdiff.mp (mem_filter.mp h).1).2 hu
      have hC := congrArg Finset.card (oddD4State_singleton_cross_neighbors G c d b hD hCli hS hvM hne)
      rw [card_insert_of_notMem hU,hFixed v hvM] at hC
      obtain ⟨e,_,hvE⟩ := mem_oddD4Mobile.mp hvM
      have hDeg := (mem_oddD4Ties.mp hvE).1
      exact mem_oddD4Ties.mpr ⟨hDeg,by omega⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hu,hM4,hTwo d hD] at h
    omega
  refine ⟨hCli,hM3,b,hLevels,hSingles,fun v hv => ⟨hFixed v hv,?_⟩⟩
  obtain ⟨d,_,hvD⟩ := mem_oddD4Mobile.mp hv
  have hDeg := (mem_oddD4Ties.mp hvD).1
  have hInner : cutNbrs G v ∩ M = M.erase v := by
    ext w
    simp only [mem_inter,mem_erase,mem_cutNbrs]
    constructor
    · exact fun ⟨h,hw⟩ => ⟨h.ne.symm,hw⟩
    · exact fun ⟨he,hw⟩ => ⟨hCli hv hw he.symm,hw⟩
  have hSp := card_inter_add_card_sdiff (cutNbrs G v) M
  rw [hInner,card_erase_of_mem hv,hM3,hDeg] at hSp
  have hComp : oddD4FixedNbr G c (!b) v = (cutNbrs G v \ M) \ oddD4FixedNbr G c b v := by
    ext x
    simp only [oddD4FixedNbr,mem_filter,mem_sdiff]
    cases c.1 x <;> cases b <;> simp [M]
  have hFilter : oddD4FixedNbr G c b v ⊆ cutNbrs G v \ M := filter_subset _ _
  rw [hComp,card_sdiff_of_subset hFilter,hFixed v hv]
  omega

#print axioms oddD4_flip_preserves_tie
#print axioms oddD4_mobile_tied_at_some_singleton
#print axioms oddD4State_singleton_cross_neighbors
#print axioms odd_t31_h29_pure_mobile_triangle

noncomputable def oddD4EdgeInd (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact if G.Adj u v then 1 else 0

omit [Fintype V] in
theorem oddD4_pair_edge_count (G : SimpleGraph V) {u v : V} (hne : u ≠ v) :
    (oddEdgePairs G ({u,v} : Finset V)).card = oddD4EdgeInd G u v := by
  classical
  have hp := powersetCard_self ({u,v} : Finset V)
  rw [card_pair hne] at hp
  rw [oddEdgePairs,hp,oddD4EdgeInd]
  have he : G.IsClique (↑({u,v} : Finset V) : Set V) ↔ G.Adj u v := by
    simpa only [coe_insert,coe_singleton,isClique_pair] using
      (show (u ≠ v → G.Adj u v) ↔ G.Adj u v from ⟨fun h => h hne,fun h _ => h⟩)
  rw [filter_singleton]
  by_cases h : G.Adj u v
  · rw [if_pos (he.mpr h),if_pos h,card_singleton]
  · rw [if_neg (fun hh => h (he.mp hh)),if_neg h,card_empty]

private theorem oddD4_inter_pair_count (G : SimpleGraph V) (u a b : V) (hne : a ≠ b) :
    (cutNbrs G u ∩ ({a,b}:Finset V)).card = oddD4EdgeInd G u a + oddD4EdgeInd G u b := by
  classical
  unfold oddD4EdgeInd
  by_cases ha : G.Adj u a <;> by_cases hb : G.Adj u b
  · have he : cutNbrs G u ∩ ({a,b}:Finset V) = {a,b} := by
      ext x
      simp [mem_cutNbrs]
      rintro (rfl|rfl) <;> assumption
    rw [he,card_pair hne,if_pos ha,if_pos hb]
  · have he : cutNbrs G u ∩ ({a,b}:Finset V) = {a} := by
      ext x
      simp only [mem_inter,mem_cutNbrs,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · rfl
        · exact (hb h).elim
      · rintro rfl
        exact ⟨ha,Or.inl rfl⟩
    rw [he,card_singleton,if_pos ha,if_neg hb]
  · have he : cutNbrs G u ∩ ({a,b}:Finset V) = {b} := by
      ext x
      simp only [mem_inter,mem_cutNbrs,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · exact (ha h).elim
        · rfl
      · rintro rfl
        exact ⟨hb,Or.inr rfl⟩
    rw [he,card_singleton,if_neg ha,if_pos hb,zero_add]
  · have he : cutNbrs G u ∩ ({a,b}:Finset V) = ∅ := by
      ext x
      simp only [mem_inter,mem_cutNbrs,mem_insert,mem_singleton,notMem_empty,iff_false]
      rintro ⟨hx,rfl|rfl⟩
      · exact ha hx
      · exact hb hx
    rw [he,card_empty,if_neg ha,if_neg hb,zero_add]

theorem oddD4_chaindegree_count_formula (G : SimpleGraph V)
    {p u v a b : V} (huv : G.Adj u v) (hab : a ≠ b)
    (hD : Disjoint ({u,v}:Finset V) ({a,b}:Finset V))
    (hN : cutNbrs G p = ({u,v}:Finset V) ∪ {a,b}) :
    triangleCount G p = 1 + oddD4EdgeInd G a b +
      (oddD4EdgeInd G u a + oddD4EdgeInd G u b +
       (oddD4EdgeInd G v a + oddD4EdgeInd G v b)) := by
  classical
  rw [odd_triangleCount_eq_edgePairs,hN,odd_edgePairs_card_union G _ _ hD,
    oddD4_pair_edge_count G huv.ne,oddD4_pair_edge_count G hab,
    sum_insert (by simpa using huv.ne),sum_singleton,
    oddD4_inter_pair_count G u a b hab,oddD4_inter_pair_count G v a b hab]
  simp [oddD4EdgeInd,huv]

theorem oddD4_color_site_has_support
    (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (hCli : G.IsClique ((oddD4Mobile G c) : Set V))
    {v : V} (hv : v ∈ oddD4Mobile G c)
    (hLeft : (oddD4FixedNbr G c b v).card=1) (hRight : (oddD4FixedNbr G c (!b) v).card=1) :
    ∃ a z, a ∉ oddD4Mobile G c ∧ z ∉ oddD4Mobile G c ∧ c.1 a=b ∧ c.1 z=(!b) ∧
      G.Adj v a ∧ G.Adj v z ∧
      cutNbrs G v = ((oddD4Mobile G c).erase v) ∪ {a,z} := by
  classical
  obtain ⟨a,ha⟩ := card_eq_one.mp hLeft
  obtain ⟨z,hz⟩ := card_eq_one.mp hRight
  have ham : a ∈ oddD4FixedNbr G c b v := ha.symm ▸ mem_singleton_self a
  have hzm : z ∈ oddD4FixedNbr G c (!b) v := hz.symm ▸ mem_singleton_self z
  obtain ⟨ham',haC⟩ := mem_filter.mp ham
  obtain ⟨hzm',hzC⟩ := mem_filter.mp hzm
  obtain ⟨hNa,haM⟩ := mem_sdiff.mp ham'
  obtain ⟨hNz,hzM⟩ := mem_sdiff.mp hzm'
  refine ⟨a,z,haM,hzM,haC,hzC,mem_cutNbrs.mp hNa,mem_cutNbrs.mp hNz,?_⟩
  ext u
  rw [mem_union]
  constructor
  · intro h
    by_cases hM : u ∈ oddD4Mobile G c
    · exact Or.inl (mem_erase.mpr ⟨(mem_cutNbrs.mp h).ne.symm,hM⟩)
    · apply Or.inr
      by_cases he : c.1 u=b
      · have hm : u ∈ oddD4FixedNbr G c b v := mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,hM⟩,he⟩
        rw [ha] at hm
        exact mem_insert.mpr (Or.inl (mem_singleton.mp hm))
      · have he' : c.1 u=(!b) := by cases b <;> cases hc : c.1 u <;> simp_all
        have hm : u ∈ oddD4FixedNbr G c (!b) v := mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,hM⟩,he'⟩
        rw [hz] at hm
        exact mem_insert.mpr (Or.inr hm)
  · rintro (hm|hm)
    · exact mem_cutNbrs.mpr (hCli hv (mem_erase.mp hm).2 (mem_erase.mp hm).1.symm)
    · rcases mem_insert.mp hm with rfl|he
      · exact hNa
      · rwa [mem_singleton.mp he]

#print axioms oddD4_pair_edge_count
#print axioms oddD4_chaindegree_count_formula
#print axioms oddD4_color_site_has_support

private def oddD4ThreeClass (f : Fin 3 → V) (i : Fin 3) : Fin 3 :=
  if f i = f 0 then 0 else if f i = f 1 then 1 else 2

omit [Fintype V] in
private theorem oddD4ThreeClass_eq_iff (f : Fin 3 → V) (i j : Fin 3) :
    oddD4ThreeClass f i = oddD4ThreeClass f j ↔ f i = f j := by
  unfold oddD4ThreeClass
  by_cases hi : f i = f 0 <;> by_cases hj : f j = f 0 <;>
    by_cases h1 : f i = f 1 <;> by_cases h2 : f j = f 1 <;> simp_all
  all_goals fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

private def oddD4TriangleProfile (P Q : Fin 3 → Fin 3) (E : Fin 3 → Bool)
    (i : Fin 3) : Nat :=
  1 + (E i).toNat +
    ∑ j ∈ (univ : Finset (Fin 3)).erase i,
      ((if P j = P i then 1 else 0) + (if Q j = Q i then 1 else 0))

private def oddD4PatternRep (p : Fin 5) (i : Fin 3) : Fin 3 :=
  if i=0 then 0 else if i=1 then (if p=1 ∨ p=4 then 0 else 1)
  else if p=2 ∨ p=4 then 0 else if p=3 then 1 else 2

omit [Fintype V] in
private theorem oddD4ThreeClass_rep (f : Fin 3 → V) :
    ∃ p : Fin 5, oddD4ThreeClass f = oddD4PatternRep p := by
  by_cases h01 : f 0=f 1 <;> by_cases h02 : f 0=f 2 <;> by_cases h12 : f 1=f 2
  all_goals try solve | exfalso; grind
  · refine ⟨4,?_⟩; funext i; fin_cases i <;> simp_all [oddD4ThreeClass,oddD4PatternRep,eq_comm]
  · refine ⟨1,?_⟩; funext i; fin_cases i <;> simp_all [oddD4ThreeClass,oddD4PatternRep,eq_comm]
  · refine ⟨2,?_⟩; funext i; fin_cases i <;> simp_all [oddD4ThreeClass,oddD4PatternRep,eq_comm]
  · refine ⟨3,?_⟩; funext i; fin_cases i <;> simp_all [oddD4ThreeClass,oddD4PatternRep,eq_comm]
  · refine ⟨0,?_⟩
    funext i
    fin_cases i <;> simp_all [oddD4ThreeClass,oddD4PatternRep,eq_comm]
    grind

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem oddD4Triangle_profile_path :
    ∀ (pRep qRep : Fin 5) (E : Fin 3 → Bool),
      let P := oddD4PatternRep pRep
      let Q := oddD4PatternRep qRep
      
      (∀ i j, P i = P j → Q i = Q j → E i = E j) →
      (∀ i, 2 ≤ oddD4TriangleProfile P Q E i) →
      (∀ i j, i ≠ j → oddD4TriangleProfile P Q E i ≠ oddD4TriangleProfile P Q E j) →
      (∃ p t r : Fin 3, p ≠ t ∧ p ≠ r ∧ t ≠ r ∧
        P p = P t ∧ P r ≠ P t ∧ Q t = Q r ∧ Q p ≠ Q t) ∧
      (∀ i, oddD4TriangleProfile P Q E i ≤ 4) ∧
      (∃ i, oddD4TriangleProfile P Q E i = 2) ∧
      (∃ i, oddD4TriangleProfile P Q E i = 3) := by
  decide +kernel

#print axioms oddD4Triangle_profile_path

theorem oddD4_triangle_support_path_model (G : SimpleGraph V) (M : Finset V)
    (m x y : Fin 3 → V) (hM : univ.image m=M) (hm : Function.Injective m)
    (hClique : G.IsClique (M : Set V))
    (hx : ∀ i, x i ∉ M) (hy : ∀ i, y i ∉ M) (hxy : ∀ i j, x i ≠ y j)
    (hRow : ∀ i, cutNbrs G (m i) = (M.erase (m i)) ∪ {x i,y i})
    (hRank : ∀ u ∈ M, 2 ≤ triangleCount G u) (hInj : Set.InjOn (triangleCount G) (M : Set V)) :
    (∃ p t r : Fin 3, p ≠ t ∧ p ≠ r ∧ t ≠ r ∧
      x p = x t ∧ x r ≠ x t ∧ y t = y r ∧ y p ≠ y t) ∧
    (∀ u ∈ M, triangleCount G u ≤ 4) ∧
    (∃ u ∈ M, triangleCount G u = 2) ∧ ∃ u ∈ M, triangleCount G u = 3 := by
  classical
  let P := oddD4ThreeClass x
  let Q := oddD4ThreeClass y
  let E (i : Fin 3) := decide (G.Adj (x i) (y i))
  have hMi (i : Fin 3) : m i ∈ M := hM ▸ mem_image_of_mem m (mem_univ _)
  have hP (i j : Fin 3) : P i=P j ↔ x i=x j := oddD4ThreeClass_eq_iff x i j
  have hQ (i j : Fin 3) : Q i=Q j ↔ y i=y j := oddD4ThreeClass_eq_iff y i j
  have hAdjX (j i : Fin 3) : G.Adj (m j) (x i) ↔ x j=x i := by
    rw [←mem_cutNbrs,hRow,mem_union,mem_insert,mem_singleton]
    exact ⟨fun h => h.elim (fun h' => ((hx i) ((mem_erase.mp h').2)).elim)
      (fun h' => h'.elim Eq.symm (fun he => (hxy i j he).elim)),fun h => Or.inr (Or.inl h.symm)⟩
  have hAdjY (j i : Fin 3) : G.Adj (m j) (y i) ↔ y j=y i := by
    rw [←mem_cutNbrs,hRow,mem_union,mem_insert,mem_singleton]
    exact ⟨fun h => h.elim (fun h' => ((hy i) ((mem_erase.mp h').2)).elim)
      (fun h' => h'.elim (fun he => (hxy j i he.symm).elim) Eq.symm),fun h => Or.inr (Or.inr h.symm)⟩
  have hCX (j i : Fin 3) : oddD4EdgeInd G (m j) (x i) = if P j=P i then 1 else 0 := by
    unfold oddD4EdgeInd
    by_cases he : x j=x i
    · rw [if_pos ((hAdjX j i).mpr he),if_pos ((hP j i).mpr he)]
    · rw [if_neg (fun h => he ((hAdjX j i).mp h)),if_neg (fun h => he ((hP j i).mp h))]
  have hCY (j i : Fin 3) : oddD4EdgeInd G (m j) (y i) = if Q j=Q i then 1 else 0 := by
    unfold oddD4EdgeInd
    by_cases he : y j=y i
    · rw [if_pos ((hAdjY j i).mpr he),if_pos ((hQ j i).mpr he)]
    · rw [if_neg (fun h => he ((hAdjY j i).mp h)),if_neg (fun h => he ((hQ j i).mp h))]
  have hE (i : Fin 3) : oddD4EdgeInd G (x i) (y i) = (E i).toNat := by
    unfold oddD4EdgeInd E
    by_cases he : G.Adj (x i) (y i) <;> simp [he]
  have heq (i j k : Fin 3) (hjk : j ≠ k)
      (he : (univ : Finset (Fin 3)).erase i = {j,k}) :
      triangleCount G (m i) = oddD4TriangleProfile P Q E i := by
    have hErase : M.erase (m i) = {m j,m k} := by
      rw [←hM,←image_erase hm,he,image_insert,image_singleton]
    have hSub : ({m j,m k} : Finset V) ⊆ M := insert_subset (hMi _) (singleton_subset_iff.mpr (hMi _))
    have hDis : Disjoint ({m j,m k} : Finset V) ({x i,y i} : Finset V) := by
      apply Finset.disjoint_left.mpr
      intro v hv hr
      rcases mem_insert.mp hr with rfl|heq
      · exact hx i (hSub hv)
      · exact hy i (mem_singleton.mp heq ▸ hSub hv)
    rw [oddD4_chaindegree_count_formula G (hClique (hMi _) (hMi _) (fun h => hjk (hm h)))
      (hxy i i) hDis ((hRow i).trans (by rw [hErase])), hE, hCX, hCY, hCX, hCY]
    unfold oddD4TriangleProfile
    rw [he,sum_insert (by simpa using hjk),sum_singleton]
  have hForm (i : Fin 3) : triangleCount G (m i) = oddD4TriangleProfile P Q E i := by
    fin_cases i
    · exact heq 0 1 2 (by decide) (by decide)
    · exact heq 1 0 2 (by decide) (by decide)
    · exact heq 2 0 1 (by decide) (by decide)
  have hEconst (i j : Fin 3) (hp : P i=P j) (hq : Q i=Q j) : E i=E j := by
    unfold E
    rw [(hP i j).mp hp,(hQ i j).mp hq]
  have hTlow (i : Fin 3) : 2 ≤ oddD4TriangleProfile P Q E i := (hForm i) ▸ (hRank _ (hMi i))
  have hTI (i j : Fin 3) (hne : i ≠ j) :
      oddD4TriangleProfile P Q E i ≠ oddD4TriangleProfile P Q E j := by
    intro he
    exact hne (hm (hInj (hMi i) (hMi j) ((hForm i).trans (he.trans (hForm j).symm))))
  obtain ⟨pRep,hpRep⟩ := oddD4ThreeClass_rep x
  obtain ⟨qRep,hqRep⟩ := oddD4ThreeClass_rep y
  change P = oddD4PatternRep pRep at hpRep
  change Q = oddD4PatternRep qRep at hqRep
  have hPath := oddD4Triangle_profile_path pRep qRep E
  rw [←hpRep,←hqRep] at hPath
  obtain ⟨⟨p,t,r,hpt,hpr,htr,hPx,hPnx,hQx,hQnx⟩,hU,⟨j,hJ⟩,⟨k,hK⟩⟩ :=
    hPath hEconst hTlow hTI
  refine ⟨⟨p,t,r,hpt,hpr,htr,(hP p t).mp hPx,fun h => hPnx ((hP r t).mpr h),
      (hQ t r).mp hQx,fun h => hQnx ((hQ p t).mpr h)⟩,?_,
    ⟨m j,hMi _,(hForm j).trans hJ⟩,⟨m k,hMi _,(hForm k).trans hK⟩⟩
  intro u hu
  rw [←hM] at hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact (hForm i).trans_le (hU i)

#print axioms oddD4_triangle_support_path_model

theorem oddD4State_compl (G : SimpleGraph V) (c d : OddMaxColoring G) (b : Bool) :
    oddD4State G c d (!b) = oddD4Mobile G c \ oddD4State G c d b := by
  ext x
  simp only [mem_sdiff,oddD4State,mem_filter]
  cases d.1 x <;> cases b <;> simp

theorem oddD4_highSide_fixed_union (G : SimpleGraph V) (c d : OddMaxColoring G)
    (b : Bool) (hD : (oddD4FlipGraph G).Reachable c d) :
    highSide G d.1 b = (highSide G c.1 b \ oddD4Mobile G c) ∪ oddD4State G c d b := by
  have hHigh (v : V) (hv : v ∈ oddD4Mobile G c) : v ∈ highVertices G := by
    obtain ⟨e,_,ht⟩ := mem_oddD4Mobile.mp hv
    exact mem_highVertices.mpr (by rw [(mem_oddD4Ties.mp ht).1]; decide)
  ext x
  rw [mem_union,mem_sdiff,oddD4State,mem_filter,highSide_mem,highSide_mem]
  constructor
  · rintro ⟨hH,hb⟩
    by_cases hM : x ∈ oddD4Mobile G c
    · exact Or.inr ⟨hM,hb⟩
    · exact Or.inl ⟨⟨hH,(oddD4_flip_colors_constant_outside_mobile G hD hM).symm.trans hb⟩,hM⟩
  · rintro (⟨⟨hH,hb⟩,hN⟩ | ⟨hM,hb⟩)
    · exact ⟨hH,(oddD4_flip_colors_constant_outside_mobile G hD hN).trans hb⟩
    · exact ⟨hHigh x hM,hb⟩

theorem oddD4State_all_triangle_pairs (G : SimpleGraph V) (c : OddMaxColoring G) (b : Bool)
    (hTwo : ∀ d, (oddD4FlipGraph G).Reachable c d → (oddD4Ties G d.1).card = 2)
    (hLevels : ∀ d, (oddD4FlipGraph G).Reachable c d →
      (oddD4State G c d b).card = 1 ∨ (oddD4State G c d b).card = 2)
    (hM3 : (oddD4Mobile G c).card = 3) :
    ∀ u ∈ oddD4Mobile G c, ∀ v ∈ oddD4Mobile G c, u ≠ v →
      ∃ d, (oddD4FlipGraph G).Reachable c d ∧ oddD4State G c d b = {u,v} := by
  classical
  intro u hu v hv huv
  obtain ⟨d,hD,hS⟩ := oddD4State_all_mobile_singletons G c b hTwo hLevels u hu
  have hOut := oddD4State_singleton_ties_outside G c d b hD hLevels (by rw [hS,card_singleton])
  have hT : oddD4Ties G d.1 = (oddD4Mobile G c).erase u := by
    apply eq_of_subset_of_card_le _ (by rw [card_erase_of_mem hu,hM3,hTwo d hD])
    intro w hw
    refine mem_erase.mpr ⟨?_,mem_oddD4Mobile.mpr ⟨d,hD,hw⟩⟩
    intro he
    subst w
    exact Finset.disjoint_left.mp hOut hw (hS.symm ▸ mem_singleton_self _)
  have hvT : v ∈ oddD4Ties G d.1 := hT.symm ▸ mem_erase.mpr ⟨huv.symm,hv⟩
  have hvB : d.1 v ≠ b := fun he => Finset.disjoint_left.mp hOut hvT (mem_filter.mpr ⟨hv,he⟩)
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 v (!d.1 v),odd_tie_profile_flip_max G d.1 d.2 v (mem_oddD4Ties.mp hvT).2⟩
  refine ⟨e,hD.trans (oddD4_flip_is_adj G d v hvT).reachable,?_⟩
  rw [oddD4State_flip G c d e b hD hvT rfl,if_neg hvB,hS,pair_comm]

theorem oddD4_fixed_color_card_thirteen (G : SimpleGraph V) (c d e : OddMaxColoring G) (b : Bool)
    (hF : Fails G) (hh : (highVertices G).card=29) (ht : (countSet G).card=31)
    (hD : (oddD4FlipGraph G).Reachable c d) (hE : (oddD4FlipGraph G).Reachable c e)
    (h1 : (oddD4State G c d b).card=1) (h2 : (oddD4State G c e b).card=2) :
    (highSide G c.1 b \ oddD4Mobile G c).card=13 := by
  have hdS := oddD4State_card_add_fixed G c d b hD
  have heS := oddD4State_card_add_fixed G c e b hE
  rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 b with ⟨a,_⟩|⟨a,_⟩ <;>
