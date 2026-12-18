private theorem odd_single_d4_clean_large_support_profile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (v : V) (hSmall : oddEffectiveFragile G c (!q) = ∅)
    (hLarge : oddEffectiveFragile G c q = {v}) (hv4 : (cutNbrs G v).card=4)
    (hAfter : oddEffectiveFragile G (Function.update c v (!c v)) (!q) = {v})
    (s t l : Fin 3 → V) (hs : Function.Injective s) (htj : Function.Injective t)
    (hl : Function.Injective l) (hsA : ∀ i, s i ∈ highSide G c q)
    (htB : ∀ i, t i ∈ highSide G c (!q)) (hL : ∀ i, cutNbrs G (l i) = {s i,t i}) :
    let K := cutNbrs G v ∩ highSide G c (!q)
    K.card=2 ∧
    (∀ i, ¬G.Adj v (s i) → triangleCount G (s i)=2 ∧ K ⊆ cutNbrs G (s i)) ∧
    (∀ w∈highSide G c (!q) \ K, ∀ i j : Fin 3, i≠j →
       G.Adj w (s i) → ¬G.Adj w (s j)) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let d := Function.update c v (!c v)
  let K := cutNbrs G v ∩ B
  change K.card=2 ∧ _ ∧ _
  have hvF : v ∈ oddEffectiveFragile G c q := hLarge.symm ▸ mem_singleton_self _
  obtain ⟨hvA,hvOut2⟩ := mem_filter.mp hvF
  have hvTie := (odd_degree_four_fragile_avoids_pendant_and_split_lows G c hMax q hvF hv4).1
  have hvH := (highSide_mem.mp hvA).1
  have hNbr := odd_order33_t31_h29_high_tie_all_neighbors_high G hc hShape hn hh ht hF
    c hMax q hA hvH hvTie
  have hAB : Disjoint A B := highSides_disjoint G c q
  have hABH : A ∪ B = highVertices G := highSides_union G c q
  have hvNB : v ∉ B := fun hvB => Finset.disjoint_left.mp hAB hvA hvB
  have hB : B.card = 14 := by
    have h := highSide_card_add G c q
    change A.card + B.card = _ at h
    dsimp [A] at h
    omega
  have hAs : A.card+1=((countSet G).card+1)/2 := by
    dsimp [A]
    omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hBO : CanOmit G B := highSide_omit G c hMax (!q)
  have hAO : CanOmit G A := highSide_omit G c hMax q
  have hKOut : K = cutNbrs G v \ A := by
    ext w
    rw [mem_inter,mem_sdiff]
    constructor
    · exact fun ⟨hN,hB⟩=>⟨hN,fun hA=>Finset.disjoint_left.mp hAB hA hB⟩
    · rintro ⟨hN,hNot⟩
      exact ⟨hN,(mem_union.mp (hABH.symm ▸ hNbr hN)).resolve_left hNot⟩
  have hK : K.card=2 := hKOut.symm ▸ hvOut2
  have hOne (w : V) (hw : w∈A) (hne : w≠v) : 3 ≤ (cutNbrs G w \ A).card := by
    obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := hAO w hw
    have h2 : 1<(cutNbrs G w \ A).card :=
      one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
        b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩,hab⟩
    by_contra h
    change ¬ 3 ≤ (cutNbrs G w \ highSide G c q).card at h
    change 1 < (cutNbrs G w \ highSide G c q).card at h2
    exact hne (mem_singleton.mp (hLarge ▸
      (mem_filter.mpr ⟨hw,by omega⟩ : w ∈ oddEffectiveFragile G c q)))
  have hReg : ∀ b∈B\K, ∀ w∈A, G.Adj w b → 3 ≤ (cutNbrs G w\A).card := by
    intro b hb w hw hwb
    apply hOne w hw
    intro e
    subst w
    exact (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨mem_cutNbrs.mpr hwb,(mem_sdiff.mp hb).1⟩)
  have hST (i j : Fin 3) : s i ≠ t j := fun e =>
    Finset.disjoint_left.mp hAB (e ▸ hsA i) (htB j)
  have hLow (i : Fin 3) : l i∈lowTwo G := by
    rw [mem_lowTwo,hL i,card_pair (hST i i)]
  have hlH (i : Fin 3) : l i∉highVertices G := by
    rw [mem_highVertices,mem_lowTwo.mp (hLow i)]
    decide
  have hlA (i : Fin 3) : l i ∉ A := fun h=>hlH i (highSide_mem.mp h).1
  have hlB (i : Fin 3) : l i ∉ B := fun h=>hlH i (highSide_mem.mp h).1
  obtain ⟨hIso,hCommon⟩ := odd_split_supports_regular_small_restrictions G A B K hAB
    hAO hF hAs s t l hs htj hl hsA htB hlA hlB hL hReg
  have hdMax := odd_transport_flip_maximum G c hMax v hvTie
  have hSide : highSide G d (!q) = insert v B := odd_transport_flip_to_small G c q hvA
  have hBO' := highSide_omit G d hdMax (!q)
  rw [hSide] at hBO'
  have hNoBlock (b : V) (hb : b∈B) (h3 : (cutNbrs G b\B).card=3) (hbv : G.Adj b v) : False := by
    have hSub : cutNbrs G b \ highSide G d (!q) = ((cutNbrs G b) \ B).erase v := by
      ext w
      simp only [hSide,mem_sdiff,mem_insert,mem_erase,not_or]
      tauto
    have hRow : (cutNbrs G b \ highSide G d (!q)).card=2 := by
      rw [hSub,card_erase_of_mem (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbv,hvNB⟩),h3]
    have hFrag : b ∈ oddEffectiveFragile G d (!q) :=
      mem_filter.mpr ⟨hSide.symm ▸ mem_insert_of_mem hb,hRow⟩
    exact hbv.ne (mem_singleton.mp (hAfter ▸ hFrag))
  have hNo2 (b : V) (hb : b∈B) (h : (cutNbrs G b\B).card=2) : False := by
    have hFrag : b ∈ oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hb,h⟩
    simp [hSmall] at hFrag
  refine ⟨hK,?_,hCommon⟩
  intro i hi
  have hsNoA : cutNbrs G (s i) ∩ A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwN,hwA⟩ := mem_inter.mp hw
    have his : v ≠ s i := by
      intro e
      have hlx : l i ∈ cutNbrs G v := mem_cutNbrs.mpr (by rw [e]; exact
        (mem_cutNbrs.mp (by simp [hL i])).symm)
      exact hlH i (hNbr hlx)
    have hsiNB : s i∉B := fun h => Finset.disjoint_left.mp hAB (hsA i) h
    have hsL : G.Adj (s i) (l i) := (mem_cutNbrs.mp (by simp [hL i])).symm
    have hvKeep : 1<((cutNbrs G v\B)\({v,s i}:Finset V)).card := by
      obtain ⟨a,b,ha,hb,hab,hva,hvb⟩ := hBO' v (mem_insert_self _ _)
      have hGet (z : V) (hz : z∉insert v B) (hvz : G.Adj v z) :
          z∈(cutNbrs G v\B)\({v,s i}:Finset V) := by
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvz,fun g=>hz (mem_insert_of_mem g)⟩,?_⟩
        rw [mem_insert,mem_singleton]
        exact fun h => h.elim (fun e=>hz (e.symm ▸ mem_insert_self _ _)) (fun e=>hi (e ▸ hvz))
      exact one_lt_card.mpr ⟨a,hGet a ha hva,b,hGet b hb hvb,hab⟩
    have hsKeep : 1<((cutNbrs G (s i)\B)\({v,s i}:Finset V)).card := by
      have hLNE : l i≠v := fun e=>hlA i (e.symm ▸ hvA)
      have hWNE : w≠v := fun e=>hi (e ▸ (mem_cutNbrs.mp hwN).symm)
      refine one_lt_card.mpr ⟨l i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr hsL,hlB i⟩,?_⟩,
        w,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwN,fun z=>Finset.disjoint_left.mp hAB hwA z⟩,?_⟩,
        fun e=>hlA i (e.symm ▸ hwA)⟩
      · simp [hLNE,hsL.ne.symm]
      · simp [hWNE,(mem_cutNbrs.mp hwN).ne.symm]
    have hNew : ∀ a∈({v,s i}:Finset V), 1<((cutNbrs G a\B)\({v,s i}:Finset V)).card := by
      intro a ha
      rw [mem_insert,mem_singleton] at ha
      exact ha.elim (fun e=>e.symm ▸ hvKeep) (fun e=>e.symm ▸ hsKeep)
    obtain ⟨b,hb,hRow,hbv,_⟩ := odd_eligible_pair_requires_original_three G B hBO hBs hF
      hvNB hsiNB his hNew (fun b hb h2 => (hNo2 b hb h2).elim)
    exact hNoBlock b hb hRow hbv
  obtain ⟨_,hBudget⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c q s t l hs htj hl hsA htB hL
  let L := cutNbrs G (s i) \ highVertices G
  have hCover : cutNbrs G (s i) ⊆ (A∪B)∪L := by
    intro w hw
    by_cases h : w∈highVertices G
    · exact mem_union_left _ (hABH.symm ▸ h)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,h⟩)
  have hHi := odd_support_sparse_triangle_cap G A B K L (s i) hAB hCover
    (hBudget (s i) (highSide_mem.mp (hsA i)).1) (by simp [hsNoA])
    (fun b hb hba a ha => hIso i b a hb ha hba.symm)
    (fun _ _ _ z hz => by rw [hsNoA] at hz; simp at hz)
  rw [hsNoA,sum_empty,add_zero] at hHi
  let W := cutNbrs G (s i) ∩ K
  change triangleCount G (s i) ≤ (oddEdgePairs G W).card + 1 at hHi
  have hWLe := (card_le_card (inter_subset_right : W⊆K)).trans_eq hK
  change W.card ≤ 2 at hWLe
  have hWe := odd_edgePairs_card_le_choose G W
  have hWE2 : W.card.choose 2 ≤ 1 := by
    exact (Nat.choose_le_choose 2 hWLe).trans (by decide)
  obtain ⟨_,hCounts,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hLo := hCounts (s i) (highSide_mem.mp (hsA i)).1
  have hW2 : W.card = 2 := by
    by_contra h
    have hW0 : W.card.choose 2 = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]
    omega
  refine ⟨by omega,?_⟩
  have hWk : W = K := eq_of_subset_of_card_le inter_subset_right (by rw [hW2,hK])
  intro z hz
  change z ∈ K at hz
  exact (mem_inter.mp (hWk.symm ▸ hz)).1


/-- A lone degree-four fragile cannot be the only effective fragile on
both maximum cuts obtained by flipping it. Thus a residual profile with
exactly one large degree-four fragile and no ordinary fragiles has to produce
an additional effective fragile after this actual maximal-cut flip. -/
theorem odd_order33_t31_h29_clean_single_D4_flip_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (v : V) (hv4 : (cutNbrs G v).card=4)
    (hSmall : oddEffectiveFragile G c (!q)=∅)
    (hLarge : oddEffectiveFragile G c q={v})
    (hAfterSmall : oddEffectiveFragile G (Function.update c v (!c v)) q=∅)
    (hAfterLarge : oddEffectiveFragile G (Function.update c v (!c v)) (!q)={v}) :
    False := by
  classical
  let d := Function.update c v (!c v)
  let A := highSide G c q
  let B := highSide G c (!q)
  let K := cutNbrs G v ∩ B
  have hvF : v ∈ oddEffectiveFragile G c q := hLarge.symm ▸ mem_singleton_self _
  obtain ⟨hvA,hvOut⟩ := mem_filter.mp hvF
  have hvH := (highSide_mem.mp hvA).1
  have hvTie := (odd_degree_four_fragile_avoids_pendant_and_split_lows G c hMax q hvF hv4).1
  have hNbr := odd_order33_t31_h29_high_tie_all_neighbors_high G hc hShape hn hh ht hF
    c hMax q hA hvH hvTie
  obtain ⟨hd,hd15,_,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF c hMax q hA hvF hv4
  obtain ⟨s,t,l,hl,hIm,hs,htj,hsA,htB,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  have hSA (i : Fin 3) : G.Adj (s i) (l i) := (mem_cutNbrs.mp (by simp [hL i])).symm
  have hTA (i : Fin 3) : G.Adj (t i) (l i) := (mem_cutNbrs.mp (by simp [hL i])).symm
  have hlLow (i : Fin 3) : l i∈lowTwo G := hIm ▸ mem_image_of_mem l (mem_univ i)
  have hNoLow (i : Fin 3) : l i∉cutNbrs G v := by
    intro h
    have hl2 := mem_lowTwo.mp (hlLow i)
    have hl3 := mem_highVertices.mp (hNbr h)
    omega
  have hvS (i : Fin 3) : s i ≠ v := fun e=>hNoLow i (mem_cutNbrs.mpr (e ▸ hSA i))
  have hvT (i : Fin 3) : t i ≠ v := fun e=>hNoLow i (mem_cutNbrs.mpr (e ▸ hTA i))
  have hsD (i : Fin 3) : s i∈highSide G d (!(!q)) := by
    obtain ⟨hH,hcS⟩ := highSide_mem.mp (hsA i)
    exact highSide_mem.mpr ⟨hH,by simp [d,hvS i,hcS]⟩
  have htD (i : Fin 3) : t i∈highSide G d (!q) := by
    obtain ⟨hH,hcT⟩ := highSide_mem.mp (htB i)
    exact highSide_mem.mpr ⟨hH,by simp [d,hvT i,hcT]⟩
  have hInv : Function.update d v (!d v) = c := by
    funext w
    by_cases hw : w=v
    · subst w
      simp [d]
    · simp [d,hw]
  have hSmallD : oddEffectiveFragile G d (!(!q))=∅ := by
    simpa only [Bool.not_not] using hAfterSmall
  have hAfterD : oddEffectiveFragile G (Function.update d v (!d v)) (!(!q))={v} := by
    rw [hInv,Bool.not_not]
    exact hLarge
  obtain ⟨_,hNear,_⟩ := odd_single_d4_clean_large_support_profile G hc hShape hn hh ht hF
    c hMax q hA v hSmall hLarge hv4 hAfterLarge s t l hs htj hl hsA htB hL
  obtain ⟨_,hNearD,hNoCommonD⟩ := odd_single_d4_clean_large_support_profile G hc hShape hn hh ht hF
    d hd (!q) hd15 v hSmallD hAfterLarge hv4 hAfterD t s l htj hs hl htD hsD
      (fun i=> (hL i).trans (pair_comm _ _))
  have hA2 : (cutNbrs G v ∩ A).card=2 := by
    have h := card_sdiff_add_card_inter (cutNbrs G v) A
    change (cutNbrs G v \ A).card=2 at hvOut
    omega
  have hSomeS : ∃ i : Fin 3, ¬G.Adj v (s i) := by
    by_contra h
    push Not at h
    have hSub : univ.image s ⊆ cutNbrs G v ∩ A := by
      rintro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr (h i),hsA i⟩
    have hCt := card_le_card hSub
    rw [card_image_of_injective _ hs,card_univ,Fintype.card_fin,hA2] at hCt
    omega
  obtain ⟨i,hi⟩ := hSomeS
  have hAdjS : K ⊆ cutNbrs G (s i) := (hNear i hi).2
  let T := (univ : Finset (Fin 3)).filter (fun j=>G.Adj v (t j))
  let N := (univ : Finset (Fin 3)).filter (fun j=>¬G.Adj v (t j))
  have hN : N.card≤1 := by
    apply card_le_one.mpr
    intro j hj k hk
    have hTauJ := (hNearD j (mem_filter.mp hj).2).1
    have hTauK := (hNearD k (mem_filter.mp hk).2).1
    obtain ⟨_,_,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
    exact htj (hInj (highSide_mem.mp (htB j)).1 (highSide_mem.mp (htB k)).1
      (hTauJ.trans hTauK.symm))
  have hSum := card_filter_add_card_filter_not (s:=(univ:Finset (Fin 3)))
    (p:=fun j=>G.Adj v (t j))
  change T.card + N.card = (univ:Finset (Fin 3)).card at hSum
  rw [card_univ,Fintype.card_fin] at hSum
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (by omega : 1<T.card)
  have hMv (r : Fin 3) (hr : r∈T) : G.Adj (s i) (t r) :=
    mem_cutNbrs.mp (hAdjS (mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_filter.mp hr).2,htB r⟩))
  have hComp : s i ∈ highSide G d (!(!q)) \ (cutNbrs G v ∩ highSide G d (!(!q))) :=
    mem_sdiff.mpr ⟨hsD i,fun h=>hi (mem_cutNbrs.mp (mem_inter.mp h).1)⟩
  exact hNoCommonD (s i) hComp j k hjk (hMv j hj) (hMv k hk)

#print axioms odd_order33_t31_h29_clean_single_D4_flip_impossible

theorem odd_order33_t31_h29_clean_single_D4_creates_extra_fragile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (v : V) (hv4 : (cutNbrs G v).card=4)
    (hSmall : oddEffectiveFragile G c (!q)=∅)
    (hLarge : oddEffectiveFragile G c q={v}) :
    let d := Function.update c v (!c v)
    ∃ w ∈ oddEffectiveFragile G d (!q), w≠v ∧
      ((cutNbrs G w).card=3 ∨ (cutNbrs G w).card=4) := by
  let d := Function.update c v (!c v)
  change ∃ w ∈ oddEffectiveFragile G d (!q), w≠v ∧
    ((cutNbrs G w).card=3 ∨ (cutNbrs G w).card=4)
  have hvF : v ∈ oddEffectiveFragile G c q := hLarge.symm ▸ mem_singleton_self _
  have hvA := (mem_filter.mp hvF).1
  have hvH := (highSide_mem.mp hvA).1
  have hvC := (highSide_mem.mp hvA).2
  obtain ⟨hd,_,hEq,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF c hMax q hA hvF hv4
  have hvF' : v ∈ oddEffectiveFragile G d (!q) :=
    (mem_filter.mp (hEq.symm ▸ mem_insert_self _ _)).1
  have hSide : highSide G d q = (highSide G c q).erase v := by
    ext w
    rw [highSide_mem,mem_erase,highSide_mem]
    by_cases h : w=v
    · subst w
      cases q <;> simp [d,hvH,hvC]
    · simp [d,h]
  have hAfterSmall : oddEffectiveFragile G d q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hWS,hR⟩ := mem_filter.mp hw
    rw [hSide,mem_erase] at hWS
    change (cutNbrs G w \ highSide G d q).card=2 at hR
    have hLe : (cutNbrs G w \ highSide G c q).card ≤ 2 := by
      apply (card_le_card ?_).trans_eq hR
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,?_⟩
      rw [hSide]
      exact fun h => (mem_sdiff.mp hz).2 (mem_erase.mp h).2
    obtain ⟨z,y,hz,hy,hzy,hwz,hwy⟩ := highSide_omit G c hMax q w hWS.2
    have h2 : 1 < (cutNbrs G w \ highSide G c q).card :=
      one_lt_card.mpr ⟨z,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwz,hz⟩,
        y,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwy,hy⟩,hzy⟩
    have hWf : w ∈ oddEffectiveFragile G c q := mem_filter.mpr ⟨hWS.2,by omega⟩
    exact hWS.1 (mem_singleton.mp (hLarge ▸ hWf))
  have hAfterLarge : oddEffectiveFragile G d (!q) ≠ {v} := fun h =>
    odd_order33_t31_h29_clean_single_D4_flip_impossible G hc hShape hn hh ht hF c hMax q hA v hv4
      hSmall hLarge hAfterSmall h
  have hSome : ((oddEffectiveFragile G d (!q)).erase v).Nonempty := by
    by_contra hNone
    rw [not_nonempty_iff_eq_empty] at hNone
    apply hAfterLarge
    rw [←insert_erase hvF',hNone]
    rfl
  obtain ⟨w,hw⟩ := hSome
  obtain ⟨hne,hW⟩ := mem_erase.mp hw
  have h3 := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hW).1).1
  have hLe := odd_fragile_degree_at_most_four G d hd (!q) hW
  exact ⟨w,hW,hne,by omega⟩

#print axioms odd_order33_t31_h29_clean_single_D4_creates_extra_fragile

/-- A canonical failing (33,31,29) graph admits an actual maximum cut with
one degree-four effective fragile plus a second effective fragile. This
eliminates the need to check a globally isolated clean singleton profile,
not the remaining mixed or two-degree-four branches. -/
theorem odd_order33_t31_h29_exists_maxcut_with_D4_and_extra_fragile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15) :
    ∃ d : V→Bool, ∃ b : Bool, (∀ e, cutScore G e≤cutScore G d) ∧
      (highSide G d b).card=15 ∧
      ∃ x ∈ oddEffectiveFragile G d b, (cutNbrs G x).card=4 ∧
        ∃ w ∈ oddEffectiveFragile G d b ∪ oddEffectiveFragile G d (!b), w≠x ∧
          ((cutNbrs G w).card=3 ∨ (cutNbrs G w).card=4) := by
  obtain ⟨x,hx,hx4⟩ :=
    odd_order33_t31_h29_maxcut_large_has_degree_four_fragile G hc hShape hn hh ht hF c hMax q hA
  have hxA := (mem_filter.mp hx).1
  by_cases hExtra : ∃ w ∈ oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q), w≠x
  · obtain ⟨w,hw,hnex⟩ := hExtra
    have hBounds (b : Bool) (hb : w ∈ oddEffectiveFragile G c b) :
        3 ≤ (cutNbrs G w).card ∧ (cutNbrs G w).card ≤ 4 :=
      ⟨mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hb).1).1,
        odd_fragile_degree_at_most_four G c hMax b hb⟩
    have hD : (cutNbrs G w).card=3 ∨ (cutNbrs G w).card=4 := by
      rcases mem_union.mp hw with h|h
      · obtain ⟨_,_⟩ := hBounds q h
        omega
      · obtain ⟨_,_⟩ := hBounds (!q) h
        omega
    exact ⟨c,q,hMax,hA,x,hx,hx4,w,hw,hnex,hD⟩
  · have hLarge : oddEffectiveFragile G c q={x} := by
      ext w
      rw [mem_singleton]
      exact ⟨fun hw=>by
        by_contra h
        exact hExtra ⟨w,mem_union_left _ hw,h⟩,
        fun he=>he.symm ▸ hx⟩
    have hSmall : oddEffectiveFragile G c (!q)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hNe : w≠x := fun h=> Finset.disjoint_left.mp (highSides_disjoint G c q)
        hxA (h ▸ (mem_filter.mp hw).1)
      exact hExtra ⟨w,mem_union_right _ hw,hNe⟩
    let d := Function.update c x (!c x)
    obtain ⟨hd,hd15,hD,_⟩ :=
      odd_order33_t31_h29_large_degree_four_fragile_flip_profile G hc hShape hn hh ht hF
        c hMax q hA hx hx4
    have hxNew : x∈oddEffectiveFragile G d (!q) :=
      (mem_filter.mp (hD.symm ▸ mem_insert_self _ _)).1
    obtain ⟨w,hw,hnex,hW⟩ := odd_order33_t31_h29_clean_single_D4_creates_extra_fragile
      G hc hShape hn hh ht hF c hMax q hA x hx4 hSmall hLarge
    exact ⟨d,!q,hd,hd15,x,hxNew,hx4,w,mem_union_left _ hw,hnex,hW⟩

#print axioms odd_order33_t31_h29_exists_maxcut_with_D4_and_extra_fragile

theorem odd_order33_t31_h29_exists_maxcut_with_two_large_fragiles_one_D4
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15) :
    ∃ d : V→Bool, ∃ b : Bool, (∀ e, cutScore G e≤cutScore G d) ∧
      (highSide G d b).card=15 ∧
      ∃ x ∈ oddEffectiveFragile G d b, (cutNbrs G x).card=4 ∧
        ∃ w ∈ oddEffectiveFragile G d b, w≠x ∧
          ((cutNbrs G w).card=3 ∨ (cutNbrs G w).card=4) := by
  obtain ⟨d,b,hd,hdb,x,hx,hx4,w,hw,hne,hDeg⟩ :=
    odd_order33_t31_h29_exists_maxcut_with_D4_and_extra_fragile G hc hShape hn hh ht hF
      c hMax q hA
  rcases mem_union.mp hw with hwA|hwB
  · exact ⟨d,b,hd,hdb,x,hx,hx4,w,hwA,hne,hDeg⟩
  · let e := Function.update d x (!d x)
    obtain ⟨he,he15,hEq,_⟩ :=
      odd_order33_t31_h29_large_degree_four_fragile_flip_profile G hc hShape hn hh ht hF
        d hd b hdb hx hx4
    have hx' : x ∈ oddEffectiveFragile G e (!b) :=
      (mem_filter.mp (hEq.symm ▸ mem_insert_self _ _)).1
    have hSide : highSide G e (!b) = insert x (highSide G d (!b)) :=
      odd_transport_flip_to_small G d b (mem_filter.mp hx).1
    obtain ⟨hwS,hwR⟩ := mem_filter.mp hwB
    have hwS' : w ∈ highSide G e (!b) := hSide.symm ▸ mem_insert_of_mem hwS
    have hSub : cutNbrs G w \ highSide G e (!b) ⊆ cutNbrs G w \ highSide G d (!b) := by
      intro y hy
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun h=>(mem_sdiff.mp hy).2
        (hSide.symm ▸ mem_insert_of_mem h)⟩
    have hHi := (card_le_card hSub).trans_eq hwR
    obtain ⟨u,v,hu,hv,huv,hwu,hwv⟩ := highSide_omit G e he (!b) w hwS'
    have hLo : 1 < (cutNbrs G w \ highSide G e (!b)).card :=
      one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,hu⟩,
        v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwv,hv⟩,huv⟩
    have hw' : w∈oddEffectiveFragile G e (!b) := mem_filter.mpr ⟨hwS',by omega⟩
    exact ⟨e,!b,he,he15,x,hx',hx4,w,hw',hne,hDeg⟩

#print axioms odd_order33_t31_h29_exists_maxcut_with_two_large_fragiles_one_D4

end Wowii384b.Kernel
