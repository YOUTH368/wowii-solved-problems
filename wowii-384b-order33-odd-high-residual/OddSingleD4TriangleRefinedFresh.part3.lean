private theorem odd_single_d4_marked_large_support_profile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (v : V)
    (hSmall : ∀ b∈highSide G c (!q), (cutNbrs G b \ highSide G c (!q)).card=2 →
      ¬G.Adj b v ∧ (∀ y∈highSide G c q, ¬G.Adj v y → ¬G.Adj b y))
    (hvF : v ∈ oddEffectiveFragile G c q) (hv4 : (cutNbrs G v).card=4)
    (hMark : ∀ w∈highSide G c q, (cutNbrs G w \ highSide G c q).card=2 →
       ∀ b∈highSide G c (!q), G.Adj w b → G.Adj v b)
    (hNo3Fresh : ∀ b∈highSide G c (!q), (cutNbrs G b \ highSide G c (!q)).card=3 →
       G.Adj b v → ∀ y∈highSide G c q, y≠v → G.Adj b y → G.Adj v y)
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
  have hReg : ∀ b∈B\K, ∀ w∈A, G.Adj w b → 3 ≤ (cutNbrs G w\A).card := by
    intro b hb w hw hwb
    obtain ⟨a,z,ha,hz,haz,hwa,hwz⟩ := hAO w hw
    have h2 : 1<(cutNbrs G w\A).card :=
      one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
        z,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwz,hz⟩,haz⟩
    by_contra hno
    have hR : (cutNbrs G w\A).card=2 := by omega
    exact (mem_sdiff.mp hb).2 (mem_inter.mpr
      ⟨mem_cutNbrs.mpr (hMark w hw hR b (mem_sdiff.mp hb).1 hwb),(mem_sdiff.mp hb).1⟩)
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
    obtain ⟨b,hb,hRow,hbv,hby⟩ := odd_eligible_pair_requires_original_three G B hBO hBs hF
      hvNB hsiNB his hNew (fun b hb h2 => ⟨(hSmall b hb h2).1,(hSmall b hb h2).2 (s i) (hsA i) hi⟩)
    exact hi (hNo3Fresh b hb hRow hbv (s i) (hsA i) his.symm hby)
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


private theorem odd_order33_t31_h29_marked_D4_flip_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (v : V) (hv4 : (cutNbrs G v).card=4)
    (hvF : v ∈ oddEffectiveFragile G c q) :
    let d := Function.update c v (!c v)
    let A := highSide G c q
    let B := highSide G c (!q)
    let A' := highSide G d (!q)
    let B' := highSide G d q
    (∀ b∈B, (cutNbrs G b\B).card=2 →
      ¬G.Adj b v ∧ (∀ y∈A, ¬G.Adj v y → ¬G.Adj b y)) →
    (∀ b∈B', (cutNbrs G b\B').card=2 →
      ¬G.Adj b v ∧ (∀ y∈A', ¬G.Adj v y → ¬G.Adj b y)) →
    (∀ w∈A, (cutNbrs G w\A).card=2 → ∀ b∈B, G.Adj w b → G.Adj v b) →
    (∀ w∈A', (cutNbrs G w\A').card=2 → ∀ b∈B', G.Adj w b → G.Adj v b) →
    (∀ b∈B, (cutNbrs G b\B).card=3 → G.Adj b v → ∀ y∈A, y≠v → G.Adj b y → G.Adj v y) →
    (∀ b∈B', (cutNbrs G b\B').card=3 → G.Adj b v → ∀ y∈A', y≠v → G.Adj b y → G.Adj v y) →
    False := by
  classical
  let d := Function.update c v (!c v)
  let A := highSide G c q
  let B := highSide G c (!q)
  let K := cutNbrs G v ∩ B
  dsimp only
  intro hSmall hAfterSmall hMark hMarkD hNo3 hNo3D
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

  have hvD : v ∈ oddEffectiveFragile G d (!q) := by
    obtain ⟨_,_,hEq,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
      G hc hShape hn hh ht hF c hMax q hA hvF hv4
    exact (mem_filter.mp (hEq.symm ▸ mem_insert_self _ _)).1
  obtain ⟨_,hNear,_⟩ := odd_single_d4_marked_large_support_profile G hc hShape hn hh ht hF
    c hMax q hA v hSmall hvF hv4 hMark hNo3 s t l hs htj hl hsA htB hL
  obtain ⟨_,hNearD,hNoCommonD⟩ := odd_single_d4_marked_large_support_profile G hc hShape hn hh ht hF
    d hd (!q) hd15 v (by simpa only [Bool.not_not] using hAfterSmall) hvD hv4
      (by simpa only [Bool.not_not] using hMarkD) (by simpa only [Bool.not_not] using hNo3D)
      t s l htj hs hl htD hsD (fun i=> (hL i).trans (pair_comm _ _))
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


private theorem odd_single_d4_degree3_triangle3_clique (G : SimpleGraph V) {w a b : V}
    (hD : (cutNbrs G w).card=3) (hTau : triangleCount G w=3)
    (ha : G.Adj w a) (hb : G.Adj w b) (hab : a≠b) : G.Adj a b := by
  classical
  obtain ⟨z,haz,hbz,hN⟩ := odd_single_d4_degree3_row G hD hab ha hb
  have hF := odd_single_d4_degree3_triangle_formula G hab haz hbz hN
  by_contra h
  rw [hTau,if_neg h] at hF
  split at hF <;> split at hF <;> omega

private theorem odd_single_d4_old_B_row_three_new_fragile
    (G : SimpleGraph V) (c : V→Bool) (q : Bool) {x w : V}
    (hx : x ∈ highSide G c q) (hw : w ∈ highSide G c (!q))
    (hR : (cutNbrs G w \ highSide G c (!q)).card=3) (hwx : G.Adj w x) :
    w∈oddEffectiveFragile G (Function.update c x (!c x)) (!q) := by
  let B := highSide G c (!q)
  let d := Function.update c x (!c x)
  have hxOut : x ∉ B := fun h => Finset.disjoint_left.mp (highSides_disjoint G c q) hx h
  have hS : highSide G d (!q) = insert x B := odd_transport_flip_to_small G c q hx
  have hSub : cutNbrs G w \ highSide G d (!q) = ((cutNbrs G w) \ B).erase x := by
    ext z
    simp only [hS,mem_sdiff,mem_insert,mem_erase,not_or]
    tauto
  have hX : x ∈ cutNbrs G w \ B := mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwx,hxOut⟩
  refine mem_filter.mpr ⟨hS.symm ▸ mem_insert_of_mem hw,?_⟩
  rw [hSub,card_erase_of_mem hX,hR]

private theorem odd_single_d4_new_fragile_old_B_row_three
    (G : SimpleGraph V) (c : V→Bool) (q : Bool) {x w : V}
    (hx : x ∈ highSide G c q) (hSmall : oddEffectiveFragile G c (!q)=∅)
    (hw : w∈oddEffectiveFragile G (Function.update c x (!c x)) (!q)) (hW : w≠x) :
    (w ∈ highSide G c (!q)) ∧ (cutNbrs G w \ highSide G c (!q)).card=3 ∧ G.Adj w x := by
  let B := highSide G c (!q)
  let d := Function.update c x (!c x)
  have hS : highSide G d (!q) = insert x B := odd_transport_flip_to_small G c q hx
  obtain ⟨hwS,hwR⟩ := mem_filter.mp hw
  change w ∈ highSide G d (!q) at hwS
  change (cutNbrs G w \ highSide G d (!q)).card=2 at hwR
  rw [hS,mem_insert] at hwS
  have hwB := hwS.resolve_left hW
  have hSub : cutNbrs G w \ highSide G d (!q) = ((cutNbrs G w) \ B).erase x := by
    ext z
    simp only [hS,mem_sdiff,mem_insert,mem_erase,not_or]
    tauto
  rw [hSub] at hwR
  have hX : x ∈ cutNbrs G w \ B := by
    by_contra hNot
    rw [erase_eq_of_notMem hNot] at hwR
    have hWF : w ∈ oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hwB,hwR⟩
    simp [hSmall] at hWF
  rw [card_erase_of_mem hX] at hwR
  have hPos := card_pos.mpr (show (cutNbrs G w\B).Nonempty from ⟨x,hX⟩)
  exact ⟨hwB,by change (cutNbrs G w\B).card=3; omega,
    mem_cutNbrs.mp (mem_sdiff.mp hX).1⟩

private theorem odd_single_d4_clean_large_gives_clean_new_small
    (G : SimpleGraph V) (c : V→Bool) (q : Bool) {x : V}
    (hMax : ∀ d,cutScore G d≤cutScore G c)
    (hLarge : oddEffectiveFragile G c q={x}) :
    oddEffectiveFragile G (Function.update c x (!c x)) q=∅ := by
  let d := Function.update c x (!c x)
  have hxF : x∈oddEffectiveFragile G c q := hLarge.symm ▸ mem_singleton_self _
  obtain ⟨hxA,_⟩ := mem_filter.mp hxF
  obtain ⟨hxH,hxC⟩ := highSide_mem.mp hxA
  have hSide : highSide G d q = (highSide G c q).erase x := by
    ext w
    rw [highSide_mem,mem_erase,highSide_mem]
    by_cases h : w=x
    · subst w
      cases q <;> simp [d,hxH,hxC]
    · simp [d,h]
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hWS,hR⟩ := mem_filter.mp hw
  change w∈highSide G d q at hWS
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

theorem odd_order33_t31_h29_clean_single_D4_creates_D4_or_triangle_two_ordinary
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (x : V) (hx4 : (cutNbrs G x).card=4)
    (hSmall : oddEffectiveFragile G c (!q)=∅)
    (hLarge : oddEffectiveFragile G c q={x}) :
    let d := Function.update c x (!c x)
    ∃ w ∈ oddEffectiveFragile G d (!q), w≠x ∧
      ((cutNbrs G w).card=4 ∨ ((cutNbrs G w).card=3 ∧ triangleCount G w=2)) := by
  classical
  let d := Function.update c x (!c x)
  change ∃ w ∈ oddEffectiveFragile G d (!q), w≠x ∧
    ((cutNbrs G w).card=4 ∨ ((cutNbrs G w).card=3 ∧ triangleCount G w=2))
  have hxF : x∈oddEffectiveFragile G c q := hLarge.symm ▸ mem_singleton_self _
  have hxA := (mem_filter.mp hxF).1
  obtain ⟨hd,_,hEq,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile G hc hShape hn hh ht hF
    c hMax q hA hxF hx4
  have hxD : x∈highSide G d (!q) :=
    (mem_filter.mp (mem_filter.mp (hEq.symm ▸ mem_insert_self _ _)).1).1
  have hSmallD : oddEffectiveFragile G d q=∅ :=
    odd_single_d4_clean_large_gives_clean_new_small G c q hMax hLarge
  have hInv : Function.update d x (!d x) = c := by
    funext w
    by_cases hw : w=x
    · subst w
      simp [d]
    · simp [d,hw]
  by_contra hNo
  have hComplete (w : V) (hw : w∈oddEffectiveFragile G d (!q)) (hne : w≠x) :
      (cutNbrs G w).card=3 ∧ triangleCount G w=3 ∧ G.Adj w x := by
    have hwH := (highSide_mem.mp (mem_filter.mp hw).1).1
    have hGe := mem_highVertices.mp hwH
    have hLe := odd_fragile_degree_at_most_four G d hd (!q) hw
    have hn4 : (cutNbrs G w).card≠4 := fun h=>hNo ⟨w,hw,hne,Or.inl h⟩
    have hw3 : (cutNbrs G w).card=3 := by omega
    have hNT2 : triangleCount G w≠2 := fun h=>hNo ⟨w,hw,hne,Or.inr ⟨hw3,h⟩⟩
    obtain ⟨_,hCount,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
    have hLo := hCount w hwH
    have hUp := triangleCount_le_choose_cutNbrs G w
    rw [hw3,show (3:ℕ).choose 2=3 by decide] at hUp
    have hAdj := (odd_single_d4_new_fragile_old_B_row_three G c q hxA hSmall hw hne).2.2
    exact ⟨hw3,by omega,hAdj⟩
  apply odd_order33_t31_h29_marked_D4_flip_impossible G hc hShape hn hh ht hF c hMax q hA
    x hx4 hxF
  · intro b hb hR
    have hF' : b∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hb,hR⟩
    simp [hSmall] at hF'
  · intro b hb hR
    have hF' : b∈oddEffectiveFragile G d q := mem_filter.mpr ⟨hb,hR⟩
    simp [hSmallD] at hF'
  · intro w hw hR b _ hwb
    have hwF : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hw,hR⟩
    exact (mem_singleton.mp (hLarge ▸ hwF)) ▸ hwb
  · intro w hw hR b hb hwb
    by_cases he : w=x
    · exact he ▸ hwb
    · obtain ⟨hw3,hT,hwx⟩ := hComplete w (mem_filter.mpr ⟨hw,hR⟩) he
      have hxb : x≠b := fun h=> Finset.disjoint_left.mp (highSides_disjoint G d q) hb
        (h ▸ hxD)
      exact odd_single_d4_degree3_triangle3_clique G hw3 hT hwx hwb hxb
  · intro b hb hR hbx y _ hyx hby
    have hb' := odd_single_d4_old_B_row_three_new_fragile G c q hxA hb hR hbx
    obtain ⟨hb3,hT,_⟩ := hComplete b hb' hbx.ne
    exact odd_single_d4_degree3_triangle3_clique G hb3 hT hbx hby hyx.symm
  · intro b hb hR hbx _ _ _ _
    have hb' : b∈highSide G d (!(!q)) := by simpa only [Bool.not_not] using hb
    have hR' : (cutNbrs G b \ highSide G d (!(!q))).card=3 := by
      simpa only [Bool.not_not] using hR
    have hf := odd_single_d4_old_B_row_three_new_fragile G d (!q) hxD hb' hR' hbx
    rw [hInv,Bool.not_not,hLarge,mem_singleton] at hf
    exact (hbx.ne hf).elim

#print axioms odd_order33_t31_h29_clean_single_D4_creates_D4_or_triangle_two_ordinary

