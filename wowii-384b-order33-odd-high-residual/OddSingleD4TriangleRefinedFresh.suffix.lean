theorem odd_order33_t31_h29_single_D4_at_most_three_fresh_added_sites
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {x : V} (hx : x ∈ oddEffectiveFragile G c q) (hx4 : (cutNbrs G x).card=4)
    (T : Finset V)
    (hT : T ⊆ highSide G c q)
    (hFresh : ∀ y ∈ T, x≠y ∧ ¬G.Adj x y ∧
      (∀ w ∈ highSide G c (!q), ((cutNbrs G w) \ highSide G c (!q)).card=2 → ¬G.Adj y w) ∧
      2 ≤ ((cutNbrs G y) \ highSide G c (!q)).card) :
    let d := Function.update c x (!c x)
    T.card ≤ 3 ∧
      (((oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)).card ≠ 2 →
       T.card ≤ 1) := by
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
  obtain ⟨hd,_,hDEq,hDC⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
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
      ∃ b∈B, (cutNbrs G b\B).card=3 ∧ G.Adj b x ∧ G.Adj b y := by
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
    exact ⟨b,hb,hRow,hbx,hby⟩
  let P := B.filter (fun b => (cutNbrs G b\B).card=3 ∧ G.Adj b x)
  let D := P.filter (fun b => (cutNbrs G b).card=4)
  let O := P.filter (fun b => (cutNbrs G b).card=3 ∧ triangleCount G b=2)
  let M := fun b => ((cutNbrs G b)\B).erase x
  let F := fun b => (M b).filter (fun y=>¬G.Adj x y)
  let C := B.filter (fun b => (cutNbrs G b).card=4 ∧
    (crossNbrs G c b).card=3 ∧ b∈cutNbrs G x)
  have hX (b : V) (hb : b∈P) : x ∈ (cutNbrs G b)\B :=
    mem_sdiff.mpr ⟨mem_cutNbrs.mpr (mem_filter.mp hb).2.2,hxOut⟩
  have hMc (b : V) (hb : b∈P) : (M b).card=2 := by
    have h3 : (cutNbrs G b\B).card=3 := (mem_filter.mp hb).2.1
    dsimp [M]
    rw [card_erase_of_mem (hX b hb),h3]
  have hNew (b : V) (hb : b∈P) : b∈oddEffectiveFragile G d (!q) :=
    odd_single_d4_old_B_row_three_new_fragile G c q (mem_filter.mp hx).1
      (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2
  have hDCsub : D ⊆ C := by
    change ((oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)) =
      insert x C at hDEq
    intro b hb
    obtain ⟨hbP,hb4⟩ := mem_filter.mp hb
    have hM : b ∈ (oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4) :=
      mem_filter.mpr ⟨hNew b hbP,hb4⟩
    rw [hDEq,mem_insert] at hM
    exact hM.resolve_left (mem_filter.mp hbP).2.2.ne
  have hD : D.card≤1 := (card_le_card hDCsub).trans hDC
  obtain ⟨_,hCount,hCountInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hO : O.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu w hw
    have huB : u∈B := (mem_filter.mp (mem_filter.mp hu).1).1
    have hwB : w∈B := (mem_filter.mp (mem_filter.mp hw).1).1
    exact hCountInj (highSide_mem.mp huB).1 (highSide_mem.mp hwB).1
      ((mem_filter.mp hu).2.2.trans (mem_filter.mp hw).2.2.symm)
  have hF1 (b : V) (hb : b∈O) : (F b).card≤1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra hne
    obtain ⟨hyM,hyNA⟩ := mem_filter.mp hy
    obtain ⟨hzM,hzNA⟩ := mem_filter.mp hz
    obtain ⟨hyX,hyN⟩ := mem_erase.mp hyM
    obtain ⟨hzX,hzN⟩ := mem_erase.mp hzM
    have hXn := (mem_sdiff.mp (hX b (mem_filter.mp hb).1)).1
    have h3 := (mem_filter.mp hb).2.1
    have hT := (mem_filter.mp hb).2.2
    have hSub : insert x ({y,z}:Finset V) ⊆ cutNbrs G b := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact hXn
      · exact (mem_sdiff.mp hyN).1
      · exact (mem_sdiff.mp hzN).1
    have hN : cutNbrs G b = insert x ({y,z}:Finset V) :=
      (eq_of_subset_of_card_le hSub (by rw [h3,card_insert_of_notMem
        (by simpa using And.intro hyX.symm hzX.symm),card_pair hne])).symm
    have hT' := odd_single_d4_degree3_triangle_formula G hyX.symm hzX.symm hne hN
    rw [hT,if_neg hyNA,if_neg hzNA] at hT'
    split at hT' <;> omega
  have hCov : T ⊆ (D.biUnion M) ∪ (O.biUnion F) := by
    intro y hy
    obtain ⟨b,hb,hb3,hbx,hby⟩ := hBlock y hy
    have hbP : b∈P := mem_filter.mpr ⟨hb,hb3,hbx⟩
    have hY : y∈M b := mem_erase.mpr ⟨(hFresh y hy).1.symm,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hby,fun hyB=>
        Finset.disjoint_left.mp (highSides_disjoint G c q) (hT hy) hyB⟩⟩
    by_cases h4 : (cutNbrs G b).card=4
    · exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hbP,h4⟩,hY⟩)
    · have hbH := (highSide_mem.mp hb).1
      have hbD := mem_highVertices.mp hbH
      have hLe := odd_fragile_degree_at_most_four G d hd (!q) (hNew b hbP)
      have h3 : (cutNbrs G b).card=3 := by omega
      obtain ⟨z,hxz,hyz,hN⟩ := odd_single_d4_degree3_row G h3 (hFresh y hy).1 hbx hby
      have hTb := odd_single_d4_degree3_triangle_formula G (hFresh y hy).1 hxz hyz hN
      have hLo := hCount b hbH
      rw [if_neg (hFresh y hy).2.1] at hTb
      have hT2 : triangleCount G b=2 := by split at hTb <;> split at hTb <;> omega
      exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hbP,h3,hT2⟩,
        mem_filter.mpr ⟨hY,(hFresh y hy).2.1⟩⟩)
  have hD2 : (D.biUnion M).card ≤ D.card*2 := by
    apply card_biUnion_le.trans
    exact (sum_const_nat (s:=D) (m:=2) (fun b hb=>hMc b (mem_filter.mp hb).1)).le
  have hO1 : (O.biUnion F).card ≤ 1 := by
    have hSum := sum_le_sum (s:=O) (fun b hb=>hF1 b hb)
    have hC : (∑ _b∈O, (1:ℕ)) = O.card := by simp
    rw [hC] at hSum
    exact (card_biUnion_le.trans hSum).trans hO
  have hCov' := (card_le_card hCov).trans (card_union_le (D.biUnion M) (O.biUnion F))
  constructor
  · omega
  · intro hNo
    change ((oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)).card ≠ 2 at hNo
    change ((oddEffectiveFragile G d (!q)).filter (fun w => (cutNbrs G w).card=4)) =
      insert x C at hDEq
    change C.card≤1 at hDC
    have hxNot : x∉C := fun hw=>hxOut (mem_filter.mp hw).1
    rw [hDEq,card_insert_of_notMem hxNot] at hNo
    have hLe := card_le_card hDCsub
    omega

#print axioms odd_order33_t31_h29_single_D4_at_most_three_fresh_added_sites

end Wowii384b.Kernel
