
  have hRowComm (i j : Fin 3) : ({a,x i,x j}:Finset V)={a,x j,x i} := by
    simp [Finset.pair_comm (x i) (x j)]
  have hRowX (d : V) (i j t : Fin 3) (hti : t≠i) (htj : t≠j)
      (he : Row d={a,x i,x j}) : ¬G.Adj d (x t) := by
    intro had
    have hm : x t∈Row d := mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,hAOut (hxA t)⟩
    have hi : x t≠x i := fun e=>hti (hx e)
    have hj : x t≠x j := fun e=>htj (hx e)
    rw [he] at hm
    simp [hxa t,hi,hj] at hm
  have hRowsDifferent (d : V) (i j t : Fin 3) (hti : t≠i) (htj : t≠j)
      (h1 : Row d={a,x i,x j}) (h2 : Row d={a,x i,x t}) : False := by
    have hm : x t∈Row d := h2.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact hRowX d i j t hti htj h1 (mem_cutNbrs.mp (mem_sdiff.mp hm).1)
  have hThree (i j t : Fin 3) (hij : i≠j) (hit : i≠t) (hjt : j≠t)
      (h1 : ∃ ε,Av i j ε) (h2 : ∃ ε,Av i t ε) (h3 : ∃ ε,Av j t ε) : False := by
    obtain ⟨ε₁,h1⟩ := h1
    obtain ⟨ε₂,h2⟩ := h2
    obtain ⟨ε₃,h3⟩ := h3
    obtain ⟨d1,hd1,hr1,_⟩ := hBlock i j ε₁ hij h1
    obtain ⟨d2,hd2,hr2,_⟩ := hBlock i t ε₂ hit h2
    obtain ⟨d3,hd3,hr3,_⟩ := hBlock j t ε₃ hjt h3
    have h12 : d1≠d2 := fun e=>hRowsDifferent d1 i j t hit.symm hjt.symm hr1 (e ▸ hr2)
    have h13 : d1≠d3 := fun e=>hRowsDifferent d1 j i t hjt.symm hit.symm (hr1.trans (hRowComm i j)) (e ▸ hr3)
    have h23 : d2≠d3 := fun e=>hRowsDifferent d2 t i j hjt hij.symm
      (hr2.trans (hRowComm i t)) ((e ▸ hr3).trans (hRowComm j t))
    have hSub : ({d1,d2,d3}:Finset V)⊆U :=
      insert_subset hd1 (insert_subset hd2 (singleton_subset_iff.mpr hd3))
    have hs := card_le_card hSub
    have hC : ({d1,d2,d3}:Finset V).card=3 := by simp [h12,h13,h23]
    omega
  have hTwoBoth (i j t : Fin 3) (hij : i≠j) (hit : i≠t) (hjt : j≠t)
      (h1 : ∀ ε,Av i t ε) (h2 : ∀ ε,Av j t ε) :
      ∃ d e : V,d≠e ∧ U={d,e} ∧ Row d={a,x i,x t} ∧ Row e={a,x j,x t} ∧
        (∀ z∈U,∀ k∈T,¬G.Adj z k) := by
    obtain ⟨d,hd,hdR,hdN⟩ := hBlock i t false hit (h1 false)
    obtain ⟨e,he,heR,heN⟩ := hBlock j t false hjt (h2 false)
    have hde : d≠e := fun he=>hRowsDifferent d t i j hjt hij.symm
      (hdR.trans (hRowComm i t)) ((he ▸ heR).trans (hRowComm j t))
    have hUE : U={d,e} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset hd (singleton_subset_iff.mpr he))
      rw [hUC,card_pair hde]
    obtain ⟨d',hd',hdR',hdN'⟩ := hBlock i t true hit (h1 true)
    obtain ⟨e',he',heR',heN'⟩ := hBlock j t true hjt (h2 true)
    have hdd : d'=d := by
      rw [hUE,mem_insert,mem_singleton] at hd'
      exact hd'.resolve_right (fun he=>hRowsDifferent e t j i hit hij
        (heR.trans (hRowComm j t)) ((he ▸ hdR').trans (hRowComm i t)))
    have hee : e'=e := by
      rw [hUE,mem_insert,mem_singleton] at he'
      exact he'.resolve_left (fun he=>hRowsDifferent d t i j hjt hij.symm
        (hdR.trans (hRowComm i t)) ((he ▸ heR').trans (hRowComm j t)))
    refine ⟨d,e,hde,hUE,hdR,heR,?_⟩
    intro z hz k hk
    rw [hUE,mem_insert,mem_singleton] at hz
    have heK : k=u ∨ k=v := by simpa [T] using hk
    rcases hz with rfl|rfl <;> rcases heK with rfl|rfl
    · exact hdN
    · exact hdd ▸ hdN'
    · exact heN
    · exact hee ▸ heN'
  have hNonAdjE (i j : Fin 3) (h : ¬G.Adj (x i) (x j))
      (hi : (M i).Nonempty) : E i j := by
    obtain ⟨z,hz⟩ := hi
    exact ⟨z,mem_erase.mpr ⟨fun e=>h (e ▸ mem_cutNbrs.mp (mem_inter.mp hz).1),hz⟩⟩
  have hNonAdjBoth (i j : Fin 3) (h : ¬G.Adj (x i) (x j))
      (hi : (M i).Nonempty) (hj : (M j).Nonempty) (ε : Bool) : Av i j ε :=
    ⟨Or.inl (hNonAdjE i j h hi),Or.inl (hNonAdjE j i (fun e=>h e.symm) hj)⟩
  have hSomeMarkOnIso (i : Fin 3) (hi : M i=∅) : G.Adj (x i) u ∨ G.Adj (x i) v := by
    by_contra h
    obtain ⟨hu,hv⟩ := not_or.mp h
    have hSub : W i⊆U := by
      intro z hz
      refine (mem_union.mp (mem_inter.mp hz).2).resolve_right ?_
      intro ht
      have h : z=u ∨ z=v := by simpa [T] using ht
      exact h.elim (fun e=>hu (e ▸ mem_cutNbrs.mp (mem_inter.mp hz).1))
        (fun e=>hv (e ▸ mem_cutNbrs.mp (mem_inter.mp hz).1))
    have hEC := (odd_edgePairs_card_le_choose G (W i)).trans
      ((Nat.choose_le_choose 2 ((card_le_card hSub).trans_eq hUC)).trans_eq (by decide : (2:ℕ).choose 2=1))
    have hC := hIsoCap i hi
    have h4 := hHighFour i
    omega
  have hIsoOption (i : Fin 3) (ε : Bool) (hi : M i=∅)
      (hn : ¬G.Adj (x i) (mark (!ε))) :
      triangleCount G (x i)=4 ∧ G.Adj (x i) (mark ε) ∧ ∀ d∈U,G.Adj d (mark ε) := by
    have hkT : T={mark ε,mark (!ε)} := by cases ε <;> simp [T,mark,Finset.pair_comm]
    let Q := U∪{mark ε}
    have hSub : W i⊆Q := by
      intro z hz
      rcases mem_union.mp (mem_inter.mp hz).2 with hu|ht
      · exact mem_union_left _ hu
      · rw [hkT,mem_insert,mem_singleton] at ht
        exact mem_union_right _ (mem_singleton.mpr (ht.resolve_right
          (fun e=>hn (e ▸ mem_cutNbrs.mp (mem_inter.mp hz).1))))
    have huNo : mark ε∉U := fun hh=>Finset.disjoint_left.mp hMarkDis hh (hmT ε)
    have hQC : Q.card=3 := by
      rw [show Q=U∪{mark ε} from rfl,card_union_of_disjoint,card_singleton,hUC]
      simpa using huNo
    have hC := hIsoCap i hi
    have h4 := hHighFour i
    have hE := (odd_edgePairs_card_le_choose G (W i)).trans
      ((Nat.choose_le_choose 2 ((card_le_card hSub).trans_eq hQC)).trans_eq (by decide : (3:ℕ).choose 2=3))
    have hWQ : W i=Q := by
      apply eq_of_subset_of_card_le hSub
      rw [hQC]
      by_contra hN
      have hE' := (odd_edgePairs_card_le_choose G (W i)).trans
        ((Nat.choose_le_choose 2 (by omega : (W i).card≤2)).trans_eq (by decide : (2:ℕ).choose 2=1))
      omega
    refine ⟨by omega,mem_cutNbrs.mp (mem_inter.mp (hWQ.symm ▸ mem_union_right U
      (mem_singleton_self (mark ε)) : mark ε∈W i)).1,?_⟩
    intro d hd
    by_contra hdk
    have hX : Disjoint ({mark ε}:Finset V) U := by simp [huNo]
    have hE0 : (oddEdgePairs G ({mark ε}:Finset V)).card=0 :=
      Nat.eq_zero_of_le_zero ((odd_edgePairs_card_le_choose G _).trans_eq (by simp))
    have hEU : (oddEdgePairs G U).card≤1 := by
      have h := odd_edgePairs_card_le_choose G U
      rw [hUC] at h
      exact h
    have hM : (cutNbrs G (mark ε)∩U).card≤1 := by
      have hsub : cutNbrs G (mark ε)∩U⊆U.erase d := by
        intro w hw
        exact mem_erase.mpr ⟨fun e=>hdk (e ▸ (mem_cutNbrs.mp (mem_inter.mp hw).1).symm),
          (mem_inter.mp hw).2⟩
      have h := card_le_card hsub
      rwa [card_erase_of_mem hd,hUC] at h
    have hE' : (oddEdgePairs G Q).card≤2 := by
      rw [show Q=({mark ε}:Finset V)∪U from union_comm _ _,
        odd_edgePairs_card_union G _ _ hX,hE0,zero_add,sum_singleton]
      omega
    rw [hWQ] at hC
    omega
  have hTwoIndices (i : Fin 3) : ∃ j d : Fin 3,j≠i ∧ d≠i ∧ j≠d := by
    fin_cases i <;> decide
  have hAvailIsoOther (i j : Fin 3) (ε : Bool) (hi : M i=∅)
      (hki : G.Adj (x i) (mark ε))
      (hkj : M j=∅ → G.Adj (x j) (mark ε)) : Av j i ε := by
    refine ⟨?_,Or.inr hki⟩
    by_cases hj : (M j).Nonempty
    · have hn : ¬G.Adj (x j) (x i) := by
        intro he
        have hc : x j∈M i := mem_inter.mpr ⟨mem_cutNbrs.mpr he.symm,hxA j⟩
        simp [hi] at hc
      exact Or.inl (hNonAdjE j i hn hj)
    · exact Or.inr (hkj (not_nonempty_iff_eq_empty.mp hj))
  by_cases hIs : ∃ i,M i=∅
  · by_cases hSingle : ∃ i ε,M i=∅ ∧ ¬G.Adj (x i) (mark (!ε))
    · obtain ⟨i,ε,hi,hiN⟩ := hSingle
      obtain ⟨hi4,hiK,hGain⟩ := hIsoOption i ε hi hiN
      obtain ⟨j,d,hji,_,_⟩ := hTwoIndices i
      have hjK (hj : M j=∅) : G.Adj (x j) (mark ε) := by
        by_contra he
        have h' : ¬G.Adj (x j) (mark (!(!ε))) := by simpa using he
        have hj4 := (hIsoOption j (!ε) hj h').1
        exact hji (hx (hInj (hxH j) (hxH i) (hj4.trans hi4.symm)))
      obtain ⟨w,hw,_,hwn⟩ := hBlock j i ε hji (hAvailIsoOther i j ε hi hiK hjK)
      exact hwn (hGain w hw)
    · obtain ⟨i,hi⟩ := hIs
      have hIsoBoth (i : Fin 3) (ε : Bool) (hi : M i=∅) : G.Adj (x i) (mark ε) := by
        by_contra hn
        have h' : ¬G.Adj (x i) (mark (!(!ε))) := by simpa using hn
        exact hSingle ⟨i,!ε,hi,h'⟩
      obtain ⟨j,d,hji,hdi,hjd⟩ := hTwoIndices i
      obtain ⟨_,_,_,_,_,_,hCrossFree⟩ := hTwoBoth j d i hjd hji hdi
        (fun ε=>hAvailIsoOther i j ε hi (hIsoBoth i ε hi) (hIsoBoth j ε))
        (fun ε=>hAvailIsoOther i d ε hi (hIsoBoth i ε hi) (hIsoBoth d ε))
      have hCross0 (w : V) (hw : w∈U) : cutNbrs G w∩T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hCrossFree w hw z (mem_inter.mp hz).2 (mem_cutNbrs.mp (mem_inter.mp hz).1)
      have hEK : (oddEdgePairs G K).card≤2 := by
        have hEU := (odd_edgePairs_card_le_choose G U).trans_eq (by rw [hUC]; decide : U.card.choose 2=1)
        have hET := (odd_edgePairs_card_le_choose G T).trans_eq (by rw [hTC]; decide : T.card.choose 2=1)
        rw [show K=U∪T from rfl,odd_edgePairs_card_union G _ _ hMarkDis]
        rw [show ∑ w∈U,(cutNbrs G w∩T).card=0 from sum_eq_zero (fun w hw=>by rw [hCross0 w hw,card_empty])]
        change (oddEdgePairs G U).card+(oddEdgePairs G T).card+0≤2
        omega
      have heSub : oddEdgePairs G (W i)⊆oddEdgePairs G K := by
        intro Q hQ
        obtain ⟨r,s,hr,hs,had,rfl⟩ := (odd_mem_edgePairs G (W i) Q).mp hQ
        exact (odd_mem_edgePairs G K _).mpr
          ⟨r,s,(mem_inter.mp hr).2,(mem_inter.mp hs).2,had,rfl⟩
      have hE := (card_le_card heSub).trans hEK
      have h4 := hHighFour i
      have hC := hIsoCap i hi
      omega
  · have hLink (i : Fin 3) : (M i).Nonempty := by
      by_contra h
      exact hIs ⟨i,not_nonempty_iff_eq_empty.mp h⟩
    have hOneEdge (i j t : Fin 3) (hij : i≠j) (hit : i≠t) (hjt : j≠t)
        (hiT : ¬G.Adj (x i) (x t)) (hjT : ¬G.Adj (x j) (x t)) : False := by
      have h1 := hNonAdjBoth i t hiT (hLink i) (hLink t)
      have h2 := hNonAdjBoth j t hjT (hLink j) (hLink t)
      obtain ⟨d,e,hde,hUE,hdR,heR,hCrossFree⟩ := hTwoBoth i j t hij hit hjt h1 h2
      have hNotE : ¬G.Adj e (x i) := hRowX e j t i hij hit heR
      have hNotD : ¬G.Adj d (x j) := hRowX d i t j hij.symm hjt hdR
      have hGood (i j : Fin 3) (hij : i≠j) (d e : V) (hUE : U={d,e})
          (hdU : d∈U) (hNotE : ¬G.Adj e (x i)) (ε : Bool) :
          E i j ∨ G.Adj (x i) (mark ε) := by
        by_contra hh
        obtain ⟨hEi,hMi⟩ := not_or.mp hh
        have hWC : W i⊆{d,mark (!ε)} := by
          intro w hw
          rcases mem_union.mp (mem_inter.mp hw).2 with hu|ht
          · rw [hUE,mem_insert,mem_singleton] at hu
            have hwNe : w≠e := fun he=>hNotE (he ▸ (mem_cutNbrs.mp (mem_inter.mp hw).1).symm)
            exact mem_insert.mpr (Or.inl (hu.resolve_right hwNe))
          · have he : T={mark ε,mark (!ε)} := by cases ε <;> simp [mark,T,Finset.pair_comm]
            rw [he,mem_insert,mem_singleton] at ht
            exact mem_insert.mpr (Or.inr (mem_singleton.mpr (ht.resolve_left
              (fun e=>hMi (e ▸ mem_cutNbrs.mp (mem_inter.mp hw).1)))))
        have hWN : (W i).card≤2 :=
          (card_le_card hWC).trans ((card_insert_le d _).trans_eq (by rw [card_singleton]))
        have hEdge0 : (oddEdgePairs G (W i)).card=0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro P hp
          obtain ⟨w,z,hw,hz,had,_⟩ := (odd_mem_edgePairs G (W i) P).mp hp
          have hw' : w=d ∨ w=mark (!ε) := by simpa using hWC hw
          have hz' : z=d ∨ z=mark (!ε) := by simpa using hWC hz
          have hNo := hCrossFree d hdU _ (hmT (!ε))
          rcases hw' with rfl|rfl <;> rcases hz' with rfl|rfl
          · exact had.ne rfl
          · exact hNo had
          · exact hNo had.symm
          · exact had.ne rfl
        have hC := hSoleCap i j hij (hSole i j (hLink i) hEi)
        have hM := card_le_card (inter_subset_right : cutNbrs G (x j)∩W i⊆W i)
        have h4 := hHighFour i
        omega
      have hdU : d∈U := hUE.symm ▸ mem_insert_self _ _
      have heU : e∈U := hUE.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have h3 : Av i j false :=
        ⟨hGood i j hij d e hUE hdU hNotE false,
          hGood j i hij.symm e d (hUE.trans (Finset.pair_comm d e)) heU hNotD false⟩
      exact hThree i j t hij hit hjt ⟨false,h3⟩ ⟨false,h1 false⟩ ⟨false,h2 false⟩
    have hTwoEdge (i j t : Fin 3) (hij : i≠j) (hit : i≠t) (hjt : j≠t)
        (ha : G.Adj (x i) (x j)) (hb : G.Adj (x i) (x t)) (hc : ¬G.Adj (x j) (x t)) : False := by
      have hLeaf := hNonAdjBoth j t hc (hLink j) (hLink t)
      have hBadLeaf (j t : Fin 3) (hij : i≠j) (hit : i≠t) (hjt : j≠t)
          (hitAdj : G.Adj (x i) (x t)) (hNot : ¬∃ ε,Av i j ε)
          (hLeaf : Av j t false) : False := by
        have hiE : E i j := ⟨x t,mem_erase.mpr ⟨fun e=>hjt (hx e).symm,
          mem_inter.mpr ⟨mem_cutNbrs.mpr hitAdj,hxA t⟩⟩⟩
        have hNoE : ¬E j i := fun h=>hNot ⟨false,Or.inl hiE,Or.inl h⟩
        have hNo (ε : Bool) : ¬G.Adj (x j) (mark ε) := fun h=>hNot
          ⟨ε,Or.inl hiE,Or.inr h⟩
        have hW : W j⊆U := by
          intro z hz
          refine (mem_union.mp (mem_inter.mp hz).2).resolve_right ?_
          intro he
          have hr : z=u ∨ z=v := by simpa [T] using he
          have hnU : ¬G.Adj (x j) u := hNo false
          have hnV : ¬G.Adj (x j) v := hNo true
          exact hr.elim (fun e=>hnU (e ▸ mem_cutNbrs.mp (mem_inter.mp hz).1))
            (fun e=>hnV (e ▸ mem_cutNbrs.mp (mem_inter.mp hz).1))
        have hC := hSoleCap j i hij.symm (hSole j i (hLink j) hNoE)
        have hE := (odd_edgePairs_card_le_choose G (W j)).trans
          ((Nat.choose_le_choose 2 ((card_le_card hW).trans_eq hUC)).trans_eq (by decide : (2:ℕ).choose 2=1))
        have h4 := hHighFour j
        have hS : cutNbrs G (x i)∩W j⊆U := fun _ h=>hW (mem_inter.mp h).2
        have hEq : cutNbrs G (x i)∩W j=U := by
          apply eq_of_subset_of_card_le hS
          omega
        obtain ⟨d,hd,he,_⟩ := hBlock j t false hjt hLeaf
        have hDi := mem_cutNbrs.mp (mem_inter.mp (hEq.symm ▸ hd)).1
        exact hRowX d j t i hij hit he hDi.symm
      by_cases h1 : ∃ ε,Av i j ε
      · by_cases h2 : ∃ ε,Av i t ε
        · exact hThree i j t hij hit hjt h1 h2 ⟨false,hLeaf false⟩
        · exact hBadLeaf t j hit hij hjt.symm ha h2 ⟨(hLeaf false).2,(hLeaf false).1⟩
      · exact hBadLeaf j t hij hit hjt hb h1 (hLeaf false)
    by_cases h01 : G.Adj (x 0) (x 1)
    · by_cases h02 : G.Adj (x 0) (x 2)
      · by_cases h12 : G.Adj (x 1) (x 2)
        · have hTri (i j t : Fin 3) (hti : t≠i) (htj : t≠j)
              (ha : G.Adj (x i) (x t)) (hb : G.Adj (x j) (x t)) : Av i j false :=
            ⟨Or.inl ⟨x t,mem_erase.mpr ⟨fun e=>htj (hx e),mem_inter.mpr ⟨mem_cutNbrs.mpr ha,hxA t⟩⟩⟩,
              Or.inl ⟨x t,mem_erase.mpr ⟨fun e=>hti (hx e),mem_inter.mpr ⟨mem_cutNbrs.mpr hb,hxA t⟩⟩⟩⟩
          exact hThree 0 1 2 (by decide) (by decide) (by decide)
            ⟨false,hTri 0 1 2 (by decide) (by decide) h02 h12⟩
            ⟨false,hTri 0 2 1 (by decide) (by decide) h01 h12.symm⟩
            ⟨false,hTri 1 2 0 (by decide) (by decide) h01.symm h02.symm⟩
        · exact hTwoEdge 0 1 2 (by decide) (by decide) (by decide) h01 h02 h12
      · by_cases h12 : G.Adj (x 1) (x 2)
        · exact hTwoEdge 1 0 2 (by decide) (by decide) (by decide) h01.symm h12 h02
        · exact hOneEdge 0 1 2 (by decide) (by decide) (by decide) h02 h12
    · by_cases h02 : G.Adj (x 0) (x 2)
      · by_cases h12 : G.Adj (x 1) (x 2)
        · exact hTwoEdge 2 0 1 (by decide) (by decide) (by decide) h02.symm h12.symm h01
        · exact hOneEdge 0 2 1 (by decide) (by decide) (by decide) h01 (fun h=>h12 h.symm)
      · by_cases h12 : G.Adj (x 1) (x 2)
        · exact hOneEdge 1 2 0 (by decide) (by decide) (by decide)
            (fun h=>h01 h.symm) (fun h=>h02 h.symm)
        · exact hThree 0 1 2 (by decide) (by decide) (by decide)
            ⟨false,hNonAdjBoth 0 1 h01 (hLink 0) (hLink 1) false⟩
            ⟨false,hNonAdjBoth 0 2 h02 (hLink 0) (hLink 2) false⟩
            ⟨false,hNonAdjBoth 1 2 h12 (hLink 1) (hLink 2) false⟩

#print axioms odd_order33_t31_h29_ordinary_disjoint_marks_impossible

/-- The designated larger high side in any actual canonical connected
order-33 (31,29) candidate contains an effective fragile of degree four. -/
theorem odd_order33_t31_h29_maxcut_large_has_degree_four_fragile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15) :
    ∃ f∈oddEffectiveFragile G c q,(cutNbrs G f).card=4 := by
  classical
  by_contra hNo
  have hNoFour (f : V) (hf : f∈oddEffectiveFragile G c q) : (cutNbrs G f).card≠4 :=
    fun he=>hNo ⟨f,hf,he⟩
  obtain ⟨hF2,_,_⟩ := odd_order33_t31_h29_ordinary_fragiles_two_large_no_small
    G hc hShape hn hh ht hF c hMax q hA hNoFour
  obtain ⟨a,b,hab,hEq⟩ := card_eq_two.mp hF2
  have ha : a∈oddEffectiveFragile G c q := hEq.symm ▸ mem_insert_self _ _
  have hb : b∈oddEffectiveFragile G c q := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  have hAB := highSides_disjoint G c q
  have hAHB : A∪B=H := highSides_union G c q
  obtain ⟨_,hCounts,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨x,y,l,hl,him,hx,hy,hxA,hyB,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨⟨z,p,hLeaf,hCov⟩,_⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c q x y l hx hy hl hxA hyB hL
  have hD (w : V) (hw : w∈oddEffectiveFragile G c q) : (cutNbrs G w).card=3 := by
    have hlo := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hw).1).1
    have hhi := odd_fragile_degree_at_most_four G c hMax q hw
    have hne := hNoFour w hw
    omega
  have hFragH (w : V) (hw : w∈oddEffectiveFragile G c q) : w∈H :=
    (highSide_mem.mp (mem_filter.mp hw).1).1
  have hBtwo (w : V) (hw : w∈oddEffectiveFragile G c q) : (cutNbrs G w∩B).card=2 := by
    have hNH : cutNbrs G w⊆H := by
      intro v hv
      rcases hCov v with hvH|⟨i,rfl⟩|hvz
      · exact hvH
      · have hl2 : l i∈lowTwo G := him ▸ mem_image_of_mem l (mem_univ i)
        have hcN : c (x i)≠c (y i) := by
          rw [(highSide_mem.mp (hxA i)).2,(highSide_mem.mp (hyB i)).2]
          cases q <;> decide
        have hp := lowTwo_support_effective_outside_at_least_three G c hMax hl2 (hFragH w hw)
          (hL i) hcN (mem_cutNbrs.mp hv).symm
        rw [(highSide_mem.mp (mem_filter.mp hw).1).2] at hp
        have he := (mem_filter.mp hw).2
        omega
      · subst v
        have he := triangle_count_le_of_low_neighbors G w {z} (singleton_subset_iff.mpr hv)
        rw [hD w hw,sum_singleton,hLeaf,card_singleton,card_singleton] at he
        change triangleCount G w≤1 at he
        have hge := hCounts w (hFragH w hw)
        omega
    have hEq : cutNbrs G w∩B=cutNbrs G w\A := by
      ext t
      constructor
      · intro hh
        obtain ⟨htN,htB⟩ := mem_inter.mp hh
        exact mem_sdiff.mpr ⟨htN,fun htA=>Finset.disjoint_left.mp hAB htA htB⟩
      · intro hh
        obtain ⟨htN,htA⟩ := mem_sdiff.mp hh
        exact mem_inter.mpr ⟨htN,(mem_union.mp (hAHB.symm ▸ hNH htN)).resolve_left htA⟩
    rw [hEq]
    exact (mem_filter.mp hw).2
  have hT (w : V) (hw : w∈oddEffectiveFragile G c q) : triangleCount G w≤3 := by
    have h := triangleCount_le_choose_cutNbrs G w
    rw [hD w hw] at h
    exact h
  have hOrient : triangleCount G a=2 ∧ triangleCount G b=3 ∨
      triangleCount G b=2 ∧ triangleCount G a=3 := by
    have haL := hCounts a (hFragH a ha)
    have hbL := hCounts b (hFragH b hb)
    have haU := hT a ha
    have hbU := hT b hb
    have hne : triangleCount G a≠triangleCount G b := fun he=>hab
      (hInj (hFragH a ha) (hFragH b hb) he)
    omega
  obtain ⟨p,r,hpr,hKA⟩ := card_eq_two.mp (hBtwo a ha)
  obtain ⟨u,v,huv,hKB⟩ := card_eq_two.mp (hBtwo b hb)
  have hDis := odd_order33_t31_h29_two_ordinary_mark_sets_disjoint G hc hShape hn hh ht hF c
    hMax q hA hNoFour ha hb hab
  change Disjoint (cutNbrs G a∩B) (cutNbrs G b∩B) at hDis
  rw [hKA,hKB] at hDis
  rcases hOrient with ⟨ha2,hb3⟩|⟨hb2,ha3⟩
  · exact odd_order33_t31_h29_ordinary_disjoint_marks_impossible G hc hShape hn hh ht hF c
      hMax q hA hNoFour ha hb hab ha2 hb3 hpr huv hDis hKA hKB
  · exact odd_order33_t31_h29_ordinary_disjoint_marks_impossible G hc hShape hn hh ht hF c
      hMax q hA hNoFour hb ha hab.symm hb2 ha3 huv hpr hDis.symm hKB hKA

#print axioms odd_order33_t31_h29_maxcut_large_has_degree_four_fragile
end Wowii384b.Kernel
