
  have hNewTriple (i j : Fin 3) (hij : i≠j) (f sf k : V)
      (hfA : f∈A) (hsA : sf∈A) (hkB : k∈B)
      (hfI : f≠x i) (hfJ : f≠x j) (hsI : sf≠x i) (hsJ : sf≠x j)
      (hfS : G.Adj f sf) (hfK : G.Adj f k) (hsEq : cutNbrs G f∩A={sf})
      (hi : E i j ∨ G.Adj (x i) k) (hj : E j i ∨ G.Adj (x j) k) :
      ∀ w∈({f,x i,x j}:Finset V),
        2≤(cutNbrs G w\((B\{k})∪({f,x i,x j}:Finset V))).card := by
    let P := (B\{k})∪({f,x i,x j}:Finset V)
    have hkP : k∉P := by
      have hfM : k≠f := fun e=>hAOut hfA (e ▸ hkB)
      have hiM : k≠x i := fun e=>hAOut (hxA i) (e ▸ hkB)
      have hjM : k≠x j := fun e=>hAOut (hxA j) (e ▸ hkB)
      simp [P,hfM,hiM,hjM]
    have hNotP {w : V} (hw : w∈A) (hwf : w≠f) (hwi : w≠x i) (hwj : w≠x j) :
        w∉P := by simp [P,hAOut hw,hwf,hwi,hwj]
    have hLowNe (d : Fin 3) {w : V} (hw : w∈A) : l d≠w := fun e=>hlA d (e ▸ hw)
    have hLP (d : Fin 3) : l d∉P := by
      have h1 := hLowNe d hfA
      have h2 := hLowNe d (hxA i)
      have h3 := hLowNe d (hxA j)
      simp [P,hlB d,h1,h2,h3]
    have hGet (d e : Fin 3) (hd : d=i ∨ d=j) (heq : e=i ∨ e=j) (hne : d≠e)
        (hW : E d e ∨ G.Adj (x d) k) : 2≤(cutNbrs G (x d)\P).card := by
      rcases hW with ⟨w,hw⟩|hw
      · obtain ⟨hwe,hwM⟩ := mem_erase.mp hw
        obtain ⟨hwN,hwA⟩ := mem_inter.mp hwM
        have hwd := (mem_cutNbrs.mp hwN).ne.symm
        have hwa : w≠f := by
          intro h
          subst w
          have hSite : x d∈cutNbrs G f∩A :=
            mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hwN).symm,hxA d⟩
          have hds := mem_singleton.mp (hsEq ▸ hSite)
          exact hd.elim (fun e=>hsI (e ▸ hds).symm) (fun e=>hsJ (e ▸ hds).symm)
        have hwi : w≠x i := by
          rcases hd with rfl|hd
          · exact hwd
          · exact heq.elim (fun e=>e ▸ hwe) (fun h=>(hne (hd.trans h.symm)).elim)
        have hwj : w≠x j := by
          rcases hd with hd|rfl
          · exact heq.elim (fun h=>(hne (hd.trans h.symm)).elim) (fun e=>e ▸ hwe)
          · exact hwd
        exact overlap_count_two_witnesses G P (x d) (hLP d) (hNotP hwA hwa hwi hwj)
          (hLowNe d hwA) (hxl d) (mem_cutNbrs.mp hwN)
      · exact overlap_count_two_witnesses G P (x d) (hLP d) hkP
          (fun e=>hlB d (e ▸ hkB)) (hxl d) hw
    intro w hw
    rw [mem_insert,mem_insert,mem_singleton] at hw
    have hAc := overlap_count_two_witnesses G P f (hNotP hsA hfS.ne.symm hsI hsJ)
      hkP (fun e=>hAOut hsA (e ▸ hkB)) hfS hfK
    exact hw.elim (fun e=>e.symm ▸ hAc)
      (fun h=>h.elim (fun e=>e.symm ▸ hGet i j (Or.inl rfl) (Or.inr rfl) hij hi)
        (fun e=>e.symm ▸ hGet j i (Or.inr rfl) (Or.inl rfl) hij.symm hj))
  let mark := fun ε : Bool=>if ε then v else m
  have hmT (ε : Bool) : mark ε∈T := by cases ε <;> simp [mark,T]
  have hmB' (ε : Bool) : mark ε∈B := hTS (hmT ε)
  have hmK (ε : Bool) : mark ε∈K := by cases ε <;> simp [mark,K]
  have hOppAdj (ε : Bool) : G.Adj (mark (!ε)) (mark ε) := by
    cases ε
    · exact hmvAdj.symm
    · exact hmvAdj
  have hmAdjB (ε : Bool) : G.Adj b (mark ε) := by
    exact mem_cutNbrs.mp (mem_sdiff.mp (hbOut.symm ▸ hmT ε)).1
  have hKenum (ε : Bool) (z : V) (hz : z∈K) : z=mark ε ∨ z=mark (!ε) ∨ z=u := by
    have he : z=m ∨ z=u ∨ z=v := by simpa [K] using hz
    cases ε
    · exact he.elim (fun h=>Or.inl h)
        (fun h=>h.elim (fun hh=>Or.inr (Or.inr hh)) (fun hh=>Or.inr (Or.inl hh)))
    · exact he.elim (fun h=>Or.inr (Or.inl h))
        (fun h=>h.elim (fun hh=>Or.inr (Or.inr hh)) (fun hh=>Or.inl hh))
  have hFirst (i j : Fin 3) (ε : Bool) (hij : i≠j)
      (his : x i≠sb) (hjs : x j≠sb)
      (hi : E i j ∨ G.Adj (x i) (mark ε)) (hj : E j i ∨ G.Adj (x j) (mark ε)) :
      (cutNbrs G u\B).card=3 ∧ G.Adj u (x i) ∧ G.Adj u (x j) ∧ ¬G.Adj u (mark ε) := by
    have hNew := hNewTriple i j hij b sb (mark ε) hbA hsbA (hmB' ε)
      (hxb i).symm (hxb j).symm his.symm hjs.symm hbSb (hmAdjB ε) hsb hi hj
    apply odd_overlap_first_swap_forces_unpaired G B hF hBs
      (hAOut hbA) (hAOut (hxA i)) (hAOut (hxA j))
      (hxb i).symm (hxb j).symm (fun e=>hij (hx e)) (hmB' ε) hB3 ?_
      (hOppAdj ε) ?_ hub hNew
    · intro w hw hbk hbr hbu
      have hwK : w∉K := fun hh=>(hKenum ε w hh).elim hbk
        (fun he=>he.elim hbr hbu)
      exact ⟨(hRegNo w (mem_sdiff.mpr ⟨hw,hwK⟩)).2,
        fun h=>hNoCommon w (mem_sdiff.mpr ⟨hw,hwK⟩) i j hij h.1 h.2⟩
    · intro hi' hj'
      exact overlap_four_outside G B _ b sb (x i) (x j) hbSb.ne
        (hxb i).symm (hxb j).symm his.symm hjs.symm (fun e=>hij (hx e))
        (hAOut hbA) (hAOut hsbA) (hAOut (hxA i)) (hAOut (hxA j))
        (hmAdjB (!ε)).symm (mem_cutNbrs.mp (hsBT (hmT (!ε)))).symm hi' hj'
  have hWSub (i : Fin 3) : W i⊆K := inter_subset_right
  have hSubMiss (i : Fin 3) (ε : Bool) (h : ¬G.Adj (x i) (mark ε)) :
      W i⊆{u,mark (!ε)} := by
    intro w hw
    have he := hKenum ε w (hWSub i hw)
    have hn : w≠mark ε := fun e=>h (e ▸ mem_cutNbrs.mp (mem_inter.mp hw).1)
    rw [mem_insert,mem_singleton]
    exact (he.resolve_left hn).elim Or.inr Or.inl
  have hTwoEdges (h : ¬G.Adj u m ∨ ¬G.Adj u v) : (oddEdgePairs G K).card≤2 := by
    have hEq : K=({u}:Finset V)∪T := by
      ext w
      simp [K,T]
    have hDis : Disjoint ({u}:Finset V) T := by simp [T,hmu.symm,huv]
    have h0 : (oddEdgePairs G ({u}:Finset V)).card=0 :=
      Nat.eq_zero_of_le_zero ((odd_edgePairs_card_le_choose G _).trans_eq (by simp))
    have hS : (cutNbrs G u∩T).card≤1 := by
      rcases h with hm|hv
      · apply (card_le_card (show cutNbrs G u∩T⊆{v} from ?_)).trans_eq (card_singleton _)
        intro w hw
        have he : w=m ∨ w=v := by simpa [T] using (mem_inter.mp hw).2
        exact mem_singleton.mpr (he.resolve_left
          (fun e=>hm (e ▸ mem_cutNbrs.mp (mem_inter.mp hw).1)))
      · apply (card_le_card (show cutNbrs G u∩T⊆{m} from ?_)).trans_eq (card_singleton _)
        intro w hw
        have he : w=m ∨ w=v := by simpa [T] using (mem_inter.mp hw).2
        exact mem_singleton.mpr (he.resolve_right
          (fun e=>hv (e ▸ mem_cutNbrs.mp (mem_inter.mp hw).1)))
    rw [hEq,odd_edgePairs_card_union G _ _ hDis,h0,zero_add,sum_singleton,
      show (oddEdgePairs G T).card=(if G.Adj m v then 1 else 0) from odd_two_vertex_edgePairs_card G hmv,
      if_pos hmvAdj]
    omega
  have hEdgeSub {X Y : Finset V} (h : X⊆Y) : oddEdgePairs G X⊆oddEdgePairs G Y := by
    intro e he
    obtain ⟨p,t,hp,ht,had,rfl⟩ := (odd_mem_edgePairs G X e).mp he
    exact (odd_mem_edgePairs G Y _).mpr ⟨p,t,h hp,h ht,had,rfl⟩
  have hLinkedMissing (h : ¬G.Adj u m ∨ ¬G.Adj u v) (i : Fin 3) : (M i).Nonempty := by
    by_contra hn
    have hi := hIsoCap i (not_nonempty_iff_eq_empty.mp hn)
    have he := (card_le_card (hEdgeSub (hWSub i))).trans (hTwoEdges h)
    have h4 := hHighFour i
    omega
  have hIsFull (i : Fin 3) (hi : M i=∅) :
      triangleCount G (x i)=4 ∧ W i=K := by
    have hC := hIsoCap i hi
    have hKc := (card_le_card (hWSub i)).trans_eq hKC
    have hEdge := (odd_edgePairs_card_le_choose G (W i)).trans
      ((Nat.choose_le_choose 2 hKc).trans_eq (by decide : (3:ℕ).choose 2=3))
    have h4 := hHighFour i
    have hW3 : 3≤(W i).card := by
      by_contra hn
      have h1 := (odd_edgePairs_card_le_choose G (W i)).trans
        ((Nat.choose_le_choose 2 (by omega : (W i).card≤2)).trans_eq (by decide : (2:ℕ).choose 2=1))
      omega
    exact ⟨by omega,eq_of_subset_of_card_le (hWSub i) (hKC.symm ▸ hW3)⟩
  have hZeroEdgePair {X : Finset V} {r s : V} (h : X⊆{r,s}) (hn : ¬G.Adj r s) :
      (oddEdgePairs G X).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro P hp
    obtain ⟨p,t,hp,ht,had,_⟩ := (odd_mem_edgePairs G X P).mp hp
    have hp' : p=r ∨ p=s := by simpa using h hp
    have ht' : t=r ∨ t=s := by simpa using h ht
    rcases hp' with rfl|rfl <;> rcases ht' with rfl|rfl
    · exact had.ne rfl
    · exact hn had
    · exact hn had.symm
    · exact had.ne rfl
  have hSelect (hLink : ∀ i,(M i).Nonempty) :
      ∃ i j : Fin 3,i≠j ∧ x i≠sb ∧ x j≠sb := by
    by_cases hSb : ∃ i,x i=sb
    · obtain ⟨i,hi⟩ := hSb
      have hTwo : ∃ j d : Fin 3,j≠i ∧ d≠i ∧ j≠d := by fin_cases i <;> decide
      obtain ⟨j,d,hji,hdi,hjd⟩ := hTwo
      exact ⟨j,d,hjd,fun e=>hji (hx (e.trans hi.symm)),fun e=>hdi (hx (e.trans hi.symm))⟩
    · obtain ⟨i,j,hij,_,_⟩ := odd_three_linked_supports_have_eligible_pair G A x hx hLink
      exact ⟨i,j,hij,fun h=>hSb ⟨i,h⟩,fun h=>hSb ⟨j,h⟩⟩
  have hForced (i j : Fin 3) (ε : Bool) (hij : i≠j)
      (hLink : (M i).Nonempty) (hNo : ¬G.Adj u (mark (!ε))) :
      E i j ∨ G.Adj (x i) (mark ε) := by
    by_contra h
    have he := not_or.mp h
    have hC := hSoleCap i j hij (hSole i j hLink he.1)
    have hS := hSubMiss i ε he.2
    have hO := hZeroEdgePair hS hNo
    have hM := (card_le_card (inter_subset_right : cutNbrs G (x j)∩W i⊆W i)).trans
       ((card_le_card hS).trans ((card_insert_le u ({mark (!ε)}:Finset V)).trans_eq (by rw [card_singleton])))
    have h4 := hHighFour i
    omega
  have hOptions (i j : Fin 3) (hij : i≠j) (hLink : (M i).Nonempty) (hNo : ¬E i j) :
      G.Adj (x i) m ∨ G.Adj (x i) v := by
    by_contra h
    obtain ⟨hm,hv⟩ := not_or.mp h
    have hS : W i⊆{u} := by
      intro z hz
      have he : z=m ∨ z=u ∨ z=v := by simpa [K] using hWSub i hz
      have had := mem_cutNbrs.mp (mem_inter.mp hz).1
      exact mem_singleton.mpr ((he.resolve_left (fun e=>hm (e ▸ had))).resolve_right
        (fun e=>hv (e ▸ had)))
    have hC := hSoleCap i j hij (hSole i j hLink hNo)
    have hWc : (W i).card≤1 := (card_le_card hS).trans_eq (card_singleton _)
    have hEdge := (odd_edgePairs_card_le_choose G (W i)).trans_eq
      (Nat.choose_eq_zero_of_lt (by omega : (W i).card<2))
    have hM := card_le_card (inter_subset_right : cutNbrs G (x j)∩W i⊆W i)
    have h4 := hHighFour i
    omega
  have hTwoReq (i j : Fin 3) (ε : Bool) (hij : i≠j) (hLink : (M i).Nonempty)
      (hi : ¬E i j) (hmi : ¬G.Adj (x i) (mark ε))
      (hmj : ¬G.Adj (x j) (mark (!ε))) : False := by
    have hC := hSoleCap i j hij (hSole i j hLink hi)
    have hSi := hSubMiss i ε hmi
    have hWc : (W i).card≤2 := (card_le_card hSi).trans
      ((card_insert_le u _).trans_eq (by rw [card_singleton]))
    have hEi := (odd_edgePairs_card_le_choose G (W i)).trans
      ((Nat.choose_le_choose 2 hWc).trans_eq (by decide : (2:ℕ).choose 2=1))
    have hMix : cutNbrs G (x j)∩W i⊆{u} := by
      intro z hz
      have he := hSi (mem_inter.mp hz).2
      rw [mem_insert,mem_singleton] at he
      exact mem_singleton.mpr (he.resolve_right
        (fun h=>hmj (h ▸ mem_cutNbrs.mp (mem_inter.mp hz).1)))
    have hMixN := (card_le_card hMix).trans_eq (card_singleton u)
    have h4 := hHighFour i
    omega
  by_cases hum : G.Adj u m
  · by_cases huv' : G.Adj u v
    · by_cases hIs : ∃ i,M i=∅
      · obtain ⟨i,hi⟩ := hIs
        obtain ⟨h4,hW⟩ := hIsFull i hi
        have hiS : x i≠sb := by
          intro e
          have hc : b∈M i :=
            mem_inter.mpr ⟨mem_cutNbrs.mpr (e.symm ▸ hbSb.symm),hbA⟩
          simp [hi] at hc
        have hTwo : ∃ j d : Fin 3,j≠i ∧ d≠i ∧ j≠d := by fin_cases i <;> decide
        obtain ⟨j,d,hji,hdi,hjd⟩ := hTwo
        have hChoice : ∃ j : Fin 3,j≠i ∧ x j≠sb := by
          by_cases hh : x j=sb
          · exact ⟨d,hdi,fun e=>hjd (hx (hh.trans e.symm))⟩
          · exact ⟨j,hji,hh⟩
        obtain ⟨j,hji,hjs⟩ := hChoice
        have hjL : (M j).Nonempty := by
          by_contra hn
          have h' := (hIsFull j (not_nonempty_iff_eq_empty.mp hn)).1
          exact hji (hx (hInj (hxH j) (hxH i) (h'.trans h4.symm)))
        obtain ⟨z,hz⟩ := hjL
        have hNotXi : z≠x i := by
          intro e
          have Hx : x j∈M i :=
            mem_inter.mpr ⟨mem_cutNbrs.mpr (e ▸ (mem_cutNbrs.mp (mem_inter.mp hz).1).symm),hxA j⟩
          simp [hi] at Hx
        have hjE : E j i := ⟨z,mem_erase.mpr ⟨hNotXi,hz⟩⟩
        have hiM : G.Adj (x i) (mark false) :=
          mem_cutNbrs.mp (mem_inter.mp (hW.symm ▸ hmK false : mark false∈W i)).1
        exact (hFirst i j false hji.symm hiS hjs (Or.inr hiM) (Or.inl hjE)).2.2.2 hum
      · have hLink (i : Fin 3) : (M i).Nonempty := by
          by_contra h
          exact hIs ⟨i,not_nonempty_iff_eq_empty.mp h⟩
        obtain ⟨i,j,hij,his,hjs⟩ := hSelect hLink
        have hChoice : ∃ ε, (E i j ∨ G.Adj (x i) (mark ε)) ∧
            (E j i ∨ G.Adj (x j) (mark ε)) := by
          by_cases h0 : (E i j ∨ G.Adj (x i) m) ∧ (E j i ∨ G.Adj (x j) m)
          · exact ⟨false,h0⟩
          have hn := not_and_or.mp h0
          rcases hn with hn|hn
          · obtain ⟨hiE,him⟩ := not_or.mp hn
            have hiv := (hOptions i j hij (hLink i) hiE).resolve_left him
            have hjv : G.Adj (x j) v := by
              by_contra h
              exact hTwoReq i j false hij (hLink i) hiE him h
            exact ⟨true,Or.inr hiv,Or.inr hjv⟩
          · obtain ⟨hjE,hjm⟩ := not_or.mp hn
            have hjv := (hOptions j i hij.symm (hLink j) hjE).resolve_left hjm
            have hiv : G.Adj (x i) v := by
              by_contra h
              exact hTwoReq j i false hij.symm (hLink j) hjE hjm h
            exact ⟨true,Or.inr hiv,Or.inr hjv⟩
        obtain ⟨ε,hi,hj⟩ := hChoice
        have hA := (hFirst i j ε hij his hjs hi hj).2.2.2
        cases ε
        · exact hA hum
        · exact hA huv'
    · have hLink := hLinkedMissing (Or.inr huv')
      obtain ⟨i,j,hij,his,hjs⟩ := hSelect hLink
      exact (hFirst i j false hij his hjs
        (hForced i j false hij (hLink i) huv') (hForced j i false hij.symm (hLink j) huv')).2.2.2 hum
  · by_cases huv' : G.Adj u v
    · have hLink := hLinkedMissing (Or.inl hum)
      obtain ⟨i,j,hij,his,hjs⟩ := hSelect hLink
      exact (hFirst i j true hij his hjs
        (hForced i j true hij (hLink i) hum) (hForced j i true hij.symm (hLink j) hum)).2.2.2 huv'
    · have hLink := hLinkedMissing (Or.inl hum)
      have huSa : G.Adj u sa := (mem_cutNbrs.mp (hsaU
        ((fun hh=>hum hh.symm) : ¬G.Adj m u) (by simp [U]))).symm
      have hmSa : G.Adj m sa := (mem_cutNbrs.mp (hsaU
        ((fun hh=>hum hh.symm) : ¬G.Adj m u) (by simp [U]))).symm
      have hFirstNoU (i j : Fin 3) (hij : i≠j) (his : x i≠sb) (hjs : x j≠sb) :
          (cutNbrs G u\B).card=3 ∧ G.Adj u (x i) ∧ G.Adj u (x j) :=
        let H := hFirst i j false hij his hjs
          (hForced i j false hij (hLink i) huv') (hForced j i false hij.symm (hLink j) huv')
        ⟨H.1,H.2.1,H.2.2.1⟩
      have hMateIn (i j : Fin 3) (hij : i≠j) (his : x i≠sb) (hjs : x j≠sb) :
          sa=x i ∨ sa=x j := by
        by_contra hNo
        obtain ⟨hni,hnj⟩ := not_or.mp hNo
        obtain ⟨h3,hi,hj⟩ := hFirstNoU i j hij his hjs
        have h4 := overlap_four_outside G B u a sa (x i) (x j) hbSa.ne
          (hxa i).symm (hxa j).symm hni hnj (fun e=>hij (hx e))
          (hAOut haA) (hAOut hsaA) (hAOut (hxA i)) (hAOut (hxA j)) hua huSa hi hj
        omega
      have hAvoid (w : V) : ∃ i j : Fin 3,i≠j ∧ x i≠w ∧ x j≠w := by
        by_cases hh : ∃ d,x d=w
        · obtain ⟨d,he⟩ := hh
          have hTwo : ∃ j k : Fin 3,j≠d ∧ k≠d ∧ j≠k := by fin_cases d <;> decide
          obtain ⟨i,j,hid,hjd,hij⟩ := hTwo
          exact ⟨i,j,hij,fun e=>hid (hx (e.trans he.symm)),fun e=>hjd (hx (e.trans he.symm))⟩
        · exact ⟨0,1,by decide,fun e=>hh ⟨0,e⟩,fun e=>hh ⟨1,e⟩⟩
      obtain ⟨d,e,hde,hdsa,hesa⟩ := hAvoid sa
      have hSB : ∃ ib : Fin 3,x ib=sb ∧ x ib≠sa := by
        by_contra h
        have hd : x d≠sb := fun he=>h ⟨d,he,hdsa⟩
        have he : x e≠sb := fun hh=>h ⟨e,hh,hesa⟩
        exact (hMateIn d e hde hd he).elim (fun he=>hdsa he.symm) (fun he=>hesa he.symm)
      obtain ⟨ib,hib,hisAB⟩ := hSB
      obtain ⟨d',e',hd'e',hds,hes⟩ := hAvoid sb
      have hSA : ∃ ia : Fin 3,x ia=sa := by
        exact (hMateIn d' e' hd'e' hds hes).elim (fun he=>⟨d',he.symm⟩)
          (fun he=>⟨e',he.symm⟩)
      obtain ⟨ia,hia⟩ := hSA
      have hiaib : ia≠ib := fun e=>hisAB (e ▸ hia)
      have hThird : ∃ t : Fin 3,t≠ia ∧ t≠ib := by
        fin_cases ia <;> fin_cases ib <;> first | contradiction | decide
      obtain ⟨t,htia,htib⟩ := hThird
      have htsA : x t≠sa := fun e=>htia (hx (e.trans hia.symm))
      have htsB : x t≠sb := fun e=>htib (hx (e.trans hib.symm))
      have hiasB : x ia≠sb := fun e=>hiaib (hx (e.trans hib.symm))
      have hIAT : x ia≠x t := fun e=>htia (hx e).symm
      have hIBT : x ib≠x t := fun e=>htib (hx e).symm
      have hIaIb : x ia≠x ib := fun e=>hiaib (hx e)
      obtain ⟨hu3,huaSite,hut⟩ := hFirstNoU ia t htia.symm hiasB htsB
      have haUN : cutNbrs G u\B={a,x ia,x t} := by
        symm
        apply eq_of_subset_of_card_le
        · intro w hw
          rw [mem_insert,mem_insert,mem_singleton] at hw
          rcases hw with rfl|rfl|rfl
          · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hua,hAOut haA⟩
          · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr huaSite,hAOut (hxA ia)⟩
          · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hut,hAOut (hxA t)⟩
        · rw [hu3]
          simp [(hxa ia).symm,(hxa t).symm,hIAT]
      have hBE : E ib t := by
        have had : G.Adj (x ib) b := hib.symm ▸ hbSb.symm
        exact ⟨b,mem_erase.mpr ⟨(hxb t).symm,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hbA⟩⟩⟩
      let R : Finset V := {a,x ib,x t}
      let P := (B\{u})∪R
      have hNew := hNewTriple ib t htib.symm a sa u haA hsaA huB
        (hxa ib).symm (hxa t).symm hisAB.symm htsA.symm hbSa hua.symm hsa
        (Or.inl hBE) (Or.inr hut.symm)
      have hRD : Disjoint B R := Finset.disjoint_left.mpr (by
        intro w hw hwr
        have he : w=a ∨ w=x ib ∨ w=x t := by simpa [R] using hwr
        exact he.elim (fun e=>hAOut haA (e ▸ hw))
          (fun h=>h.elim (fun e=>hAOut (hxA ib) (e ▸ hw)) (fun e=>hAOut (hxA t) (e ▸ hw))))
      have hRC : R.card=3 := by
        simp [R,(hxa ib).symm,(hxa t).symm,hIBT]
      obtain ⟨w,hw,hBad⟩ := odd_retain_one_add_three_some_old_row_failure G B R hF hBs hRD hRC huB hNew
      have hwB := (mem_sdiff.mp hw).1
      have hW3 := hB3 w hwB
      have hwU : w≠u := fun e=>(mem_sdiff.mp hw).2 (mem_singleton.mpr e)
      have hwV : w=v := by
        by_contra hnv
        by_cases hM : w=m
        · subst w
          have h0 : b∉P := by
            simp [P,R,hAOut hbA,hab.symm,(hxb ib).symm,(hxb t).symm]
          have h1 : sa∉P := by
            simp [P,R,hAOut hsaA,hbSa.ne.symm,hisAB.symm,htsA.symm]
          have h2 := overlap_count_two_witnesses G P m h0 h1 hsaB.symm hmbAdj hmSa
          have hEq := odd_retain_one_add_pool_exact_row G B R huB
            (fun h=>Finset.disjoint_left.mp hRD huB h) m
          change (cutNbrs G m\P).card+_=_ at hEq
          omega
        · have hReg : w∉K := by simp [K,hM,hwU,hnv]
          have hnA := (hRegNo w (mem_sdiff.mpr ⟨hwB,hReg⟩)).1
          have hnP : ¬(G.Adj w (x ib)∧G.Adj w (x t)) :=
            fun h=>hNoCommon w (mem_sdiff.mpr ⟨hwB,hReg⟩) ib t htib.symm h.1 h.2
          have hLose := overlap_loss_regular G B w a (x ib) (x t) hnA hnP
          change ((cutNbrs G w\B)∩R).card≤1 at hLose
          omega
      subst w
      have hVL := overlap_loss_le_two G B v a (x ib) (x t) (Or.inl hva)
      change ((cutNbrs G v\B)∩R).card≤2 at hVL
      have hv3 : (cutNbrs G v\B).card=3 := by omega
      have hvt : G.Adj v (x ib) ∧ G.Adj v (x t) := by
        by_contra hn
        have hL := overlap_loss_regular G B v a (x ib) (x t) hva hn
        change ((cutNbrs G v\B)∩R).card≤1 at hL
        omega
      have hbVN : cutNbrs G v\B={b,x ib,x t} := by
        symm
        apply eq_of_subset_of_card_le
        · intro w hw
          rw [mem_insert,mem_insert,mem_singleton] at hw
          rcases hw with rfl|rfl|rfl
          · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvb,hAOut hbA⟩
          · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvt.1,hAOut (hxA ib)⟩
          · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvt.2,hAOut (hxA t)⟩
        · rw [hv3]
          simp [(hxb ib).symm,(hxb t).symm,hIBT]
      have hPairNew (i j : Fin 3) (f : V) (hf : f∈A) (hfi : f≠x i) (hfj : f≠x j)
          (hAd : G.Adj (x i) f) : 1<((cutNbrs G (x i)\B)\({x i,x j}:Finset V)).card := by
        have hli : l i≠x i := fun e=>hlA i (e ▸ hxA i)
        have hlj : l i≠x j := fun e=>hlA i (e ▸ hxA j)
        exact one_lt_card.mpr ⟨f,mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr hAd,hAOut hf⟩,by simp [hfi,hfj]⟩,
          l i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr (hxl i),hlB i⟩,by simp [hli,hlj]⟩,
          fun e=>hlA i (e ▸ hf)⟩
      obtain ⟨z,hzB,hz3,hzia,hzib⟩ := odd_eligible_pair_requires_original_three G B hBO hBs hF
        (hAOut (hxA ia)) (hAOut (hxA ib)) (fun e=>hiaib (hx e))
        (by
          intro z hz
          rw [mem_insert,mem_singleton] at hz
          rcases hz with rfl|rfl
          · exact hPairNew ia ib a haA (hxa ia).symm (hxa ib).symm (hia.symm ▸ hbSa.symm)
          · rw [Finset.pair_comm]
            exact hPairNew ib ia b hbA (hxb ib).symm (hxb ia).symm (hib.symm ▸ hbSb.symm))
        (fun w hw he=>by have h:=hB3 w hw; omega)
      have hzK : z∈K := by
        by_contra hn
        exact hNoCommon z (mem_sdiff.mpr ⟨hzB,hn⟩) ia ib hiaib hzia hzib
      have hzCase : z=m ∨ z=u ∨ z=v := by simpa [K] using hzK
      rcases hzCase with he|he|he
      · subst z
        have h4 := overlap_four_outside G B m a b (x ia) (x ib)
          hab (hxa ia).symm (hxa ib).symm (hxb ia).symm (hxb ib).symm
          (fun e=>hiaib (hx e)) (hAOut haA) (hAOut hbA) (hAOut (hxA ia)) (hAOut (hxA ib))
          hmaAdj hmbAdj hzia hzib
        omega
      · subst z
        have hmem := haUN ▸ (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hzib,hAOut (hxA ib)⟩ :
          x ib∈cutNbrs G u\B)
        simp [hxa ib,hIaIb.symm,hIBT] at hmem
      · subst z
        have hmem := hbVN ▸ (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hzia,hAOut (hxA ia)⟩ :
          x ia∈cutNbrs G v\B)
        simp [hxb ia,hIaIb,hIAT] at hmem

#print axioms odd_order33_t31_h29_two_ordinary_single_overlap_impossible

/-- The two ordinary fragiles in the larger high side have disjoint neighbor
sets on the smaller high side: both possible types of overlap are excluded. -/
theorem odd_order33_t31_h29_two_ordinary_mark_sets_disjoint
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ f∈oddEffectiveFragile G c q,(cutNbrs G f).card≠4)
    {a b : V} (ha : a∈oddEffectiveFragile G c q) (hb : b∈oddEffectiveFragile G c q)
    (hab : a≠b) :
    Disjoint (cutNbrs G a∩highSide G c (!q)) (cutNbrs G b∩highSide G c (!q)) := by
  classical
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
  apply Finset.disjoint_left.mpr
  intro m hmA hmB
  let KA := cutNbrs G a∩B
  let KB := cutNbrs G b∩B
  have hNe : KA≠KB := odd_order33_t31_h29_two_ordinary_mark_sets_differ G hc hShape
    hn hh ht hF c hMax q hA hNoFour ha hb hab
  have hMA : m∈KA := hmA
  have hMB : m∈KB := hmB
  have heA : (KA.erase m).card=1 := by rw [card_erase_of_mem hMA,hBtwo a ha]
  have heB : (KB.erase m).card=1 := by rw [card_erase_of_mem hMB,hBtwo b hb]
  obtain ⟨u,hu⟩ := card_eq_one.mp heA
  obtain ⟨v,hv⟩ := card_eq_one.mp heB
  have hKA : KA={m,u} := by rw [←insert_erase hMA,hu]
  have hKB : KB={m,v} := by rw [←insert_erase hMB,hv]
  have hmu : m≠u := fun e=>notMem_erase m KA
    (e.symm ▸ (hu.symm ▸ mem_singleton_self u : u∈KA.erase m))
  have hmv : m≠v := fun e=>notMem_erase m KB
    (e.symm ▸ (hv.symm ▸ mem_singleton_self v : v∈KB.erase m))
  have huv : u≠v := by
    intro he
    apply hNe
    rw [hKA,hKB,he]
  rcases hOrient with ⟨ha2,hb3⟩|⟨hb2,ha3⟩
  · exact odd_order33_t31_h29_two_ordinary_single_overlap_impossible G hc hShape hn hh ht hF c
      hMax q hA hNoFour ha hb hab ha2 hb3 hmu hmv huv hKA hKB
  · exact odd_order33_t31_h29_two_ordinary_single_overlap_impossible G hc hShape hn hh ht hF c
      hMax q hA hNoFour hb ha hab.symm hb2 ha3 hmv hmu huv.symm hKB hKA

#print axioms odd_order33_t31_h29_two_ordinary_mark_sets_disjoint
end Wowii384b.Kernel
