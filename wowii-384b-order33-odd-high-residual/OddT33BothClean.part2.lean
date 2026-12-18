theorem t33lo_pair_forces_blocker_with_retained_supports
    (G : SimpleGraph V) (A : Finset V) (hF : Fails G)
    (hSize : A.card + 1 = ((countSet G).card+1)/2)
    {x y l b d : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hl : l ∉ A) (hb : b ∉ A) (hd : d ∉ A)
    (hlb : l ≠ b) (hld : l ≠ d) (hbd : b ≠ d)
    (hL : cutNbrs G l = {x,y})
    (hRows : ∀ w ∈ A, 3 ≤ ((cutNbrs G w) \ A).card)
    (hFresh : ∀ v ∈ ({b,d} : Finset V), ∃ s t : V,
      s ∉ A \ {x,y} ∧ t ∉ A \ {x,y} ∧ s ∉ ({l,b,d} : Finset V) ∧
      t ∉ ({l,b,d} : Finset V) ∧ s ≠ t ∧ G.Adj v s ∧ G.Adj v t) :
    ∃ w ∈ A \ {x,y}, ((cutNbrs G w) \ A).card = 3 ∧ G.Adj w b ∧ G.Adj w d := by
  by_contra hNo
  let R : Finset V := {x,y}
  let L : Finset V := {l,b,d}
  let S := (A \ R) ∪ L
  have hD : Disjoint (A \ R) L := by
    apply Finset.disjoint_left.mpr
    intro v hv hV
    rcases (by simpa [L] using hV : v=l ∨ v=b ∨ v=d) with rfl | rfl | rfl
    · exact hl (mem_sdiff.mp hv).1
    · exact hb (mem_sdiff.mp hv).1
    · exact hd (mem_sdiff.mp hv).1
  have hR : R ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  have hRc : R.card = 2 := by simp [R,hxy]
  have hLc : L.card = 3 := by simp [L,hlb,hld,hbd]
  have hS : S.card = A.card + 1 := by
    change ((A \ R) ∪ L).card = _
    rw [card_union_of_disjoint hD,card_sdiff_of_subset hR,hRc,hLc]
    have h := card_le_card hR
    omega
  have hCan : CanOmit G S := by
    intro w hw
    rcases mem_union.mp hw with hwA | hwL
    · let U := cutNbrs G w \ A
      let Q : Finset V := {b,d}
      have hWl : ¬G.Adj w l := by
        intro h
        have hn := mem_cutNbrs.mpr h.symm
        rw [hL] at hn
        exact (mem_sdiff.mp hwA).2 hn
      have hThree := hRows w (mem_sdiff.mp hwA).1
      have hQ : Q.card = 2 := by simp [Q,hbd]
      have hUp : (Q ∩ U).card ≤ 2 := (card_le_card inter_subset_left).trans_eq hQ
      have hCard : 1 < (U \ Q).card := by
        rw [card_sdiff]
        change 3 ≤ U.card at hThree
        by_cases hExact : U.card = 3
        · have hM : (Q ∩ U).card ≤ 1 := by
            by_contra hBad
            have he : Q ∩ U = Q := eq_of_subset_of_card_le inter_subset_left (by omega)
            have hsub : Q ⊆ U := he ▸ inter_subset_right
            exact hNo ⟨w,hwA,hExact,mem_cutNbrs.mp (mem_sdiff.mp (hsub (mem_insert_self _ _))).1,
              mem_cutNbrs.mp (mem_sdiff.mp (hsub (mem_insert_of_mem (mem_singleton_self _)))).1⟩
          omega
        · omega
      obtain ⟨a,ha,a',ha',hne⟩ := one_lt_card.mp hCard
      have keep {v : V} (hv : v ∈ U \ Q) : v ∉ S ∧ G.Adj w v := by
        obtain ⟨hvU,hvq⟩ := mem_sdiff.mp hv
        obtain ⟨hva,hvn⟩ := mem_sdiff.mp hvU
        refine ⟨?_,mem_cutNbrs.mp hva⟩
        intro hmt
        rcases mem_union.mp hmt with h | h
        · exact hvn (mem_sdiff.mp h).1
        · rcases (by simpa [L] using h : v=l ∨ v=b ∨ v=d) with rfl | rfl | rfl
          · exact hWl (mem_cutNbrs.mp hva)
          · exact hvq (mem_insert_self _ _)
          · exact hvq (mem_insert_of_mem (mem_singleton_self _))
      exact ⟨a,a',(keep ha).1,(keep ha').1,hne,(keep ha).2,(keep ha').2⟩
    · by_cases h : w=l
      · subst w
        have hxS : x ∉ S := by
          have h1 : x ≠ l := fun h=>hl (h ▸ hx)
          have h2 : x ≠ b := fun h=>hb (h ▸ hx)
          have h3 : x ≠ d := fun h=>hd (h ▸ hx)
          simp [S,R,L,h1,h2,h3]
        have hyS : y ∉ S := by
          have h1 : y ≠ l := fun h=>hl (h ▸ hy)
          have h2 : y ≠ b := fun h=>hb (h ▸ hy)
          have h3 : y ≠ d := fun h=>hd (h ▸ hy)
          simp [S,R,L,h1,h2,h3]
        exact ⟨x,y,hxS,hyS,hxy,mem_cutNbrs.mp (by simp [hL]),mem_cutNbrs.mp (by simp [hL])⟩
      · have hwQ : w ∈ ({b,d}:Finset V) := (mem_insert.mp hwL).resolve_left h
        obtain ⟨p,t,hp,ht,hpL,htL,hpt,hwp,hwt⟩ := hFresh w hwQ
        exact ⟨p,t,fun h=> (mem_union.mp h).elim hp hpL,
          fun h=> (mem_union.mp h).elim ht htL,hpt,hwp,hwt⟩
  exact hF ⟨S,hCan,by omega⟩

theorem t33lo_cap_pair_cover (G : SimpleGraph V) (Q R A : Finset V)
    (hDeg : ∀ b ∈ Q, (cutNbrs G b ∩ Q).card ≤ 1) (hR : R.card ≤ 3)
    (hRC : ∀ r ∈ R, ((cutNbrs G r) \ A).card=3)
    (hQ : Disjoint A Q)
    (hBlock : ∀ b ∈ Q, ∀ d ∈ Q, b ≠ d → ¬G.Adj b d →
      ∃ r ∈ R, G.Adj r b ∧ G.Adj r d) :
    Q.card ≤ 5 := by
  classical
  let C := fun r => (cutNbrs G r \ A).powersetCard 2
  have hS : Q.powersetCard 2 ⊆ adjacentPairFamily G Q ∪ R.biUnion C := by
    intro p hp
    obtain ⟨hpQ,hpc⟩ := mem_powersetCard.mp hp
    obtain ⟨b,d,hbd,rfl⟩ := card_eq_two.mp hpc
    by_cases had : G.Adj b d
    · apply mem_union_left
      refine mem_filter.mpr ⟨hp,?_⟩
      intro u hu v hv hn
      simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · contradiction
      · exact had
      · exact had.symm
      · contradiction
    · have hb := hpQ (mem_insert_self _ _)
      have hd := hpQ (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨r,hr,hrb,hrd⟩ := hBlock b hb d hd hbd had
      apply mem_union_right
      exact mem_biUnion.mpr ⟨r,hr,mem_powersetCard.mpr ⟨
        insert_subset (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hrb,fun h=>disjoint_left.mp hQ h hb⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hrd,fun h=>disjoint_left.mp hQ h hd⟩)),hpc⟩⟩
  have hSum : (R.biUnion C).card ≤ 9 := by
    refine card_biUnion_le.trans ?_
    have hD (r : V) (hr : r ∈ R) : (C r).card = 3 := by
      change (((cutNbrs G r) \ A).powersetCard 2).card = 3
      rw [card_powersetCard,hRC r hr]
      decide
    rw [sum_const_nat hD]
    omega
  have hP := (card_le_card hS).trans (card_union_le _ _)
  rw [card_powersetCard] at hP
  have hH := adjacent_pairs_card_le_half G Q hDeg
  have hNum : Q.card.choose 2 ≤ Q.card/2+9 := by omega
  have hRec : Q.card.choose 2 = Q.card * (Q.card - 1) / 2 := Nat.choose_two_right _
  rw [hRec] at hNum
  by_contra hh
  have h6 : 6 ≤ Q.card := by omega
  have hy := Nat.mul_le_mul_left Q.card (show 5 ≤ Q.card - 1 by omega)
  omega


private theorem t33lo_triangle_exact_opposite (G : SimpleGraph V) (A B : Finset V)
    (v : V) (hv : v ∈ A) (k : ℕ)
    (hDeg : (cutNbrs G v ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj v a → ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G v ≤ (adjacentPairFamily G (cutNbrs G v ∩ B)).card + k +
      ∑ z ∈ (cutNbrs G v \ (A ∪ B)), ((cutNbrs G z).card - 1) := by
  classical
  let H := A ∪ B
  let J := highRestrictionGraph G H
  have hvH : v ∈ H := mem_union_left _ hv
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT => (erase_subset _ _).trans (t33lo_tri_restricted_subset G H hT))
    (by rw [t33lo_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33lo_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33lo_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right),
    t33lo_restricted_cut_inter G H B v hvH subset_union_right] at hGeom
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right hGeom _)

private theorem t33lo_match_subset (G : SimpleGraph V) {A S : Finset V}
    (hSub : S ⊆ A) (hM : ∀ v ∈ A, (cutNbrs G v ∩ A).card ≤ 1) :
    ∀ v ∈ S, (cutNbrs G v ∩ S).card ≤ 1 := by
  intro v hv
  exact (card_le_card (inter_subset_inter (fun _ h=>h) hSub)).trans (hM v (hSub hv))

theorem t33lo_both_clean_forces_split
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card)
    {l x y : V} (hl : l ∈ lowTwo G) (hx : x ∈ highSide G c q)
    (hy : y ∈ highSide G c q) (hxy : x ≠ y) (hL : cutNbrs G l = {x,y}) : False := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let M : Finset V := {x,y}
  let A' := A \ M
  have hAB : A ∪ B = H := highSides_union G c q
  have hBA : B ∪ A = H := by rw [union_comm,hAB]
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hCA : A.card = 16 := hBig
  have hCH : H.card = 31 := hh
  have hCB : B.card = 15 := by
    have h := highSide_card_add G c q
    change A.card + B.card = H.card at h
    omega
  have hM : M ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  have hMc : M.card = 2 := by simp [M,hxy]
  have hCleanRow (v : V) (hv : v ∈ A) : 3 ≤ (cutNbrs G v \ A).card := hCleanA v hv
  have hOutsideA {v : V} (hv : v ∈ B) : v ∉ A := fun h=>disjoint_left.mp hDis h hv
  have hOutsideB {v : V} (hv : v ∈ A) : v ∉ B := fun h=>disjoint_left.mp hDis hv h
  have hlH : l ∉ H := by
    intro h
    have h1 := mem_highVertices.mp h
    have h2 := mem_lowTwo.mp hl
    omega
  have hlA : l ∉ A := fun h=> hlH (highSide_mem.mp h).1
  have hlB : l ∉ B := fun h=> hlH (highSide_mem.mp h).1
  have hNoL {a : V} (ha : a ∉ M) : ¬G.Adj a l := by
    intro h
    have he := mem_cutNbrs.mpr h.symm
    rw [hL] at he
    exact ha he
  have hBL {b : V} (hb : b ∈ B) : ¬G.Adj b l := hNoL (fun h=>hOutsideA hb (hM h))
  have hBMatch (v : V) (hv : v ∈ B) : (cutNbrs G v ∩ B).card ≤ 1 :=
    t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hv
  let T := insert l B
  have hTc : T.card = 16 := by rw [card_insert_of_notMem hlB,hCB]
  have hTB : CanOmit G T := by
    intro v hv
    rcases mem_insert.mp hv with he | hv
    · subst v
      exact ⟨x,y,by simp [T,hOutsideB hx,show x ≠ l from fun e=>hlA (e ▸ hx)],
        by simp [T,hOutsideB hy,show y ≠ l from fun e=>hlA (e ▸ hy)],hxy,
        mem_cutNbrs.mp (by simp [hL]),mem_cutNbrs.mp (by simp [hL])⟩
    · obtain ⟨a,b,ha,hb,hab,haA,hbA⟩ := highSide_omit G c hMax (!q) v hv
      have hKeep (z : V) (hz : z ∉ B) (hzA : G.Adj v z) : z ∉ T := by
        intro ht
        exact (mem_insert.mp ht).elim (fun e=>hBL hv (e ▸ hzA)) hz
      exact ⟨a,b,hKeep a ha haA,hKeep b hb hbA,hab,haA,hbA⟩
  have hAreg (v : V) (hv : v ∈ A') : (cutNbrs G v ∩ A).card ≤ 1 := by
    by_contra hneg
    obtain ⟨u,hu,w,hw,huw⟩ := one_lt_card.mp
      (show 1 < (cutNbrs G v ∩ A).card by omega)
    have hAnT (a : V) (ha : a ∈ A) : a ∉ T := by simp [T,hOutsideB ha,show a ≠ l from fun e=>hlA (e ▸ ha)]
    have hRows (a : V) (ha : a ∈ T) (hAv : G.Adj a v) :
        3 ≤ (cutNbrs G a \ T).card := by
      rcases mem_insert.mp ha with rfl | ha
      · exact (hNoL (mem_sdiff.mp hv).2 hAv.symm).elim
      · have he : cutNbrs G a \ T = cutNbrs G a \ B := by
          ext b
          rw [mem_sdiff,mem_sdiff]
          exact ⟨fun ⟨h1,h2⟩=>⟨h1,fun ht=>h2 (mem_insert_of_mem ht)⟩,
            fun ⟨h1,h2⟩=>⟨h1,fun ht=>(mem_insert.mp ht).elim
              (fun e=>hBL ha (e ▸ mem_cutNbrs.mp h1)) h2⟩⟩
        rw [he]
        exact hCleanB a ha
    exact odd_regular_add_one_failure G T hTB hF (by rw [hTc,ht])
      (hAnT v (mem_sdiff.mp hv).1)
      (hAnT u (mem_inter.mp hu).2) (hAnT w (mem_inter.mp hw).2)
      (mem_cutNbrs.mp (mem_inter.mp hu).1).ne.symm (mem_cutNbrs.mp (mem_inter.mp hw).1).ne.symm
      huw (mem_cutNbrs.mp (mem_inter.mp hu).1) (mem_cutNbrs.mp (mem_inter.mp hw).1) hRows
  have hAprimeMatch : ∀ v ∈ A', (cutNbrs G v ∩ A').card ≤ 1 := by
    intro v hv
    exact (card_le_card (inter_subset_inter (fun _ h=>h) sdiff_subset)).trans (hAreg v hv)
  have hAEdge : (adjacentPairFamily G A).card ≤ 15 := by
    have hCharge := adjacentPairFamily_card_le_charged_edges G A M A'
      (fun r hr hm=>hAreg r (mem_sdiff.mpr ⟨hr,hm⟩)) (fun r hr hm _=>mem_sdiff.mpr ⟨hr,hm⟩)
    have h1 := card_le_card (s := adjacentPairFamily G M) (t := M.powersetCard 2) (filter_subset _ _)
    rw [card_powersetCard] at h1
    rw [hMc] at h1
    have h1' : (adjacentPairFamily G M).card ≤ 1 := by simpa using h1
    have hAc : A'.card = 14 := by change (A \ M).card = _; rw [card_sdiff_of_subset hM,hCA,hMc]
    omega
  obtain ⟨hZero,hLower,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hZCount,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hLowEq : lowTwo G = {l} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr hl
    · rw [card_singleton]
      omega
  have hCover (a : V) : a ∈ H ∨ a=l ∨ a=z := by
    rcases hCover0 a with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [hLowEq] using h))
    · exact Or.inr (Or.inr h)
  have hLowZero (v : V) (h : ¬G.Adj v l) :
      (∑ u ∈ (cutNbrs G v \ H),((cutNbrs G u).card-1)) ≤ 0 :=
    t33lo_triangle_low_sum_bound G H hl hZ hCover v 0 (fun h'=>False.elim (h (mem_cutNbrs.mp h')))
  have hAlight (v : V) (hv : v ∈ A') : triangleCount G v ≤ 22 := by
    have hCap := t33lo_triangle_local_bound G A B v (mem_sdiff.mp hv).1 15 (hAreg v hv)
      (fun a _ _=> (card_le_card inter_subset_right).trans_eq hCB)
    rw [hAB] at hCap
    have hBe := adjacent_pairs_card_le_half G B hBMatch
    have hLow := hLowZero v (hNoL (mem_sdiff.mp hv).2)
    omega
  let R := A'.filter (fun v => (cutNbrs G v \ A).card=3)
  have hR3 {v : V} (hv : v ∈ R) : (cutNbrs G v \ A).card=3 := (mem_filter.mp hv).2
  have hRLight (v : V) (hv : v ∈ R) : triangleCount G v ≤ 4 := by
    have hvA' := (mem_filter.mp hv).1
    let C := cutNbrs G v ∩ B
    have hSub : C ⊆ cutNbrs G v \ A := fun a ha=>
      mem_sdiff.mpr ⟨(mem_inter.mp ha).1,hOutsideA (mem_inter.mp ha).2⟩
    have hC := (card_le_card hSub).trans_eq (hR3 hv)
    have hCC (a : V) (ha : a ∈ A) (had : G.Adj v a) :
        ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ 3 :=
      (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hu).1).1,(mem_inter.mp hu).2⟩ : _ ⊆ C)).trans hC
    have hCap := t33lo_triangle_exact_opposite G A B v (mem_sdiff.mp hvA').1 3 (hAreg v hvA') hCC
    rw [hAB] at hCap
    have hE := adjacent_pairs_card_le_half G C (t33lo_match_subset G inter_subset_right hBMatch)
    have hLow := hLowZero v (hNoL (mem_sdiff.mp hvA').2)
    change triangleCount G v ≤ (adjacentPairFamily G C).card + 3 + _ at hCap
    omega
  have hRcap : R.card ≤ 3 := by
    have hRH : R ⊆ H := fun v hv=>(highSide_mem.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
    have hS : R.image (triangleCount G) ⊆ Finset.Icc 2 4 := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr ⟨hLower v (hRH hv),hRLight v hv⟩
    have h := card_le_card hS
    rw [card_image_of_injOn (hInj.mono hRH)] at h
    exact h.trans_eq (by decide)
  let Q := B.filter (fun b => (G.Adj b x ∧ G.Adj b y) ∨
    ((G.Adj b x ∨ G.Adj b y) ∧ (cutNbrs G b ∩ B).Nonempty))
  have hQB : Q ⊆ B := filter_subset _ _
  have hQcap : Q.card ≤ 5 := by
    apply t33lo_cap_pair_cover G Q R A (t33lo_match_subset G hQB hBMatch) hRcap
      (fun r hr=>hR3 hr) (hDis.mono_right hQB)
    intro b hb d hd hbd hNot
    obtain ⟨v,hv,hvRows,hvb,hvd⟩ := t33lo_pair_forces_blocker_with_retained_supports G A hF
      (by rw [hCA,ht]) hx hy hxy hlA (hOutsideA (hQB hb)) (hOutsideA (hQB hd))
      (fun e=>hlB (e.symm ▸ hQB hb)) (fun e=>hlB (e.symm ▸ hQB hd)) hbd hL hCleanRow
      (by
        intro v hv'
        have hsv : v=b ∨ v=d := by simpa using hv'
        have hvQ := hsv.elim (fun e=>e.symm ▸ hb) (fun e=>e.symm ▸ hd)
        have hOutX : x ∉ ({l,b,d}:Finset V) := by
          simp [show x ≠ l from fun e=>hlA (e ▸ hx),show x ≠ b from fun e=>hOutsideA (hQB hb) (e ▸ hx),
            show x ≠ d from fun e=>hOutsideA (hQB hd) (e ▸ hx)]
        have hOutY : y ∉ ({l,b,d}:Finset V) := by
          simp [show y ≠ l from fun e=>hlA (e ▸ hy),show y ≠ b from fun e=>hOutsideA (hQB hb) (e ▸ hy),
            show y ≠ d from fun e=>hOutsideA (hQB hd) (e ▸ hy)]
        rcases (mem_filter.mp hvQ).2 with ⟨hX,hY⟩ | ⟨hMeet,hw⟩
        · exact ⟨x,y,by simp,by simp,hOutX,hOutY,hxy,hX,hY⟩
        · obtain ⟨a,ha⟩ := hw
          have haA : a ∉ A \ ({x,y}:Finset V) := fun h=>hOutsideA (mem_inter.mp ha).2 (mem_sdiff.mp h).1
          have haV := mem_cutNbrs.mp (mem_inter.mp ha).1
          have hal : a ≠ l := fun e=>hlB (e ▸ (mem_inter.mp ha).2)
          have haBd : a ≠ b ∧ a ≠ d := by
            rcases hsv with rfl | rfl
            · exact ⟨haV.ne.symm,fun e=>hNot (e ▸ haV)⟩
            · exact ⟨fun e=>hNot (e ▸ haV.symm),haV.ne.symm⟩
          have haOut : a ∉ ({l,b,d}:Finset V) := by simp [hal,haBd.1,haBd.2]
          exact hMeet.elim
            (fun had=>⟨x,a,by simp,haA,hOutX,haOut,fun e=>hOutsideA (mem_inter.mp ha).2 (e ▸ hx),had,haV⟩)
            (fun had=>⟨y,a,by simp,haA,hOutY,haOut,fun e=>hOutsideA (mem_inter.mp ha).2 (e ▸ hy),had,haV⟩))
    exact ⟨v,mem_filter.mpr ⟨hv,hvRows⟩,hvb,hvd⟩
  have hBlight (v : V) (hv : v ∈ B) (hvQ : v ∉ Q) : triangleCount G v ≤ 22 := by
    have hL0 := hLowZero v (hBL hv)
    by_cases hvM : (cutNbrs G v ∩ B).Nonempty
    · have hNo : ¬ G.Adj v x ∧ ¬ G.Adj v y := by
        constructor
        · intro h; exact hvQ (mem_filter.mpr ⟨hv,Or.inr ⟨Or.inl h,hvM⟩⟩)
        · intro h; exact hvQ (mem_filter.mpr ⟨hv,Or.inr ⟨Or.inr h,hvM⟩⟩)
      let C := cutNbrs G v ∩ A
      have hC : C ⊆ A' := by
        intro a ha
        obtain ⟨hna,hA⟩ := mem_inter.mp ha
        apply mem_sdiff.mpr
        refine ⟨hA,?_⟩
        intro hm
        rcases (by simpa [M] using hm : a=x ∨ a=y) with rfl | rfl
        · exact hNo.1 (mem_cutNbrs.mp hna)
        · exact hNo.2 (mem_cutNbrs.mp hna)
      have hCc : C.card ≤ 14 := by
        have e : A'.card = 14 := by change (A \ M).card = _; rw [card_sdiff_of_subset hM,hCA,hMc]
        exact (card_le_card hC).trans_eq e
      have hE := adjacent_pairs_card_le_half G C (t33lo_match_subset G hC hAprimeMatch)
      have hCC (a : V) (ha : a ∈ B) (had : G.Adj v a) :
          ((cutNbrs G v ∩ cutNbrs G a) ∩ A).card ≤ 14 :=
        (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hu).1).1,(mem_inter.mp hu).2⟩ : _ ⊆ C)).trans hCc
      have hCap := t33lo_triangle_exact_opposite G B A v hv 14 (hBMatch v hv) hCC
      rw [hBA] at hCap
      change triangleCount G v ≤ (adjacentPairFamily G C).card + 14 + _ at hCap
      omega
    · have hCC (a : V) (ha : a ∈ B) (had : G.Adj v a) :
          ((cutNbrs G v ∩ cutNbrs G a) ∩ A).card ≤ 0 :=
        False.elim (hvM ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr had,ha⟩⟩)
      have hCap := t33lo_triangle_local_bound G B A v hv 0 (hBMatch v hv) hCC
      rw [hBA] at hCap
      omega
  let S := H \ (M ∪ Q)
  have hS : S.image (triangleCount G) ⊆ Finset.Icc 2 22 := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    obtain ⟨hvH,hOut⟩ := mem_sdiff.mp hv
    have hSide : v ∈ A ∪ B := hAB.symm ▸ hvH
    refine mem_Icc.mpr ⟨hLower v hvH,?_⟩
    rcases mem_union.mp hSide with h | h
    · exact hAlight v (mem_sdiff.mpr ⟨h,fun e=>hOut (mem_union_left _ e)⟩)
    · exact hBlight v h (fun e=>hOut (mem_union_right _ e))
  have hSc : S.card ≤ 21 := (by
    have h := card_le_card hS
    rw [card_image_of_injOn (hInj.mono (fun _ h=> (mem_sdiff.mp h).1))] at h
    exact h.trans_eq (by decide))
  have hExc := card_union_le M Q
  have hSub : M ∪ Q ⊆ H := union_subset
    (fun _ h=>(highSide_mem.mp (hM h)).1) (fun _ h=>(highSide_mem.mp (hQB h)).1)
  change (H \ (M ∪ Q)).card ≤ 21 at hSc
  rw [card_sdiff_of_subset hSub] at hSc
  omega

#print axioms t33lo_both_clean_forces_split


theorem t33lo_both_clean_split_actual
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    ∃ l x y : V, lowTwo G = {l} ∧ x ∈ highSide G c q ∧
      y ∈ highSide G c (!q) ∧ G.Adj x y ∧ cutNbrs G l = {x,y} := by
  obtain ⟨_,_,l,x,y,_,_,hl,hx,hy,hxy,had,hN⟩ :=
    t33lo_exact_low_shape G hc hShape hn ht hh c hMax hF q hBig
  have hl' : l ∈ lowTwo G := by simp [hl]
  have hyS : y ∈ highSide G c q ∪ highSide G c (!q) := highSides_union G c q ▸ hy
  rcases mem_union.mp hyS with hy | hy
  · exact (t33lo_both_clean_forces_split G hF hShape hn ht hh c hMax q hBig
      hCleanA hCleanB hl' hx hy hxy hN).elim
  · exact ⟨l,x,y,hl,hx,hy,had,hN⟩

#print axioms t33lo_both_clean_split_actual

end Wowii384b.Kernel
