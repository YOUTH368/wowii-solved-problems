/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the exact actual 3-mobile terminal frame, an effective degree-three
high is not adjacent to the effective degree-four leaf. This excludes the
adjacent mixed configuration, not the nonadjacent mixed branch. -/
theorem odd_t31_h29_actual_three_mobile_ordinary_not_adjacent_to_terminal
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (htCount : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hMc : (oddD4Mobile G c).card=3) (b : Bool) (t x y r : V)
    (htx : t≠x) (hty : t≠y) (hxy : x≠y)
    (hxt : G.Adj x t) (hyt : G.Adj y t) (hnxy : ¬G.Adj x y)
    (hM : oddD4Mobile G c={t,x,y}) (D : OddP3StateProjection G c b t x y)
    (hr : r∈oddEffectiveFragile G D.d3.1 b) (hr3 : (cutNbrs G r).card=3) :
    ¬G.Adj r y := by
  classical
  intro hry
  let M := oddD4Mobile G c
  let P := highSide G c.1 b\M
  let Q := highSide G c.1 (!b)\M
  have hOpp0 : oddD4State G c D.d0 (!b)={x,y} := by
    rw [oddD4State_compl,D.s0,hM,odd_p3_sdiff_singleton_triple htx hty]
  have hOpp1 : oddD4State G c D.d1 (!b)={y} := by
    rw [oddD4State_compl,D.s1,hM,odd_p3_sdiff_pair_triple hty hxy]
  have hOpp2 : oddD4State G c D.d2 (!b)={t,y} := by
    rw [oddD4State_compl,D.s2,hM,insert_comm t x {y},odd_p3_sdiff_singleton_triple htx.symm hxy]
  have hP : P.card=13 :=
    oddD4_fixed_color_card_thirteen G c D.d0 D.d1 b hF hh htCount D.r0 D.r1
      (by rw [D.s0,card_singleton]) (by rw [D.s1,card_pair htx])
  have hQ : Q.card=13 :=
    oddD4_fixed_color_card_thirteen G c D.d1 D.d0 (!b) hF hh htCount D.r1 D.r0
      (by rw [hOpp1,card_singleton]) (by rw [hOpp0,card_pair hxy])
  have hPQ : Disjoint P Q := (highSides_disjoint G c.1 b).mono sdiff_subset sdiff_subset
  have hPM : Disjoint P M := Finset.disjoint_left.mpr (fun _ hu hv=>(mem_sdiff.mp hu).2 hv)
  have hQM : Disjoint Q M := Finset.disjoint_left.mpr (fun _ hu hv=>(mem_sdiff.mp hu).2 hv)
  have hHi (v : V) (hv : v∈M) : (cutNbrs G v).card=4 ∧ cutNbrs G v ⊆ highVertices G := by
    obtain ⟨e,hER,he⟩ := mem_oddD4Mobile.mp hv
    obtain ⟨hd,hTe⟩ := mem_oddD4Ties.mp he
    obtain ⟨q,hLarge⟩ : ∃ q, (highSide G e.1 q).card=15 := by
      rcases odd_maxcut_15_14 G hF hh htCount e.1 e.2 true with ⟨h,_⟩|⟨_,h⟩
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    exact ⟨hd,(odd_t31_h29_degree_four_tie_actual G hc hShape hn hh htCount hF
      e.1 e.2 q hLarge hd hTe).2⟩
  have hH : highVertices G = (P∪Q)∪M := by
    ext v
    constructor
    · intro hv
      by_cases hvm : v∈M
      · exact mem_union_right _ hvm
      · have hh' : v∈highSide G c.1 b ∪ highSide G c.1 (!b) := (highSides_union G c.1 b).symm ▸ hv
        rcases mem_union.mp hh' with hBp|hBq
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hBp,hvm⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hBq,hvm⟩))
    · intro hv
      rcases mem_union.mp hv with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact (highSide_mem.mp (mem_sdiff.mp hp).1).1
        · exact (highSide_mem.mp (mem_sdiff.mp hq).1).1
      · exact mem_highVertices.mpr (by rw [(hHi v hm).1]; decide)
  have hHM (v : V) (hv : v∈M) : v∈highVertices G := hH.symm ▸ mem_union_right _ hv
  have htM : t∈M := by
    change t∈oddD4Mobile G c
    rw [hM]
    simp
  have hxM : x∈M := by
    change x∈oddD4Mobile G c
    rw [hM]
    simp
  have hyM : y∈M := by
    change y∈oddD4Mobile G c
    rw [hM]
    simp
  have hH' : highVertices G=(P∪Q)∪{t,x,y} := hH.trans (congrArg _ hM)
  have hFixed (v : V) (hv : v∈M) : oddD4FixedNbr G c b v=cutNbrs G v∩P := by
    ext z
    simp only [oddD4FixedNbr,mem_filter,mem_sdiff,mem_inter,P,highSide_mem]
    exact ⟨fun ⟨⟨hN,hnM⟩,hb⟩=>⟨hN,⟨(hHi v hv).2 hN,hb⟩,hnM⟩,
      fun ⟨hN,⟨_,hb⟩,hnM⟩=>⟨⟨hN,hnM⟩,hb⟩⟩
  have hPCt : (cutNbrs G t∩P).card=1 := by
    have hCross := oddD4State_singleton_cross_of_neighbor G c D.d2 b D.r2 hxt.symm D.s2 htM htx
    have hEx : t∈oddD4Ties G D.d2.1 := D.a2.symm ▸ mem_insert_self _ _
    obtain ⟨hd,he⟩ := mem_oddD4Ties.mp hEx
    rw [hFixed t htM] at hCross
    have hxP0 : x∉cutNbrs G t∩P := fun h=>Finset.disjoint_left.mp hPM (mem_inter.mp h).2 hxM
    rw [hd,hCross,card_insert_of_notMem hxP0] at he
    omega
  have hPCx : (cutNbrs G x∩P).card=1 := by
    have hCross := oddD4State_singleton_cross_of_neighbor G c D.d0 b D.r0 hxt D.s0 hxM htx.symm
    have hEx : x∈oddD4Ties G D.d0.1 := D.a0.symm ▸ mem_singleton_self _
    obtain ⟨hd,he⟩ := mem_oddD4Ties.mp hEx
    rw [hFixed x hxM] at hCross
    have htP0 : t∉cutNbrs G x∩P := fun h=>Finset.disjoint_left.mp hPM (mem_inter.mp h).2 htM
    rw [hd,hCross,card_insert_of_notMem htP0] at he
    omega
  have hPCy : (cutNbrs G y∩P).card=2 := by
    have hCross := oddD4State_singleton_cross_of_nonneighbor G c D.d2 b D.r2
      (fun h=>hnxy h.symm) D.s2 hyM hxy.symm
    have hEx : y∈oddD4Ties G D.d2.1 := D.a2.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨hd,he⟩ := mem_oddD4Ties.mp hEx
    rw [hd,hCross,hFixed y hyM] at he
    omega
  have hMCt : (cutNbrs G t∩M).card=2 := by
    have hEq : cutNbrs G t∩M={x,y} := by
      ext v
      change v∈cutNbrs G t∩oddD4Mobile G c ↔ _
      rw [mem_inter,hM]
      simp only [mem_cutNbrs,mem_insert,mem_singleton]
      constructor
      · rintro ⟨ha,he|he|he⟩
        · exact (ha.ne he.symm).elim
        · exact Or.inl he
        · exact Or.inr he
      · rintro (rfl|rfl)
        · exact ⟨hxt.symm,Or.inr (Or.inl rfl)⟩
        · exact ⟨hyt.symm,Or.inr (Or.inr rfl)⟩
    rw [hEq,card_pair hxy]
  have hMCx : (cutNbrs G x∩M).card=1 := by
    have hEq : cutNbrs G x∩M={t} := by
      ext v
      change v∈cutNbrs G x∩oddD4Mobile G c ↔ _
      rw [mem_inter,hM]
      simp only [mem_cutNbrs,mem_insert,mem_singleton]
      constructor
      · rintro ⟨ha,he|he|he⟩
        · exact he
        · exact (ha.ne he.symm).elim
        · exact (hnxy (he ▸ ha)).elim
      · rintro rfl
        exact ⟨hxt,Or.inl rfl⟩
    rw [hEq,card_singleton]
  have hMCy : (cutNbrs G y∩M).card=1 := by
    have hEq : cutNbrs G y∩M={t} := by
      ext v
      change v∈cutNbrs G y∩oddD4Mobile G c ↔ _
      rw [mem_inter,hM]
      simp only [mem_cutNbrs,mem_insert,mem_singleton]
      constructor
      · rintro ⟨ha,he|he|he⟩
        · exact he
        · exact (hnxy (he ▸ ha).symm).elim
        · exact (ha.ne he.symm).elim
      · rintro rfl
        exact ⟨hyt,Or.inl rfl⟩
    rw [hEq,card_singleton]
  have hSum (v : V) (hv : v∈M) :
       (cutNbrs G v∩P).card+(cutNbrs G v∩Q).card+(cutNbrs G v∩M).card=4 := by
    let N := cutNbrs G v
    have hEq : N∩((P∪Q)∪M)=N := inter_eq_left.mpr ((hH ▸ (hHi v hv).2))
    rw [inter_union_distrib_left,inter_union_distrib_left] at hEq
    have hD1 : Disjoint (N∩P) (N∩Q) := hPQ.mono inter_subset_right inter_subset_right
    have hD2 : Disjoint ((N∩P)∪(N∩Q)) (N∩M) := disjoint_union_left.mpr
      ⟨hPM.mono inter_subset_right inter_subset_right,hQM.mono inter_subset_right inter_subset_right⟩
    have he := congrArg Finset.card hEq
    rw [card_union_of_disjoint hD2,card_union_of_disjoint hD1] at he
    exact he.trans (hHi v hv).1
  have hQCt : (cutNbrs G t∩Q).card=1 := by have he := hSum t htM; omega
  have hQCx : (cutNbrs G x∩Q).card=2 := by have he := hSum x hxM; omega
  have hQCy : (cutNbrs G y∩Q).card=1 := by have he := hSum y hyM; omega
  have hmP (v : V) (hv : v∈({t,x,y}:Finset V)) : (cutNbrs G v∩P).card≤2 := by
    rcases ((by simpa only [mem_insert,mem_singleton] using hv) : v=t∨v=x∨v=y) with rfl|rfl|rfl <;> omega
  have hmQ (v : V) (hv : v∈({t,x,y}:Finset V)) : (cutNbrs G v∩Q).card≤2 := by
    rcases ((by simpa only [mem_insert,mem_singleton] using hv) : v=t∨v=x∨v=y) with rfl|rfl|rfl <;> omega
  obtain ⟨_,_,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hMobileCap (v u : V) (hv : v∈M) (hu : u∈M) (ha : G.Adj v u) :
      triangleCount G v≤5 :=
    odd_p4_degree_four_adj_triangle_ne_le_five G ha (hHi v hv).1 (hHi u hu).1
      (fun he=>ha.ne (hInj (hHM v hv) (hHM u hu) he))
  have hmτ (v : V) (hv : v∈({t,x,y}:Finset V)) : triangleCount G v≤5 := by
    rcases ((by simpa only [mem_insert,mem_singleton] using hv) : v=t∨v=x∨v=y) with he|he|he
    · subst v
      exact hMobileCap t x htM hxM hxt.symm
    · subst v
      exact hMobileCap x t hxM htM hxt
    · subst v
      exact hMobileCap y t hyM htM hyt
  have hNonAdj (r : V) (hrH : r∈highVertices G) (hrD : (cutNbrs G r).card=3) :
      ¬G.Adj r t := by
    intro hrt
    have hrN : r∉M := fun h=>by have he := (hHi r h).1; omega
    have hrx : r≠x := fun he=>hrN (he.symm ▸ hxM)
    have hry : r≠y := fun he=>hrN (he.symm ▸ hyM)
    have htτ (v : V) (hv : v∈M) : triangleCount G v≤5 := by
      have h' : v∈({t,x,y}:Finset V) := hM ▸ hv
      exact hmτ v h'
    obtain ⟨_,hMin,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
    have hrUp := triangleCount_le_choose_cutNbrs G r
    rw [hrD] at hrUp
    have hrLow := hMin r hrH
    have hRank5 : ∃ v∈M, triangleCount G v=5 := by
      by_contra! hN5
      let I := M.image (triangleCount G)
      have hIS : I⊆Finset.Icc 2 4 := by
        intro k hk
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
        have h5 := htτ v hv
        exact mem_Icc.mpr ⟨hMin _ (hHM _ hv),by have hne := hN5 v hv; omega⟩
      have hIc : I.card=3 := (card_image_of_injOn (hInj.mono hHM)).trans hMc
      have hIE : I=Finset.Icc 2 4 := eq_of_subset_of_card_le hIS (by rw [hIc]; decide)
      have hrI : triangleCount G r∈I := hIE.symm ▸ mem_Icc.mpr ⟨hrLow,hrUp.trans (by decide)⟩
      obtain ⟨v,hv,he⟩ := mem_image.mp hrI
      exact hrN ((hInj (hHM _ hv) hrH he) ▸ hv)
    obtain ⟨v,hv,hτ⟩ := hRank5
    have hType : v=t∨v=x∨v=y := by
      change v∈oddD4Mobile G c at hv
      rw [hM] at hv
      simpa only [mem_insert,mem_singleton] using hv
    have hDlow : 4≤(cutNbrs G r).card := by
      rcases hType with he|he|he
      · subst v
        exact odd_p3_saturated_neighbor_degree_ge_four G (hHi t htM).1 hτ
          hxt.symm hyt.symm hxy hnxy hrt.symm hrx hry
      · subst v
        obtain ⟨q,hqA,hqT⟩ : ∃ q∈cutNbrs G x∩Q, q∉cutNbrs G t∩Q := by
          by_contra! hn
          have he := card_le_card (show cutNbrs G x∩Q⊆cutNbrs G t∩Q from hn)
          omega
        obtain ⟨hqN,hqQ⟩ := mem_inter.mp hqA
        have hqt : q≠t := fun he=>Finset.disjoint_left.mp hQM hqQ (he.symm ▸ htM)
        have hNo : ¬G.Adj t q := fun he=>hqT (mem_inter.mpr ⟨mem_cutNbrs.mpr he,hqQ⟩)
        exact odd_p3_saturated_leaf_forces_center_support_degree G (hHi t htM).1
          (hHi x hxM).1 hτ hxt hyt hnxy hxy (mem_cutNbrs.mp hqN) hqt hNo hrt.symm hrx hry
      · subst v
        obtain ⟨q,hqA,hqT⟩ : ∃ q∈cutNbrs G y∩P, q∉cutNbrs G t∩P := by
          by_contra! hn
          have he := card_le_card (show cutNbrs G y∩P⊆cutNbrs G t∩P from hn)
          omega
        obtain ⟨hqN,hqP⟩ := mem_inter.mp hqA
        have hqt : q≠t := fun he=>Finset.disjoint_left.mp hPM hqP (he.symm ▸ htM)
        have hNo : ¬G.Adj t q := fun he=>hqT (mem_inter.mpr ⟨mem_cutNbrs.mpr he,hqP⟩)
        exact odd_p3_saturated_leaf_forces_center_support_degree G (hHi t htM).1
          (hHi y hyM).1 hτ hyt hxt (fun he=>hnxy he.symm) hxy.symm
          (mem_cutNbrs.mp hqN) hqt hNo hrt.symm hry hrx
    omega
  have hSize (S : Finset V) (a b : V) (hD : Disjoint S M) (ha : a∈M) (hb : b∈M)
      (hne : a≠b) (hS : S.card=13) : (S∪({a,b}:Finset V)).card=15 := by
    rw [card_union_of_disjoint (hD.mono_right (insert_subset_iff.mpr
      ⟨ha,singleton_subset_iff.mpr hb⟩)),hS,card_pair hne]
  have hSide0 : highSide G D.d0.1 (!b)=Q∪{x,y} := by
    rw [oddD4_highSide_fixed_union G c D.d0 (!b) D.r0,hOpp0]
  have hSide1 : highSide G D.d1.1 b=P∪{t,x} := by
    rw [oddD4_highSide_fixed_union G c D.d1 b D.r1,D.s1]
  have hSide2 : highSide G D.d2.1 (!b)=Q∪{t,y} := by
    rw [oddD4_highSide_fixed_union G c D.d2 (!b) D.r2,hOpp2]
  have hSide3 : highSide G D.d3.1 b=P∪{x,y} := by
    rw [oddD4_highSide_fixed_union G c D.d3 b D.r3,D.s3]
  have hA0 := hSize Q x y hQM hxM hyM hxy hQ
  have hA1 := hSize P t x hPM htM hxM htx hP
  have hA2 := hSize Q t y hQM htM hyM hty hQ
  have hA3 := hSize P x y hPM hxM hyM hxy hP
  obtain ⟨hrSide,hrRow⟩ := mem_filter.mp hr
  have hrH := (highSide_mem.mp hrSide).1
  have hrNot : r∉M := fun he=>by have h := (hHi r he).1; omega
  have hLeafs : ({x,y}:Finset V)⊆M := insert_subset_iff.mpr ⟨hxM,singleton_subset_iff.mpr hyM⟩
  have hrP : r∈P := (mem_union.mp (hSide3 ▸ hrSide)).resolve_right
    (fun he=>hrNot (hLeafs he))
  have hrT := hNonAdj r hrH hr3
  have hHiR : cutNbrs G r⊆highVertices G :=
    odd_t31_h29_effective_degree_three_has_only_high_neighbors G hc hShape hn hh htCount hF
      D.d3 b (hSide3.symm ▸ hA3) hr hr3
  have hOut : cutNbrs G r\(P∪{x,y})=cutNbrs G r∩Q := by
    ext v
    simp only [mem_sdiff,mem_inter,mem_union]
    constructor
    · rintro ⟨hvn,hnot⟩
      have hvH := hHiR hvn
      rw [hH] at hvH
      rcases mem_union.mp hvH with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact (hnot (Or.inl hp)).elim
        · exact ⟨hvn,hq⟩
      · change v∈oddD4Mobile G c at hm
        rw [hM] at hm
        rcases ((by simpa only [mem_insert,mem_singleton] using hm):v=t∨v=x∨v=y) with he|he|he
        · exact (hrT (he ▸ mem_cutNbrs.mp hvn)).elim
        · exact (hnot (Or.inr (he.symm ▸ mem_insert_self x {y}))).elim
        · exact (hnot (Or.inr (he.symm ▸ mem_insert_of_mem (mem_singleton_self y)))).elim
    · rintro ⟨hvn,hq⟩
      exact ⟨hvn,fun he=>he.elim (fun hp=>Finset.disjoint_left.mp hPQ hp hq)
        (fun hm=>Finset.disjoint_left.mp hQM hq (hLeafs hm))⟩
  have hrQ2 : (cutNbrs G r∩Q).card=2 := by rwa [hSide3,hOut] at hrRow
  let U := cutNbrs G r∩Q
  have hyU : y∉U := fun h=>Finset.disjoint_left.mp hQM (mem_inter.mp h).2 hyM
  have hRfull : cutNbrs G r=insert y U := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_cutNbrs.mpr hry,inter_subset_left⟩)
    rw [card_insert_of_notMem hyU,hr3]
    change 3≤(cutNbrs G r∩Q).card+1
    rw [hrQ2]
  obtain ⟨z,hz⟩ := card_eq_one.mp hQCy
  have hzQ : z∈Q := (mem_inter.mp (hz.symm ▸ mem_singleton_self z)).2
  obtain ⟨_,hMin,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hzU : z∈U := by
    by_contra hn
    have hE : oddEdgePairs G (cutNbrs G r) ⊆ oddEdgePairs G U := by
      intro S hS
      obtain ⟨u,v,hu,hv,ha,rfl⟩ := (odd_mem_edgePairs G _ _).mp hS
      have hKeep (p q : V) (hp : p∈cutNbrs G r) (hq : q∈cutNbrs G r) (ha : G.Adj p q) :
          p∈U := by
        rw [hRfull] at hp hq
        rcases mem_insert.mp hp with he|he
        · subst p
          rcases mem_insert.mp hq with rfl|hq
          · exact (ha.ne rfl).elim
          · have hh : q∈cutNbrs G y∩Q := mem_inter.mpr ⟨mem_cutNbrs.mpr ha,(mem_inter.mp hq).2⟩
            rw [hz] at hh
            exact (hn (mem_singleton.mp hh ▸ hq)).elim
        · exact he
      exact (odd_mem_edgePairs G _ _).mpr ⟨u,v,hKeep u v hu hv ha,hKeep v u hv hu ha.symm,ha,rfl⟩
    have h := (card_le_card hE).trans (odd_edgePairs_card_le_choose G U)
    have hrRank := hMin _ hrH
    rw [←odd_triangleCount_eq_edgePairs] at h
    change triangleCount G r≤((cutNbrs G r∩Q).card).choose 2 at h
    rw [hrQ2] at h
    exact (by decide : ¬(2≤(2:ℕ).choose 2)) (hrRank.trans h)
  obtain ⟨a,haU,haz⟩ : ∃ a∈U, a≠z := by
    by_contra! hn
    have h := card_le_card (show U⊆{z} from fun a ha=>mem_singleton.mpr (hn a ha))
    rw [card_singleton] at h
    change (cutNbrs G r∩Q).card≤1 at h
    omega
  have haQ := (mem_inter.mp haU).2
  have hrQ : cutNbrs G r∩Q={a,z} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨haU,singleton_subset_iff.mpr hzU⟩)
    rw [hrQ2,card_pair haz]
  have hrRank := triangleCount_le_choose_cutNbrs G r
  rw [hr3] at hrRank
  have hre : ∀ v∈highVertices G, (cutNbrs G v).card=3 → v=r := by
    obtain ⟨p,hp,hu⟩ := odd_t31_h29_three_mobile_unique_ordinary G hc hShape hn hh htCount hF c hMc
    intro v hv hv3
    exact (hu v ⟨hv,hv3⟩).trans (hu r ⟨hrH,hr3⟩).symm
  have hNo0 (v : V) (hv : v∈oddEffectiveFragile G D.d0.1 (!b)) :
      (cutNbrs G v).card≠3 := by
    intro he
    have hvLarge := (mem_filter.mp hv).1
    have hvH := (highSide_mem.mp hvLarge).1
    have hvr := hre v hvH he
    rw [hvr,hSide0] at hvLarge
    exact (mem_union.mp hvLarge).elim (Finset.disjoint_left.mp hPQ hrP) (fun h=>hrNot (hLeafs h))
  have hNo2 (v : V) (hv : v∈oddEffectiveFragile G D.d2.1 (!b)) :
      (cutNbrs G v).card≠3 := by
    intro he
    have hvLarge := (mem_filter.mp hv).1
    have hvH := (highSide_mem.mp hvLarge).1
    have hvr := hre v hvH he
    rw [hvr,hSide2] at hvLarge
    exact (mem_union.mp hvLarge).elim (Finset.disjoint_left.mp hPQ hrP)
      (fun h=>hrNot ((insert_subset_iff.mpr ⟨htM,singleton_subset_iff.mpr hyM⟩ : ({t,y}:Finset V)⊆M) h))
  have hNo1 (v : V) (hv : v∈oddEffectiveFragile G D.d1.1 b) :
      (cutNbrs G v).card≠3 := by
    intro he
    have hvr := hre v (highSide_mem.mp (mem_filter.mp hv).1).1 he
    have hh := (mem_filter.mp hv).2
    rw [hvr,hSide1] at hh
    have hyOut : y∉P∪({t,x}:Finset V) := by
      intro h
      exact (mem_union.mp h).elim (fun he=>Finset.disjoint_left.mp hPM he hyM)
        (fun he=>((by simpa only [mem_insert,mem_singleton] using he):y=t∨y=x).elim hty.symm hxy.symm)
    have hQout (u : V) (hu : u∈Q) : u∉P∪({t,x}:Finset V) := fun h=>
      (mem_union.mp h).elim (fun he=>Finset.disjoint_left.mp hPQ he hu)
        (fun he=>Finset.disjoint_left.mp hQM hu
          ((insert_subset_iff.mpr ⟨htM,singleton_subset_iff.mpr hxM⟩:({t,x}:Finset V)⊆M) he))
    have hSub : ({y,a,z}:Finset V) ⊆ cutNbrs G r\(P∪{t,x}) := by
      apply insert_subset_iff.mpr
      refine ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr hry,hyOut⟩,insert_subset_iff.mpr ⟨?_,?_⟩⟩
      · exact mem_sdiff.mpr ⟨(mem_inter.mp haU).1,hQout a haQ⟩
      · exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_inter.mp hzU).1,hQout z hzQ⟩)
    have h3 := card_le_card hSub
    have hyAZ : y∉({a,z}:Finset V) := by
      intro h
      have hyQ : y∈Q := (insert_subset_iff.mpr ⟨haQ,singleton_subset_iff.mpr hzQ⟩ :
        ({a,z}:Finset V)⊆Q) h
      exact Finset.disjoint_left.mp hQM hyQ hyM
    rw [card_insert_of_notMem hyAZ,card_pair haz,hh] at h3
    omega
  have hCut (d : OddMaxColoring G) (q : Bool)
      (A T : Finset V) (hSide : highSide G d.1 q=A) (hA : A.card=15)
      (hTie : oddD4Ties G d.1=T)
      (hn3 : ∀ v∈oddEffectiveFragile G d.1 q, (cutNbrs G v).card≠3) :
      OddP3CleanCut G A T := by
    refine ⟨d.1,q,d.2,hSide,?_⟩
    rw [←hTie,odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh htCount hF d.1 d.2 q
      (hSide.symm ▸ hA)]
    ext v
    simp only [mem_filter]
    refine ⟨fun hv=>⟨hv,?_⟩,And.left⟩
    have hdeg := odd_fragile_degree_at_most_four G d.1 d.2 q hv
    have hL := mem_highVertices.mp ((highSide_mem.mp (mem_filter.mp hv).1).1)
    have hNo3 := hn3 v hv
    omega
  have hCt := hCut D.d0 (!b) _ _ hSide0 hA0 D.a0 hNo0
  have hCtx := hCut D.d1 b _ _ hSide1 hA1 D.a1 hNo1
  have hCx := hCut D.d2 (!b) _ _ hSide2 hA2 D.a2 hNo2
  have hD4 : ((oddEffectiveFragile G D.d3.1 b).filter
      (fun v=>(cutNbrs G v).card=4))={y} :=
    (odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh htCount hF D.d3.1 D.d3.2 b
      (hSide3.symm ▸ hA3)).symm.trans D.a3
  have hCxy : OddP3CleanCut G (P∪{x,y}) {y,r} := by
    refine ⟨D.d3.1,b,D.d3.2,hSide3,?_⟩
    ext v
    constructor
    · intro hv
      have hvH := (highSide_mem.mp (mem_filter.mp hv).1).1
      have hL := mem_highVertices.mp hvH
      have hUp := odd_fragile_degree_at_most_four G D.d3.1 D.d3.2 b hv
      by_cases he : (cutNbrs G v).card=3
      · exact mem_insert_of_mem (mem_singleton.mpr (hre v hvH he))
      · have hs : v∈({y}:Finset V) := hD4 ▸ mem_filter.mpr ⟨hv,by omega⟩
        exact mem_insert.mpr (Or.inl (mem_singleton.mp hs))
    · intro hv
      rcases ((by simpa only [mem_insert,mem_singleton] using hv):v=y∨v=r) with h|h
      · have hs : y∈((oddEffectiveFragile G D.d3.1 b).filter
            (fun v=>(cutNbrs G v).card=4)) := hD4.symm ▸ mem_singleton_self _
        exact h.symm ▸ (mem_filter.mp hs).1
      · exact h.symm ▸ hr
  exact odd_p3_canonical_mixed_adjacent_four_cuts_impossible G hc hShape hn htCount hh P Q
    t x y r a z hP hQ hPQ (hM ▸ hPM) (hM ▸ hQM) htx hty hxy hxt hyt hmP hmQ
    hPCx hQCy hQCx hPCy hrP haQ hzQ haz hrQ hz hrRank hmτ hH' hCt hCtx hCx hCxy hF

#print axioms odd_t31_h29_actual_three_mobile_ordinary_not_adjacent_to_terminal
end Wowii384b.Kernel
