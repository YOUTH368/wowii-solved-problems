/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem oddD4State_singleton_cross_of_nonneighbor
    (G : SimpleGraph V) (c d : OddMaxColoring G)
    (b : Bool) (hD : (oddD4FlipGraph G).Reachable c d)
    {u v : V} (hAdj : ¬G.Adj v u) (hS : oddD4State G c d b={u})
    (hv : v∈oddD4Mobile G c) (hne : v≠u) :
    crossNbrs G d.1 v = oddD4FixedNbr G c b v := by
  classical
  have hvB : d.1 v ≠ b := by
    intro e
    exact hne (mem_singleton.mp (hS ▸ mem_filter.mpr ⟨hv,e⟩))
  have hBool (a : Bool) : d.1 v ≠ a ↔ a=b := by
    cases heb : d.1 v <;> cases a <;> cases b <;> simp_all
  ext z
  rw [mem_crossNbrs,oddD4FixedNbr,mem_filter,mem_sdiff,hBool]
  constructor
  · rintro ⟨he,hzb⟩
    by_cases hz : z ∈ oddD4Mobile G c
    · have hzS : z∈oddD4State G c d b := mem_filter.mpr ⟨hz,hzb⟩
      have hzu := mem_singleton.mp (hS ▸ hzS)
      exact (hAdj (hzu ▸ he)).elim
    · exact ⟨⟨mem_cutNbrs.mpr he,hz⟩,
        (oddD4_flip_colors_constant_outside_mobile G hD hz).symm.trans hzb⟩
  · rintro ⟨⟨hz,hzM⟩,hzb⟩
    exact ⟨mem_cutNbrs.mp hz,(oddD4_flip_colors_constant_outside_mobile G hD hzM).trans hzb⟩

omit [Fintype V] in
private theorem odd_p3_sdiff_singleton_triple
    {a b c : V} (ha : a≠b) (hb : a≠c) :
    ({a,b,c} : Finset V)\{a}={b,c} := by
  ext z
  simp only [mem_sdiff,mem_insert,mem_singleton]
  exact ⟨fun ⟨hp,hn⟩=>hp.resolve_left hn,
    fun hp=>⟨Or.inr hp,fun he=>hp.elim (fun e=>ha (he.symm.trans e)) (fun e=>hb (he.symm.trans e))⟩⟩

omit [Fintype V] in
private theorem odd_p3_sdiff_pair_triple
    {a b c : V} (ha : a≠c) (hb : b≠c) :
    ({a,b,c} : Finset V)\{a,b}={c} := by
  ext z
  simp only [mem_sdiff,mem_insert,mem_singleton]
  exact ⟨fun ⟨hp,hn⟩=>(hp.resolve_left (fun he=>hn (Or.inl he))).resolve_left (fun he=>hn (Or.inr he)),
    fun h=>⟨Or.inr (Or.inr h),fun hp=>hp.elim (fun he=>ha (he.symm.trans h)) (fun he=>hb (he.symm.trans h))⟩⟩

/-- On an actual canonical failing component with three mobile sites, a
reachable maximum cut has an effective degree-three fragile on its large
high side. Thus no purely degree-four three-mobile component survives. -/
theorem odd_t31_h29_three_mobile_reachable_ordinary_fragile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (htCount : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hMc : (oddD4Mobile G c).card=3) :
    ∃ (d : OddMaxColoring G), (oddD4FlipGraph G).Reachable c d ∧
      ∃ q : Bool, (highSide G d.1 q).card=15 ∧
        ∃ v∈oddEffectiveFragile G d.1 q, (cutNbrs G v).card=3 := by
  classical
  by_contra hNo
  obtain ⟨b,t,x,y,htx,hty,hxy,hxt,hyt,hnxy,hM,⟨D⟩⟩ :=
    odd_t31_h29_three_mobile_exact_path_frame G hc hShape hn hh htCount hF c hMc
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
  have hCut (d : OddMaxColoring G) (q : Bool)
      (hR : (oddD4FlipGraph G).Reachable c d) (A T : Finset V)
      (hSide : highSide G d.1 q=A) (hA : A.card=15) (hTie : oddD4Ties G d.1=T) :
      OddP3CleanCut G A T := by
    refine ⟨d.1,q,d.2,hSide,?_⟩
    rw [←hTie,odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh htCount hF d.1 d.2 q
      (hSide.symm ▸ hA)]
    ext v
    simp only [mem_filter]
    refine ⟨fun hv=>⟨hv,?_⟩,And.left⟩
    have hdeg := odd_fragile_degree_at_most_four G d.1 d.2 q hv
    have hL := mem_highVertices.mp ((highSide_mem.mp (mem_filter.mp hv).1).1)
    have hNo3 : (cutNbrs G v).card≠3 := fun he=>hNo ⟨d,hR,q,hSide.symm ▸ hA,v,hv,he⟩
    omega
  have hSize (S : Finset V) (a b : V) (hD : Disjoint S M) (ha : a∈M) (hb : b∈M)
      (hne : a≠b) (hS : S.card=13) : (S∪({a,b}:Finset V)).card=15 := by
    rw [card_union_of_disjoint (hD.mono_right (insert_subset_iff.mpr
      ⟨ha,singleton_subset_iff.mpr hb⟩)),hS,card_pair hne]
  have hCt := hCut D.d0 (!b) D.r0 (Q∪{x,y}) {x}
    (by rw [oddD4_highSide_fixed_union G c D.d0 (!b) D.r0,hOpp0])
    (hSize Q x y hQM hxM hyM hxy hQ) D.a0
  have hCtx := hCut D.d1 b D.r1 (P∪{t,x}) {t,x}
    (by rw [oddD4_highSide_fixed_union G c D.d1 b D.r1,D.s1])
    (hSize P t x hPM htM hxM htx hP) D.a1
  have hCx := hCut D.d2 (!b) D.r2 (Q∪{t,y}) {t,y}
    (by rw [oddD4_highSide_fixed_union G c D.d2 (!b) D.r2,hOpp2])
    (hSize Q t y hQM htM hyM hty hQ) D.a2
  have hCxy := hCut D.d3 b D.r3 (P∪{x,y}) {y}
    (by rw [oddD4_highSide_fixed_union G c D.d3 b D.r3,D.s3])
    (hSize P x y hPM hxM hyM hxy hP) D.a3
  exact odd_p3_canonical_clean_four_cuts_impossible G hc hShape hn htCount hh P Q t x y
    hP hQ hPQ (hM ▸ hPM) (hM ▸ hQM) htx hty hxy hxt hyt hmP hmQ hPCx.le hQCy.le hmτ
    hH' hCt hCtx hCx hCxy hF

#print axioms odd_t31_h29_three_mobile_reachable_ordinary_fragile
end Wowii384b.Kernel
