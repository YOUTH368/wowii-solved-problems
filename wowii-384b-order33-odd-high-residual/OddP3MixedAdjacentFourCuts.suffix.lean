/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem odd_p3_canonical_mixed_adjacent_four_cuts_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (htCount : (countSet G).card=31) (hh : (highVertices G).card=29)
    (P Q : Finset V) (t x y r a c : V)
    (hP : P.card=13) (hQ : Q.card=13) (hPQ : Disjoint P Q)
    (hPM : Disjoint P {t,x,y}) (hQM : Disjoint Q {t,x,y})
    (htx : t≠x) (hty : t≠y) (hxy : x≠y)
    (hxt : G.Adj x t) (hyt : G.Adj y t)
    (hmP : ∀ m∈({t,x,y}:Finset V), (cutNbrs G m∩P).card≤2)
    (hmQ : ∀ m∈({t,x,y}:Finset V), (cutNbrs G m∩Q).card≤2)
    (hxP : (cutNbrs G x∩P).card=1) (hyQ : (cutNbrs G y∩Q).card=1)
    (hxQ : (cutNbrs G x∩Q).card=2) (hyP : (cutNbrs G y∩P).card=2)
    (hrP : r∈P) (haQ : a∈Q) (hcQ : c∈Q) (hac : a≠c)
    (hrQ : cutNbrs G r∩Q={a,c}) (hyQc : cutNbrs G y∩Q={c}) (hrτ : triangleCount G r≤3)
    (hmτ : ∀ m∈({t,x,y}:Finset V), triangleCount G m≤5)
    (hH : highVertices G=(P∪Q)∪{t,x,y})
    (hCt : OddP3CleanCut G (Q∪{x,y}) {x})
    (hCtx : OddP3CleanCut G (P∪{t,x}) {t,x})
    (hCx : OddP3CleanCut G (Q∪{t,y}) {t,y})
    (hCxy : OddP3CleanCut G (P∪{x,y}) {y,r})
    (hF : Fails G) : False := by
  classical
  let M : Finset V := {t,x,y}
  let XP := P.filter (fun w=>G.Adj w x ∧ (G.Adj w t ∨ G.Adj w y))
  let XQ := Q.filter (fun w=>(G.Adj w y ∨ G.Adj w r) ∧ (G.Adj w t ∨ G.Adj w x))
  have hXP : XP⊆P := filter_subset _ _
  have hXQ : XQ⊆Q := filter_subset _ _
  have hXPc : XP.card≤1 := (card_le_card (show XP ⊆ cutNbrs G x∩P from by
    intro w hw
    obtain ⟨hwm,hwa⟩ := mem_filter.mp hw
    exact mem_inter.mpr ⟨mem_cutNbrs.mpr hwa.1.symm,hwm⟩)).trans hxP.le
  have hXQac : XQ⊆{a,c} := by
    intro w hw
    obtain ⟨hwQ,hw⟩ := mem_filter.mp hw
    rcases hw.1 with hy|hr
    · have he : w∈cutNbrs G y∩Q := mem_inter.mpr ⟨mem_cutNbrs.mpr hy.symm,hwQ⟩
      rw [hyQc] at he
      exact mem_insert_of_mem he
    · exact hrQ ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr hr.symm,hwQ⟩
  have hDisj (S T I J : Finset V) (hST : Disjoint S T)
      (hSM : Disjoint S M) (hTM : Disjoint T M)
      (hI : I⊆M) (hJ : J⊆M) (hIJ : Disjoint I J) :
      Disjoint (S∪I) (T∪J) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hST,hSM.mono_right hJ⟩,
     disjoint_union_right.mpr ⟨hTM.symm.mono_left hI,hIJ⟩⟩
  have hxyM : ({x,y}:Finset V) ⊆ M := by simp [M]
  have htxM : ({t,x}:Finset V) ⊆ M := by simp [M]
  have htyM : ({t,y}:Finset V) ⊆ M := by simp [M]
  have htM : t∈M := by simp [M]
  have hxM : x∈M := by simp [M]
  have hyM : y∈M := by simp [M]
  have hSize (S I : Finset V) (hSM : Disjoint S M) (hI : I⊆M)
      (hS : S.card=13) (hIc : I.card=2) :
      (S∪I).card=15 := by rw [card_union_of_disjoint (hSM.mono_right hI),hS,hIc]
  have hAt : (Q∪({x,y}:Finset V)).card=15 := hSize Q _ hQM hxyM hQ (card_pair hxy)
  have hAx : (Q∪({t,y}:Finset V)).card=15 := hSize Q _ hQM htyM hQ (card_pair hty)
  have hAtx : (P∪({t,x}:Finset V)).card=15 := hSize P _ hPM htxM hP (card_pair htx)
  have hAxy : (P∪({x,y}:Finset V)).card=15 := hSize P _ hPM hxyM hP (card_pair hxy)
  have hPt (w : V) (hw : w∈P) (hnx : ¬G.Adj w x) : (cutNbrs G w∩(P∪{t})).card≤1 := by
    apply odd_p3_clean_small_cut_capacity G (Q∪{x,y}) (P∪{t}) {x} hCt
      (by rw [hAt,htCount]) hF
      (hDisj Q P _ _ hPQ.symm hQM hPM hxyM (singleton_subset_iff.mpr htM) (by
        simp [disjoint_singleton_right,htx,hty])) (mem_union_left _ hw)
    intro a ha
    rw [mem_singleton.mp ha]
    exact hnx
  have hPx (w : V) (hw : w∈P) (hnt : ¬G.Adj w t) (hny : ¬G.Adj w y) :
      (cutNbrs G w∩(P∪{x})).card≤1 := by
    apply odd_p3_clean_small_cut_capacity G (Q∪{t,y}) (P∪{x}) {t,y} hCx
      (by rw [hAx,htCount]) hF
      (hDisj Q P _ _ hPQ.symm hQM hPM htyM (singleton_subset_iff.mpr hxM) (by
        simp [disjoint_singleton_right,htx.symm,hxy])) (mem_union_left _ hw)
    intro a ha
    rcases ((by simpa only [mem_insert,mem_singleton] using ha) : a=t∨a=y) with rfl|rfl
    · exact hnt
    · exact hny
  have hQtx (w : V) (hw : w∈Q) (hnt : ¬G.Adj w t) (hnx : ¬G.Adj w x) :
      (cutNbrs G w∩(Q∪{y})).card≤1 := by
    apply odd_p3_clean_small_cut_capacity G (P∪{t,x}) (Q∪{y}) {t,x} hCtx
      (by rw [hAtx,htCount]) hF
      (hDisj P Q _ _ hPQ hPM hQM htxM (singleton_subset_iff.mpr hyM) (by
        simp [disjoint_singleton_right,hty.symm,hxy.symm])) (mem_union_left _ hw)
    intro a ha
    rcases ((by simpa only [mem_insert,mem_singleton] using ha) : a=t∨a=x) with rfl|rfl
    · exact hnt
    · exact hnx
  have hQxy (w : V) (hw : w∈Q) (hny : ¬G.Adj w y) (hnr : ¬G.Adj w r) :
      (cutNbrs G w∩(Q∪{t})).card≤1 := by
    apply odd_p3_clean_small_cut_capacity G (P∪{x,y}) (Q∪{t}) {y,r} hCxy
      (by rw [hAxy,htCount]) hF
      (hDisj P Q _ _ hPQ hPM hQM hxyM (singleton_subset_iff.mpr htM) (by
        simp [disjoint_singleton_right,htx,hty])) (mem_union_left _ hw)
    intro a ha
    rcases ((by simpa only [mem_insert,mem_singleton] using ha): a=y∨a=r) with rfl|rfl
    · exact hny
    · exact hnr
  have hPairSub (w a b : V) (h : ∀ z∈cutNbrs G w∩M, z=a∨z=b) :
      cutNbrs G w∩M⊆{a,b} := by
    intro z hz
    simpa only [mem_insert,mem_singleton] using h z hz
  have hRP' (w : V) (hw : w∈P\XP) :
      (((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩M).card≤2) ∨
       ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩M).card≤1)) ∧
      ((cutNbrs G w∩P).card=1 → cutNbrs G w∩M⊆{y}) := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hw
    by_cases hx : G.Adj w x
    · have hh : ¬G.Adj w t ∧ ¬G.Adj w y := by
        simpa [XP,hp,hx] using hn
      exact odd_p3_small_singleton_role G P M w x y hPM hxM (hPx w hp hh.1 hh.2)
        (hPairSub w x y (by
          intro a ha
          obtain ⟨haN,haM⟩ := mem_inter.mp ha
          rcases ((by simpa only [M,mem_insert,mem_singleton] using haM) : a=t∨a=x∨a=y) with rfl|rfl|rfl
          · exact (hh.1 (mem_cutNbrs.mp haN)).elim
          · exact Or.inl rfl
          · exact Or.inr rfl))
    · exact odd_p3_small_singleton_role G P M w t y hPM htM (hPt w hp hx)
        (hPairSub w t y (by
          intro a ha
          obtain ⟨haN,haM⟩ := mem_inter.mp ha
          rcases ((by simpa only [M,mem_insert,mem_singleton] using haM) : a=t∨a=x∨a=y) with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact (hx (mem_cutNbrs.mp haN)).elim
          · exact Or.inr rfl))
  have hRQ' (w : V) (hw : w∈Q\XQ) :
      (((cutNbrs G w∩Q).card=0 ∧ (cutNbrs G w∩M).card≤2) ∨
       ((cutNbrs G w∩Q).card≤1 ∧ (cutNbrs G w∩M).card≤1)) ∧
      ((cutNbrs G w∩Q).card=1 → cutNbrs G w∩M⊆{x}) := by
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hw
    by_cases hy : G.Adj w y ∨ G.Adj w r
    · have hh : ¬G.Adj w t ∧ ¬G.Adj w x := by
        simpa [XQ,hq,hy] using hn
      exact odd_p3_small_singleton_role G Q M w y x hQM hyM (hQtx w hq hh.1 hh.2)
        (hPairSub w y x (by
          intro a ha
          obtain ⟨haN,haM⟩ := mem_inter.mp ha
          rcases ((by simpa only [M,mem_insert,mem_singleton] using haM) : a=t∨a=x∨a=y) with rfl|rfl|rfl
          · exact (hh.1 (mem_cutNbrs.mp haN)).elim
          · exact Or.inr rfl
          · exact Or.inl rfl))
    · exact odd_p3_small_singleton_role G Q M w t x hQM htM (hQxy w hq (fun he=>hy (Or.inl he)) (fun he=>hy (Or.inr he)))
        (hPairSub w t x (by
          intro a ha
          obtain ⟨haN,haM⟩ := mem_inter.mp ha
          rcases ((by simpa only [M,mem_insert,mem_singleton] using haM) : a=t∨a=x∨a=y) with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hy (Or.inl (mem_cutNbrs.mp haN))).elim))
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1 := by
    obtain ⟨c,q,hMax,hSide,_⟩ := hCt
    obtain ⟨a,b,L,hL,_,ha,hb,hAs,hBs,_,hN,_⟩ :=
      odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh htCount hF c hMax q
        (hSide.symm ▸ hAt)
    exact (odd_order33_t31_h29_split_neighborhood_cover G hShape hn htCount hh c q
      a b L ha hb hL hAs hBs hN).2
  obtain ⟨_,hRowsP⟩ := odd_p3_clean_cut_omit_and_rows G _ _ hCxy
  obtain ⟨_,hRowsQ⟩ := odd_p3_clean_cut_omit_and_rows G _ _ hCt
  have hRowP (v : V) (hv : v∈P\{r}) : 3≤((cutNbrs G v)\(P∪{x,y})).card := by
    obtain ⟨hvP,hvN⟩ := mem_sdiff.mp hv
    apply hRowsP v (mem_union_left _ hvP)
    intro h
    rcases ((by simpa only [mem_insert,mem_singleton] using h):v=y∨v=r) with he|he
    · exact Finset.disjoint_left.mp hPM hvP (he.symm ▸ hyM)
    · exact hvN (mem_singleton.mpr he)
  have hRowQ (r : V) (hr : r∈Q) : 3≤((cutNbrs G r)\(Q∪{x,y})).card :=
    hRowsQ r (mem_union_left _ hr)
      (fun he=>Finset.disjoint_left.mp hQM hr ((mem_singleton.mp he).symm ▸ hxM))
  exact odd_mixed_adjacent_projected_frame_impossible G P Q M XP XQ t x y r a c hP hQ hPQ hPM hQM
    hXP hXQ hXPc hXQac hrP haQ hcQ hac
    (mem_cutNbrs.mp (mem_inter.mp (hrQ.symm ▸ mem_insert_self a {c})).1)
    (mem_cutNbrs.mp (mem_inter.mp (hrQ.symm ▸ mem_insert_of_mem (mem_singleton_self c))).1)
    hrτ htM hxM hyM htx hty hxy hxt hyt hmP hmQ hxP hyQ hxQ hyP hmτ
    (fun w hw=>(hRP' w hw).1) (fun w hw=>(hRQ' w hw).1)
    (fun w hw=>(hRP' w hw).2) (fun w hw=>(hRQ' w hw).2)
    hH hh hInj hMin hBudget htCount hF hRowP hRowQ


#print axioms odd_p3_canonical_mixed_adjacent_four_cuts_impossible
end Wowii384b.Kernel
