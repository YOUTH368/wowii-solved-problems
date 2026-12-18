/- SPDX-License-Identifier: MIT -/
import OddT33BothCleanNoFailure
import OddT33FragileCap
import OddOneLargeOrdinaryExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem oddu_omission_pair_blocker_not_adj_retained (G : SimpleGraph V) (A : Finset V)
    (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hClean : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    {r b d : V} (hr : r∈A) (hb : b∉A) (hd : d∉A) (hbd : b≠d)
    (hB : 2≤((cutNbrs G b)\(A.erase r∪{b,d})).card)
    (hD : 2≤((cutNbrs G d)\(A.erase r∪{b,d})).card) :
    ∃ a∈A.erase r, ((cutNbrs G a)\A).card=3 ∧ G.Adj a b ∧ G.Adj a d ∧ ¬G.Adj a r := by
  classical
  by_contra! hNo
  let R : Finset V := {b,d}
  let S := A.erase r∪R
  have hDis : Disjoint (A.erase r) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hvA := mem_of_mem_erase hv
    simp only [R,mem_insert,mem_singleton] at hv'
    exact hv'.elim (fun h=>hb (h ▸ hvA)) (fun h=>hd (h ▸ hvA))
  have hC : S.card=((countSet G).card+1)/2 := by
    have hP := card_pos.mpr (show A.Nonempty from ⟨r,hr⟩)
    change (A.erase r∪R).card=_
    rw [card_union_of_disjoint hDis,card_erase_of_mem hr,show R.card=2 from card_pair hbd]
    omega
  apply hF
  refine ⟨S,?_,hC.ge⟩
  intro a ha
  have haF : 2≤((cutNbrs G a)\S).card := by
    rcases mem_union.mp ha with h|h
    · have haA := mem_of_mem_erase h
      let N := cutNbrs G a\A
      have hM : 3≤N.card := hClean a haA
      have hCard := card_sdiff_add_card_inter N R
      have hLoss : (N∩R).card≤2 := (card_le_card inter_subset_right).trans_eq (card_pair hbd)
      have hSub : N\R⊆cutNbrs G a\S := by
        intro v hv
        obtain ⟨hvN,hvR⟩ := mem_sdiff.mp hv
        obtain ⟨hvG,hvA⟩ := mem_sdiff.mp hvN
        exact mem_sdiff.mpr ⟨hvG,fun he=>(mem_union.mp he).elim
          (fun he=>hvA (mem_of_mem_erase he)) hvR⟩
      by_cases hra : G.Adj a r
      · have hrS : r∈cutNbrs G a\S := by
          refine mem_sdiff.mpr ⟨mem_cutNbrs.mpr hra,?_⟩
          intro he
          rcases mem_union.mp he with he|he
          · exact (mem_erase.mp he).1 rfl
          · simp only [R,mem_insert,mem_singleton] at he
            exact he.elim (fun e=>hb (e ▸ hr)) (fun e=>hd (e ▸ hr))
        obtain ⟨u,hu⟩ := card_pos.mp (show 0<(N\R).card by omega)
        have hne : r≠u := fun e=>(mem_sdiff.mp (mem_sdiff.mp hu).1).2 (e ▸ hr)
        exact one_lt_card.mpr ⟨r,hrS,u,hSub hu,hne⟩
      · have hBad : (N∩R).card=2 → N.card=3 → False := by
          intro he hN
          have hEq : N∩R=R := eq_of_subset_of_card_le inter_subset_right
            (by rw [he,show R.card=2 from card_pair hbd])
          have hbN : b∈N∩R := by rw [hEq]; simp [R]
          have hdN : d∈N∩R := by rw [hEq]; simp [R]
          exact hra (hNo a h hN (mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hbN).1).1)
            (mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hdN).1).1))
        have hKeep : 2≤(N\R).card := by
          by_contra! h
          exact hBad (by omega) (by omega)
        exact hKeep.trans (card_le_card hSub)
    · simp only [R,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hB
      · exact hD
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp haF
  exact ⟨u,v,(mem_sdiff.mp hu).2,(mem_sdiff.mp hv).2,hne,
    mem_cutNbrs.mp (mem_sdiff.mp hu).1,mem_cutNbrs.mp (mem_sdiff.mp hv).1⟩


private theorem oddu_matched_pair_needs_nonadjacent_common (G : SimpleGraph V) (A B : Finset V)
    (hDis : Disjoint A B) (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hClean : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    {b d e f v : V} (hb : b∈B) (hd : d∈B) (he : e∈B) (hf : f∈B)
    (hbe : G.Adj b e) (hdf : G.Adj d f) (hbd : b≠d)
    (hed : e≠d) (hfb : f≠b)
    (hv : v∈A) (hbv : G.Adj b v) (hdv : G.Adj d v) :
    ∃ a∈A.erase v, ((cutNbrs G a)\A).card=3 ∧ G.Adj a b ∧ G.Adj a d ∧ ¬G.Adj a v := by
  classical
  have hBA {a : V} (ha : a∈B) : a∉A := fun h=>Finset.disjoint_left.mp hDis h ha
  have hOne {r : V} (hr : r∈A) (hbr : G.Adj b r) (hdr : G.Adj d r) :
      ∃ a∈A.erase r, ((cutNbrs G a)\A).card=3 ∧ G.Adj a b ∧ G.Adj a d ∧ ¬G.Adj a r := by
    let U := A.erase r∪({b,d}:Finset V)
    have hOut : r∉U := by
      intro h
      rcases mem_union.mp h with h|h
      · exact (mem_erase.mp h).1 rfl
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim (fun h=>hBA hb (h ▸ hr)) (fun h=>hBA hd (h ▸ hr))
    have hE : e∉U := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hBA he (mem_of_mem_erase h)
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim hbe.ne.symm hed
    have hF' : f∉U := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hBA hf (mem_of_mem_erase h)
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim hfb hdf.ne.symm
    have hBK : 2≤(cutNbrs G b\U).card := one_lt_card.mpr ⟨r,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbr,hOut⟩,e,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbe,hE⟩,
      fun h=>hBA he (h ▸ hr)⟩
    have hDK : 2≤(cutNbrs G d\U).card := one_lt_card.mpr ⟨r,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hdr,hOut⟩,f,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hdf,hF'⟩,
      fun h=>hBA hf (h ▸ hr)⟩
    exact oddu_omission_pair_blocker_not_adj_retained G A hF hSize hClean hr (hBA hb) (hBA hd) hbd hBK hDK
  exact hOne hv hbv hdv

private theorem oddu_degree_three_rank_two_avoids_leaf
    (G : SimpleGraph V) {b z w : V} (hZ : cutNbrs G z={w})
    (hbD : (cutNbrs G b).card=3) (hbτ : 2≤triangleCount G b) : ¬G.Adj b z := by
  classical
  intro hbz
  have hW : b=w := by
    have h := mem_cutNbrs.mpr hbz.symm
    rwa [hZ,mem_singleton] at h
  have hS : incidentPairImage G b⊆((cutNbrs G b).erase z).powersetCard 2 := by
    intro P hP
    obtain ⟨hPN,hPC⟩ := mem_powersetCard.mp (incidentPairImage_sub G b hP)
    refine mem_powersetCard.mpr ⟨?_,hPC⟩
    intro r hr
    refine mem_erase.mpr ⟨?_,hPN hr⟩
    intro he
    subst r
    have ht : (P.erase z).card=1 := by rw [card_erase_of_mem hr,hPC]
    obtain ⟨t,ht⟩ := card_pos.mp (show 0<(P.erase z).card by omega)
    obtain ⟨htZ,htP⟩ := mem_erase.mp ht
    have hAdj := incidentPair_clique G b hP hr htP htZ.symm
    have h := mem_cutNbrs.mpr hAdj
    rw [hZ,mem_singleton,←hW] at h
    exact (mem_cutNbrs.mp (hPN htP)).ne h.symm
  have h := card_le_card hS
  rw [incidentPairImage_card,card_powersetCard,card_erase_of_mem (mem_cutNbrs.mpr hbz),hbD] at h
  have h1 : (3-1:ℕ).choose 2=1 := by decide
  omega

private theorem oddu_degree_three_nonadjacent_pair_rank_two
    (G : SimpleGraph V) {b v a : V} (hbD : (cutNbrs G b).card=3)
    (hbv : G.Adj b v) (hba : G.Adj b a) (hva : v≠a) (hNo : ¬G.Adj v a)
    (hLow : 2≤triangleCount G b) : triangleCount G b=2 := by
  classical
  have hP : {v,a}∈(cutNbrs G b).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset (mem_cutNbrs.mpr hbv)
      (singleton_subset_iff.mpr (mem_cutNbrs.mpr hba)),card_pair hva⟩
  have hMissing := nonadj_pair_not_incidentImage G b v a hNo hva
  have hS : incidentPairImage G b⊆((cutNbrs G b).powersetCard 2).erase {v,a} :=
    fun P hP' => mem_erase.mpr ⟨fun e=>hMissing (e ▸ hP'),incidentPairImage_sub G b hP'⟩
  have h := card_le_card hS
  rw [incidentPairImage_card,card_erase_of_mem hP,card_powersetCard,hbD] at h
  have h3 : (3:ℕ).choose 2=3 := by decide
  omega

theorem oddu_actual_33_surviving_fragile_nonempty_and_bounded
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c) (q : Bool)
    (hBig : (highSide G c q).card=16) :
    let F := oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)
    1≤F.card ∧ F.card≤4 := by
  classical
  let F := oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)
  change 1≤F.card ∧ F.card≤4
  refine ⟨?_,t33triple_total_effective_fragiles_le_four G hF hc hShape hn ht hh c hMax q hBig⟩
  by_contra! h
  have hClean (j : Bool) : ∀ a∈highSide G c j,3≤((cutNbrs G a)\highSide G c j).card := by
    intro a ha
    obtain ⟨u,v,hu,hv,huv,huG,hvG⟩ := highSide_omit G c hMax j a ha
    have h2 : 2≤((cutNbrs G a)\highSide G c j).card :=
      one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr huG,hu⟩,
        v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvG,hv⟩,huv⟩
    by_contra! h3
    have haF : a∈oddEffectiveFragile G c j := mem_filter.mpr ⟨ha,by omega⟩
    have haU : a∈F := by
      rcases (show j=q ∨ j= !q by cases j <;> cases q <;> decide) with rfl|rfl
      · exact mem_union_left _ haF
      · exact mem_union_right _ haF
    exact (not_lt_of_ge (show F.card≤0 by omega)) (card_pos.mpr ⟨a,haU⟩)
  exact oddu_no_actual_both_clean_t33_high31 G hF hc hShape hn ht hh c hMax q hBig
    (hClean q) (hClean (!q))

#print axioms oddu_actual_33_surviving_fragile_nonempty_and_bounded

theorem oddu_actual_33_large_clean_small_fragile_normal_form
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c) (q : Bool)
    (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q,3≤((cutNbrs G a)\highSide G c q).card) :
    let A := highSide G c q
    let B := highSide G c (!q)
    let F := oddEffectiveFragile G c (!q)
    1≤F.card ∧ F.card≤2 ∧
      (∀ b∈F, ∃ d∈B,G.Adj b d ∧ (cutNbrs G b∩B)={d} ∧
        (cutNbrs G b∩A).card=2 ∧ cutNbrs G b=({d}:Finset V)∪(cutNbrs G b∩A) ∧
        (∀ r∈B,∀ s∈B,G.Adj r s → r≠b → r≠d →
          (∀ p∈cutNbrs G b∩A,∀ t∈cutNbrs G b∩A,p≠t → G.Adj p t) →
          Disjoint (cutNbrs G b∩A) (cutNbrs G r∩A))) ∧
      (∀ b∈F,∀ d∈F,b≠d → Disjoint (cutNbrs G b∩A) (cutNbrs G d∩A)) := by
  classical
  dsimp only
  let A := highSide G c q
  let B := highSide G c (!q)
  let F := oddEffectiveFragile G c (!q)
  let H := highVertices G
  change 1≤F.card ∧ F.card≤2 ∧ _
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAB : A∪B=H := highSides_union G c q
  have hSize : A.card+1=((countSet G).card+1)/2 := by
    change (highSide G c q).card+1=_
    omega
  have hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1 :=
    fun b hb=>t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hC,hCover⟩ := t33lo_canonical_zero_partition G hShape hZero
  obtain ⟨l,hL⟩ := card_eq_one.mp (show (lowTwo G).card=1 by omega)
  have hl : l∈lowTwo G := by simp [hL]
  have hBSub : F⊆B := filter_subset _ _
  have hFHigh {b : V} (hb : b∈F) : b∈H := (highSide_mem.mp (hBSub hb)).1
  have hFD {b : V} (hb : b∈F) : (cutNbrs G b).card=3 :=
    odd_small_fragile_degree_three G c hMax q hSize hF hb
  have hFC : F.card≤2 := by
    have hS : F.image (triangleCount G)⊆Icc 2 3 := by
      intro n hn
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
      have h := triangleCount_le_choose_cutNbrs G b
      rw [hFD hb] at h
      exact mem_Icc.mpr ⟨hMin b (hFHigh hb),h.trans (by decide)⟩
    have h := card_le_card hS
    rwa [card_image_of_injOn (hInj.mono (fun _ hv=>hFHigh hv)),
      show (Icc 2 3 : Finset ℕ).card=2 by decide] at h
  have hFPos : 1≤F.card := by
    by_contra! h
    have hCB (b : V) (hb : b∈B) : 3≤((cutNbrs G b)\B).card := by
      obtain ⟨u,v,hu,hv,huv,huG,hvG⟩ := highSide_omit G c hMax (!q) b hb
      have h2 : 2≤((cutNbrs G b)\B).card := one_lt_card.mpr
        ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr huG,hu⟩,v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvG,hv⟩,huv⟩
      by_contra! h3
      have he : ((cutNbrs G b)\B).card=2 := by omega
      have hm : b∈F := mem_filter.mpr ⟨hb,he⟩
      have hp := card_pos.mpr (show F.Nonempty from ⟨b,hm⟩)
      omega
    exact oddu_no_actual_both_clean_t33_high31 G hF hc hShape hn ht hh c hMax q hBig hCleanA hCB
  have hRow {b : V} (hb : b∈F) :
      ∃ d∈B,G.Adj b d ∧ (cutNbrs G b∩B)={d} ∧ (cutNbrs G b∩A).card=2 ∧
        cutNbrs G b=({d}:Finset V)∪(cutNbrs G b∩A) := by
    have hbB := hBSub hb
    have hbO : (cutNbrs G b\B).card=2 := (mem_filter.mp hb).2
    have hPart := card_sdiff_add_card_inter (cutNbrs G b) B
    have hbD := hFD hb
    have hM : (cutNbrs G b∩B).card=1 := by omega
    obtain ⟨d,hd⟩ := card_eq_one.mp hM
    have hdM : d∈cutNbrs G b∩B := by rw [hd]; simp
    obtain ⟨hdN,hdB⟩ := mem_inter.mp hdM
    have hbd := mem_cutNbrs.mp hdN
    have hNoL := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hCleanA hbB hdB hbd hl
    have hNoZ := oddu_degree_three_rank_two_avoids_leaf G hZ hbD (hMin b (hFHigh hb))
    have hA : cutNbrs G b\B=cutNbrs G b∩A := by
      ext r
      constructor
      · intro hr
        obtain ⟨hrN,hrB⟩ := mem_sdiff.mp hr
        refine mem_inter.mpr ⟨hrN,?_⟩
        rcases hCover r with h|h|h
        · change r∈H at h
          rw [←hAB] at h
          exact (mem_union.mp h).elim id (fun h=>False.elim (hrB h))
        · have he : r=l := by simpa [hL] using h
          exact False.elim (hNoL (he ▸ mem_cutNbrs.mp hrN))
        · exact False.elim (hNoZ (h ▸ mem_cutNbrs.mp hrN))
      · intro hr
        obtain ⟨hrN,hrA⟩ := mem_inter.mp hr
        exact mem_sdiff.mpr ⟨hrN,fun h=>Finset.disjoint_left.mp hDis hrA h⟩
    have hRow : cutNbrs G b=({d}:Finset V)∪(cutNbrs G b∩A) := by
      rw [←hA,←hd,union_comm,sdiff_union_inter]
    exact ⟨d,hdB,hbd,hd,hA ▸ hbO,hRow⟩
  have hNon : ∀ b∈F, ∀ r∈F, ¬G.Adj b r := by
    intro b hb r hr hbr
    exact hbr.ne (hInj (hFHigh hb) (hFHigh hr)
      (odd_adjacent_degree_three_same_triangleCount G hbr (hFD hb) (hFD hr)
        (hMin b (hFHigh hb)) (hMin r (hFHigh hr))))
  refine ⟨hFPos,hFC,?_,?_⟩
  · intro b hb
    obtain ⟨d,hd,hbd,hbM,hbA,hbRow⟩ := hRow hb
    refine ⟨d,hd,hbd,hbM,hbA,hbRow,?_⟩
    intro r hr s hs hrs hrb hrd hClique
    apply Finset.disjoint_left.mpr
    intro v hvB hvR
    have hsb : s≠b := by
      intro he
      subst s
      have hm := mem_inter.mpr ⟨mem_cutNbrs.mpr hrs.symm,hr⟩
      rw [hbM,mem_singleton] at hm
      exact hrd hm
    obtain ⟨a,ha,_,hab,har,hNo⟩ := oddu_matched_pair_needs_nonadjacent_common
      G A B hDis hF hSize hCleanA (hBSub hb) hr hd hs hbd hrs hrb.symm hrd.symm hsb
      (mem_inter.mp hvB).2 (mem_cutNbrs.mp (mem_inter.mp hvB).1) (mem_cutNbrs.mp (mem_inter.mp hvR).1)
    exact hNo (hClique a (mem_inter.mpr ⟨mem_cutNbrs.mpr hab.symm,mem_of_mem_erase ha⟩)
      v hvB (mem_erase.mp ha).1)
  · intro b hb r hr hbr
    obtain ⟨d,hd,hbd,_,_,_⟩ := hRow hb
    obtain ⟨s,hs,hrs,_,_,_⟩ := hRow hr
    have hdr : d≠r := fun h=>hNon b hb r hr (h ▸ hbd)
    have hsb : s≠b := fun h=>hNon r hr b hb (h ▸ hrs)
    apply Finset.disjoint_left.mpr
    intro v hvB hvR
    have hbv := mem_cutNbrs.mp (mem_inter.mp hvB).1
    have hrv := mem_cutNbrs.mp (mem_inter.mp hvR).1
    obtain ⟨a,ha,_,hab,har,hNo⟩ := oddu_matched_pair_needs_nonadjacent_common
      G A B hDis hF hSize hCleanA (hBSub hb) (hBSub hr) hd hs hbd hrs hbr hdr hsb
      (mem_inter.mp hvB).2 hbv hrv
    have hne := (mem_erase.mp ha).1
    have hbτ := oddu_degree_three_nonadjacent_pair_rank_two G (hFD hb) hbv hab.symm
      hne.symm (fun h=>hNo h.symm) (hMin b (hFHigh hb))
    have hrτ := oddu_degree_three_nonadjacent_pair_rank_two G (hFD hr) hrv har.symm
      hne.symm (fun h=>hNo h.symm) (hMin r (hFHigh hr))
    exact hbr (hInj (hFHigh hb) (hFHigh hr) (hbτ.trans hrτ.symm))

#print axioms oddu_actual_33_large_clean_small_fragile_normal_form
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem oddu_actual_33_large_clean_split_matching_budget
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool)
    (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q,3≤((cutNbrs G a)\highSide G c q).card)
    {l x y : V} (hLow : lowTwo G={l}) (hx : x∈highSide G c q)
    (hy : y∈highSide G c (!q)) (hL : cutNbrs G l={x,y}) :
    let A := highSide G c q
    let B := highSide G c (!q)
    let k := (adjacentPairFamily G B).card
    1≤(cutNbrs G x∩A).card ∧
      (cutNbrs G x∩A).card+1≤(cutNbrs G x∩B).card ∧
      2*k+(cutNbrs G x∩B).card≤15 ∧ k≤6 := by
  classical
  dsimp only
  let A := highSide G c q
  let B := highSide G c (!q)
  let K := adjacentPairFamily G B
  let H := highVertices G
  change 1≤(cutNbrs G x∩A).card ∧
    (cutNbrs G x∩A).card+1≤(cutNbrs G x∩B).card ∧
    2*K.card+(cutNbrs G x∩B).card≤15 ∧ K.card≤6
  have hAB : A∪B=H := highSides_union G c q
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hBC : B.card=15 := by
    have h := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at h
    change A.card=16 at hBig
    omega
  have hl : l∈lowTwo G := by simp [hLow]
  have hxH := (highSide_mem.mp hx).1
  have hxColor := (highSide_mem.mp hx).2
  obtain ⟨hZero,hMin,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,hw,_,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hlH : l∉H := by
    intro h
    have h1 := mem_lowTwo.mp hl
    have h2 := mem_highVertices.mp h
    omega
  have hzH : z∉H := by
    intro h
    have h2 := mem_highVertices.mp h
    rw [hZ,card_singleton] at h2
    omega
  have hlz : l≠z := by
    intro he
    have h1 := mem_lowTwo.mp hl
    rw [he,hZ,card_singleton] at h1
    omega
  have hCover (v : V) : v∈A∪B ∨ v=l ∨ v=z := by
    rw [hAB]
    rcases hCover0 v with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [hLow] using h))
    · exact Or.inr (Or.inr h)
  have hStrict := oddu_split_low_support_strict_high_balance G c hMax A B hDis hx hy
    (fun a ha=>(highSide_mem.mp ha).2.trans hxColor.symm)
    (fun b hb=>(highSide_mem.mp hb).2.trans (by rw [hxColor]))
    (by rwa [hAB]) (by rwa [hAB]) hlz (by rwa [hAB]) hCover hL hZ
  let B' := B\cutNbrs G x
  have hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1 :=
    fun b hb=>t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  have hXM {b v : V} (hb : b∈B) (hv : v∈B) (hAdj : G.Adj b v) : b∈B' := by
    refine mem_sdiff.mpr ⟨hb,?_⟩
    intro hbx
    exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
      hb hv (mem_cutNbrs.mp hbx).symm hAdj (fun b hb _=>hCleanA b hb)
  have hSub : K⊆oddEdgePairs G B' := by
    intro P hP
    obtain ⟨b,v,hb,hv,hbv,rfl⟩ := (odd_mem_edgePairs G B P).mp hP
    exact (odd_mem_edgePairs G B' _).mpr ⟨b,v,hXM hb hv hbv,hXM hv hb hbv.symm,hbv,rfl⟩
  have hDeg : ∀ b∈B',(cutNbrs G b∩B').card≤1 := by
    intro b hb
    exact (card_le_card (inter_subset_inter (Subset.rfl) sdiff_subset)).trans
      (hBM b (mem_sdiff.mp hb).1)
  have hhalf := odd_degree_one_edges_double_card_le G B' hDeg
  have hKS : 2*K.card≤B'.card := (Nat.mul_le_mul_left 2 (card_le_card hSub)).trans hhalf
  have hPart := card_sdiff_add_card_inter B (cutNbrs G x)
  rw [inter_comm B] at hPart
  change B'.card+(cutNbrs G x∩B).card=B.card at hPart
  have hKcross : 2*K.card+(cutNbrs G x∩B).card≤15 := by omega
  have hIn : 1≤(cutNbrs G x∩A).card := by
    by_contra! hNo
    have hNoA {v : V} (hv : v∈cutNbrs G x) (hA : v∈A) : False := by
      have hp := card_pos.mpr (show (cutNbrs G x∩A).Nonempty from ⟨v,mem_inter.mpr ⟨hv,hA⟩⟩)
      omega
    have hS : incidentPairImage G x⊆({{l,y}}:Finset (Finset V)) := by
      intro P hP
      obtain ⟨hPN,hPC⟩ := mem_powersetCard.mp (incidentPairImage_sub G x hP)
      have hNoZ : z∉P := by
        intro hz
        have hzx := mem_cutNbrs.mp (hPN hz)
        have hW : x=w := by have h := mem_cutNbrs.mpr hzx.symm; rwa [hZ,mem_singleton] at h
        have hP' : (P.erase z).card=1 := by rw [card_erase_of_mem hz,hPC]
        obtain ⟨t,ht⟩ := card_pos.mp (show 0<(P.erase z).card by omega)
        obtain ⟨htz,htP⟩ := mem_erase.mp ht
        have htZ := incidentPair_clique G x hP hz htP htz.symm
        have h := mem_cutNbrs.mpr htZ
        rw [hZ,mem_singleton,←hW] at h
        exact (mem_cutNbrs.mp (hPN htP)).ne h.symm
      have hlP : l∈P := by
        by_contra h
        have hPB : P⊆B := by
          intro v hv
          rcases hCover v with he|he|he
          · exact (mem_union.mp he).elim (fun hA=>False.elim (hNoA (hPN hv) hA)) id
          · exact False.elim (h (he ▸ hv))
          · exact False.elim (hNoZ (he ▸ hv))
        obtain ⟨b,d,hbd,rfl⟩ := card_eq_two.mp hPC
        have hbP := mem_insert_self b ({d}:Finset V)
        have hdP := mem_insert_of_mem (mem_singleton_self d) (b:=b)
        have had := incidentPair_clique G x hP hbP hdP hbd
        exact (mem_sdiff.mp (hXM (hPB hbP) (hPB hdP) had)).2 (hPN hbP)
      apply mem_singleton.mpr
      refine eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        by_cases he : v=l
        · exact mem_insert.mpr (Or.inl he)
        · have hAdj := incidentPair_clique G x hP hlP hv (fun e=>he e.symm)
          have hh := mem_cutNbrs.mpr hAdj
          rw [hL] at hh
          have hvx : v≠x := (mem_cutNbrs.mp (hPN hv)).ne.symm
          exact mem_insert_of_mem ((mem_insert.mp hh).resolve_left hvx)
      · have hly : l≠y := fun e=>hlH (e.symm ▸ (highSide_mem.mp hy).1)
        rw [hPC,card_pair hly]
    have hτ := card_le_card hS
    rw [incidentPairImage_card,card_singleton] at hτ
    have h := hMin x hxH
    omega
  exact ⟨hIn,hStrict,hKcross,by omega⟩

#print axioms oddu_actual_33_large_clean_split_matching_budget
end Wowii384b.Kernel
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_union_pairwise_intersections
    {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    (S : Finset ι) (W : ι → Finset X)
    (h : ∀ i∈S, ∀ j∈S, i≠j → (W i ∩ W j).card ≤ 1) :
    (∑ i∈S,(W i).card) ≤ (S.biUnion W).card + S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ a∈S, ∀ b∈S, a≠b → (W a ∩ W b).card≤1 :=
      fun a ha b hb hab=> h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    have hInner : W i ∩ S.biUnion W ⊆ S.biUnion (fun j => W i ∩ W j) := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx2
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx1,hxj⟩⟩
    have hI := (card_le_card hInner).trans card_biUnion_le
    have hh := sum_le_sum (fun j hj=>h i (mem_insert_self i S) j
      (mem_insert_of_mem hj) (fun e=>hi (e.symm ▸ hj)))
    have hI' : (W i ∩ S.biUnion W).card≤S.card := by
      simpa using hI.trans hh
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi,Nat.choose_succ_succ,Nat.choose_one_right]
    change (W i).card + ∑ b∈S,(W b).card ≤ (W i ∪ S.biUnion W).card + (S.card + S.card.choose 2)
    have he := card_union_add_card_inter (W i) (S.biUnion W)
    have ht := ih hS
    omega

private theorem t33n_missing_lower (G : SimpleGraph V)
    (E C : Finset V) (hC : C⊆E) {m : ℕ}
    (h : ∀ v∈C, m ≤ ((E\cutNbrs G v).erase v).card) :
    let N : Finset (Finset V) := (by classical exact (E.powersetCard 2).filter (fun (T : Finset V) => ¬G.IsClique (↑T : Set V)))
    m*C.card ≤ N.card + C.card.choose 2 := by
  classical
  dsimp only
  let N := (E.powersetCard 2).filter (fun (T : Finset V) => ¬G.IsClique (↑T : Set V))
  let Q : V → Finset (Finset V) := fun v=>((E\cutNbrs G v).erase v).image (fun u=>{v,u})
  have hQCard (x : V) (hx : x∈C) : m ≤ (Q x).card := by
    apply (h x hx).trans_eq
    symm
    apply card_image_of_injOn
    intro u hu r _ hEq
    change ({x,u} : Finset V) = {x,r} at hEq
    have he : u ∈ ({x,r} : Finset V) := by rw [←hEq]; simp
    rcases mem_insert.mp he with h|h
    · exact ((mem_erase.mp hu).1 h).elim
    · exact mem_singleton.mp h
  have hQSub (x : V) (hx : x∈C) : Q x⊆N := by
    intro T hT
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hT
    obtain ⟨hux,huS⟩ := mem_erase.mp hu
    obtain ⟨huE,huN⟩ := mem_sdiff.mp huS
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (hC hx) (singleton_subset_iff.mpr huE),card_pair hux.symm⟩,?_⟩
    intro h
    exact huN (mem_cutNbrs.mpr (h (mem_insert_self x {u})
      (mem_insert_of_mem (mem_singleton_self u)) hux.symm))
  have hInt (v w : V) (hvw : v≠w) : (Q v∩Q w).card≤1 := by
    apply (card_le_card (t := {{v,w}}) ?_).trans_eq (card_singleton _)
    intro T hT
    obtain ⟨hTv,hTw⟩ := mem_inter.mp hT
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hTv
    obtain ⟨r,hr,hEq⟩ := mem_image.mp hTw
    have hWM : w ∈ ({v,u} : Finset V) := by rw [←hEq]; simp
    rcases mem_insert.mp hWM with he | he
    · exact (hvw he.symm).elim
    · simp [mem_singleton.mp he]
  have hU : C.biUnion Q ⊆ N := by
    intro T hT
    obtain ⟨v,hv,hTv⟩ := mem_biUnion.mp hT
    exact hQSub v hv hTv
  have hSum := t33n_union_pairwise_intersections C Q (fun v _ w _ hvw => hInt v w hvw)
  have hLo := sum_le_sum (fun v hv=>hQCard v hv)
  simp only [sum_const,smul_eq_mul] at hLo
  rw [mul_comm] at hLo
  exact (hLo.trans hSum).trans (Nat.add_le_add_right (card_le_card hU) _)

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem oddu_safe_pair_requires_blocker
    (G : SimpleGraph V) (B : Finset V) (hF : Fails G)
    (hSize : B.card + 2 = ((countSet G).card + 1) / 2)
    (hMinB : ∀ v ∈ B, 2 ≤ ((cutNbrs G v) \ B).card)
    {x u : V} (hx : x ∉ B) (hu : u ∉ B) (hxu : x ≠ u)
    (hX : 2 ≤ ((cutNbrs G x) \ (B ∪ {x,u})).card)
    (hU : 2 ≤ ((cutNbrs G u) \ (B ∪ {x,u})).card)
    (hAvoid : ∀ b∈B, ((cutNbrs G b)\B).card=2 → ¬G.Adj b x ∧ ¬G.Adj b u) :
    ∃ b ∈ B, ((cutNbrs G b) \ B).card = 3 ∧ G.Adj b x ∧ G.Adj b u := by
  let R : Finset V := {x,u}
  by_contra hNo
  have hD : Disjoint B R := disjoint_left.mpr (by
    intro v hvB hvR
    simp only [R, mem_insert, mem_singleton] at hvR
    rcases hvR with rfl | rfl
    · exact hx hvB
    · exact hu hvB)
  have hRc : R.card = 2 := card_pair hxu
  apply hF
  refine ⟨B∪R, ?_, by rw [card_union_of_disjoint hD,hRc,hSize]⟩
  intro v hv
  have hKeep : 2 ≤ ((cutNbrs G v) \ (B∪R)).card := by
    rcases mem_union.mp hv with hvB | hvR
    · let N := cutNbrs G v \ B
      have hMin : 2 ≤ N.card := hMinB v hvB
      have hSum := card_sdiff_add_card_inter N R
      have hLoss : (N∩R).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hRc
      have hR : (N∩R).card ≠ 2 ∨ N.card ≠ 3 := by
        by_contra! h
        have he : N∩R = R := eq_of_subset_of_card_le inter_subset_right (hRc.trans h.1.symm).le
        have h1 : x ∈ N∩R := by rw [he]; simp [R]
        have h2 : u ∈ N∩R := by rw [he]; simp [R]
        exact hNo ⟨v,hvB,h.2, mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp h1).1).1,
          mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp h2).1).1⟩
      change 2 ≤ (cutNbrs G v \ (B ⊔ R)).card
      rw [← sdiff_sdiff]
      change 2 ≤ (N\R).card
      by_cases hN : N.card=2
      · have hd : N∩R=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          obtain ⟨htN,htR⟩ := mem_inter.mp ht
          have hAdj := mem_cutNbrs.mp (mem_sdiff.mp htN).1
          simp only [R,mem_insert,mem_singleton] at htR
          exact htR.elim (fun h=>(hAvoid v hvB hN).1 (h ▸ hAdj))
            (fun h=>(hAvoid v hvB hN).2 (h ▸ hAdj))
        rw [hd,card_empty] at hSum
        omega
      · rcases hR with h | h <;> omega
    · simp only [R,mem_insert,mem_singleton] at hvR
      rcases hvR with rfl | rfl
      · exact hX
      · exact hU
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hKeep
  exact ⟨a,b,(mem_sdiff.mp ha).2,(mem_sdiff.mp hb).2,hn,
    mem_cutNbrs.mp (mem_sdiff.mp ha).1, mem_cutNbrs.mp (mem_sdiff.mp hb).1⟩



theorem oddu_actual_33_large_clean_two_small_fragiles_safe_branching_cap
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool)
    (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q,3≤((cutNbrs G a)\highSide G c q).card)
    (hSmallTwo : (oddEffectiveFragile G c (!q)).card=2) :
    (by classical
      let A := highSide G c q
      let F := oddEffectiveFragile G c (!q)
      let W := F.biUnion (fun b=>cutNbrs G b∩A)
      let E := (A\W).filter (fun a=>2≤(cutNbrs G a∩A).card)
      let D := (A\W).filter (fun a=>3≤(cutNbrs G a∩A).card)
      let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
      exact E.card≤5 ∧ D.card≤4 ∧ N.card≤3) := by
  classical
  dsimp only
  let A := highSide G c q
  let B := highSide G c (!q)
  let F := oddEffectiveFragile G c (!q)
  let W := F.biUnion (fun b=>cutNbrs G b∩A)
  let E := (A\W).filter (fun a=>2≤(cutNbrs G a∩A).card)
  let D := (A\W).filter (fun a=>3≤(cutNbrs G a∩A).card)
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  let T := B.filter (fun b=>((cutNbrs G b)\B).card=3)
  let P : V→Finset (Finset V) := fun b=>((cutNbrs G b)\B).powersetCard 2
  let Z : V→Finset (Finset V) := fun b=>(P b).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  change E.card≤5 ∧ D.card≤4 ∧ N.card≤3
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hBA {v : V} (hv : v∈A) : v∉B := fun hb=>Finset.disjoint_left.mp hDis hv hb
  have hBC : B.card=15 := by
    have h := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at h
    change A.card=16 at hBig
    omega
  have hSize : A.card+1=((countSet G).card+1)/2 := by
    change (highSide G c q).card+1=_
    omega
  have hSizeB : B.card+2=((countSet G).card+1)/2 := by omega
  have hMinB (b : V) (hb : b∈B) : 2≤((cutNbrs G b)\B).card := by
    obtain ⟨u,v,hu,hv,huv,huG,hvG⟩ := highSide_omit G c hMax (!q) b hb
    exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr huG,hu⟩,
        v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvG,hv⟩,huv⟩
  have hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1 :=
    fun b hb=>t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hFI : F.image (triangleCount G)=Icc 2 3 := by
    have hS : F.image (triangleCount G)⊆Icc 2 3 := by
      intro n hn
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
      have hD := odd_small_fragile_degree_three G c hMax q hSize hF hb
      have h₃ := triangleCount_le_choose_cutNbrs G b
      rw [hD] at h₃
      exact mem_Icc.mpr ⟨hMin b (highSide_mem.mp (mem_filter.mp hb).1).1,h₃.trans (by decide)⟩
    apply eq_of_subset_of_card_le hS
    have hInject : Set.InjOn (triangleCount G) (↑F : Set V) :=
      hInj.mono (fun _ h=>(highSide_mem.mp (mem_filter.mp h).1).1)
    rw [card_image_of_injOn hInject,
      show (Icc 2 3 : Finset ℕ).card=2 by decide]
    exact hSmallTwo.ge
  have hRank4 {b : V} (hb : b∈T) : 4≤triangleCount G b := by
    by_contra! h
    obtain ⟨hbB,hb3⟩ := mem_filter.mp hb
    have hLow := hMin b (highSide_mem.mp hbB).1
    have hM : triangleCount G b∈F.image (triangleCount G) := by
      rw [hFI]
      exact mem_Icc.mpr ⟨hLow,by omega⟩
    obtain ⟨r,hr,he⟩ := mem_image.mp hM
    have heq := hInj (highSide_mem.mp (mem_filter.mp hr).1).1 (highSide_mem.mp hbB).1 he
    subst r
    have h2 := (mem_filter.mp hr).2
    change ((cutNbrs G b)\B).card=2 at h2
    omega
  have hRankZ {b : V} (hb : b∈T) : (Z b).card+triangleCount G b≤6 := by
    have hbR := (mem_filter.mp hb).2
    have hbM := hBM b (mem_filter.mp hb).1
    have hbPart := card_sdiff_add_card_inter (cutNbrs G b) B
    have hbDeg : (cutNbrs G b).card≤4 := by omega
    have hDis : Disjoint (Z b) (incidentPairImage G b) := Finset.disjoint_left.mpr
      (fun _ h1 h2=>(mem_filter.mp h1).2 (fun _ hu _ hv hne=>incidentPair_clique G b h2 hu hv hne))
    have hS : Z b∪incidentPairImage G b⊆(cutNbrs G b).powersetCard 2 := by
      intro T hT
      rcases mem_union.mp hT with h|h
      · obtain ⟨hP,hC⟩ := mem_powersetCard.mp (mem_filter.mp h).1
        exact mem_powersetCard.mpr ⟨hP.trans sdiff_subset,hC⟩
      · exact incidentPairImage_sub G b h
    have h := card_le_card hS
    rw [card_union_of_disjoint hDis,incidentPairImage_card,card_powersetCard] at h
    exact h.trans ((Nat.choose_le_choose 2 hbDeg).trans (by decide))
  have hTR : T.image (triangleCount G)⊆Icc 4 6 := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    have h := hRankZ hb
    exact mem_Icc.mpr ⟨hRank4 hb,by omega⟩
  have hTInj : Set.InjOn (triangleCount G) (↑T : Set V) :=
    hInj.mono (fun _ h=>(highSide_mem.mp (mem_filter.mp h).1).1)
  have hTC : T.card≤3 := by
    have h := card_le_card hTR
    rwa [card_image_of_injOn hTInj,show (Icc 4 6 : Finset ℕ).card=3 by decide] at h
  have hAvoid {u : V} (hu : u∈A\W) {b : V} (hb : b∈B)
      (hb2 : ((cutNbrs G b)\B).card=2) : ¬G.Adj b u := by
    intro h
    have hbF : b∈F := mem_filter.mpr ⟨hb,hb2⟩
    exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨b,hbF,
      mem_inter.mpr ⟨mem_cutNbrs.mpr h,(mem_sdiff.mp hu).1⟩⟩)
  have hBlock {u v : V} (hu : u∈A\W) (hv : v∈A\W) (hne : u≠v)
      (huN : 2≤((cutNbrs G u)\(B∪{u,v})).card)
      (hvN : 2≤((cutNbrs G v)\(B∪{u,v})).card) :
      ∃ b∈T, {u,v}∈P b := by
    have huB := hBA (mem_sdiff.mp hu).1
    have hvB := hBA (mem_sdiff.mp hv).1
    obtain ⟨b,hb,hbR,hbu,hbv⟩ := oddu_safe_pair_requires_blocker G B hF hSizeB
      hMinB huB hvB hne huN hvN (fun _ hb he=>⟨hAvoid hu hb he,hAvoid hv hb he⟩)
    exact ⟨b,mem_filter.mpr ⟨hb,hbR⟩,mem_powersetCard.mpr
      ⟨insert_subset (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbu,huB⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbv,hvB⟩)),card_pair hne⟩⟩
  have hKeeps {u v : V} (hm : 2≤((cutNbrs G u∩A).erase v).card) :
      2≤((cutNbrs G u)\(B∪{u,v})).card := by
    apply hm.trans
    apply card_le_card
    intro r hr
    obtain ⟨hrv,hr⟩ := mem_erase.mp hr
    obtain ⟨hrN,hrA⟩ := mem_inter.mp hr
    refine mem_sdiff.mpr ⟨hrN,?_⟩
    intro h
    rcases mem_union.mp h with h|h
    · exact hBA hrA h
    · simp only [mem_insert,mem_singleton] at h
      exact h.elim (mem_cutNbrs.mp hrN).ne.symm hrv
  have hKeepE {u v : V} (hu : u∈E) (hNo : ¬G.Adj u v) :
      2≤((cutNbrs G u)\(B∪{u,v})).card := by
    apply hKeeps
    rw [erase_eq_of_notMem (fun h=>hNo (mem_cutNbrs.mp (mem_inter.mp h).1))]
    exact (mem_filter.mp hu).2
  have hKeepD {u v : V} (hu : u∈D) :
      2≤((cutNbrs G u)\(B∪{u,v})).card := by
    apply hKeeps
    have h := (mem_filter.mp hu).2
    by_cases hm : v∈cutNbrs G u∩A
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  have hDS : D.powersetCard 2⊆T.biUnion P := by
    intro Q hQ
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hQ
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hCard
    have hu := hSub (mem_insert_self u {v})
    have hv := hSub (mem_insert_of_mem (mem_singleton_self v))
    obtain ⟨b,hb,hP⟩ := hBlock ((mem_filter.mp hu).1) ((mem_filter.mp hv).1) hne (hKeepD hu)
      (by simpa only [pair_comm] using (hKeepD (v:=u) hv))
    exact mem_biUnion.mpr ⟨b,hb,hP⟩
  have hD4 : D.card≤4 := by
    have hBound := (card_le_card hDS).trans card_biUnion_le
    have hSum : (∑ b∈T,(P b).card)=3*T.card := by
      calc
        _ = ∑ b∈T,3 := by
          apply sum_congr rfl
          intro b hb
          change (((cutNbrs G b)\B).powersetCard 2).card=3
          rw [card_powersetCard,(mem_filter.mp hb).2]
          decide
        _ = _ := by simp [Nat.mul_comm]
    rw [card_powersetCard,hSum] at hBound
    by_contra! h
    have hh := Nat.choose_le_choose 2 (show 5≤D.card by omega)
    have h5 : (5:ℕ).choose 2=10 := by decide
    omega
  have hNS : N⊆T.biUnion Z := by
    intro Q hQ
    obtain ⟨hQ,hNon⟩ := mem_filter.mp hQ
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hQ
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hCard
    have hu := hSub (mem_insert_self u {v})
    have hv := hSub (mem_insert_of_mem (mem_singleton_self v))
    have hNo : ¬G.Adj u v := by
      intro h
      have hp := (odd_mem_edgePairs G E ({u,v}:Finset V)).mpr ⟨u,v,hu,hv,h,rfl⟩
      exact hNon (mem_filter.mp hp).2
    obtain ⟨b,hb,hP⟩ := hBlock ((mem_filter.mp hu).1) ((mem_filter.mp hv).1) hne (hKeepE hu hNo)
      (by simpa only [pair_comm] using (hKeepE hv (fun h=>hNo h.symm)))
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hP,hNon⟩⟩
  have hN : N.card≤3 := by
    calc
      _ ≤ (T.biUnion Z).card := card_le_card hNS
      _ ≤ ∑ b∈T,(Z b).card := card_biUnion_le
      _ ≤ ∑ b∈T,(6-triangleCount G b) := sum_le_sum (fun b hb=>by have := hRankZ hb; omega)
      _ = ∑ n∈T.image (triangleCount G),(6-n) := (sum_image hTInj).symm
      _ ≤ ∑ n∈Icc 4 6,(6-n) := sum_le_sum_of_subset_of_nonneg hTR (fun _ _ _=>Nat.zero_le _)
      _ = 3 := by decide
  have hE5 : E.card≤5 := by
    by_contra! hE
    have hDE : D⊆E := by
      intro a ha
      obtain ⟨ha,hd⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha,by omega⟩
    have hED := card_sdiff_add_card_eq_card hDE
    obtain ⟨C,hC,hC2⟩ := exists_subset_card_eq (show 2≤(E\D).card by omega)
    have h := t33n_missing_lower G E C (hC.trans sdiff_subset) (m:=3) (by
      intro a ha
      obtain ⟨haE,haD⟩ := mem_sdiff.mp (hC ha)
      have haA := (mem_filter.mp haE).1
      have hDeg : (cutNbrs G a∩A).card≤2 := by
        by_contra! he
        exact haD (mem_filter.mpr ⟨haA,he⟩)
      have haNo : a∈E\cutNbrs G a := mem_sdiff.mpr ⟨haE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
      have hPart := card_sdiff_add_card_inter E (cutNbrs G a)
      have hh := card_erase_of_mem haNo
      have hN : (E∩cutNbrs G a).card≤(cutNbrs G a∩A).card := by
        rw [inter_comm E]
        exact card_le_card (inter_subset_inter Subset.rfl ((filter_subset _ _).trans sdiff_subset))
      omega)
    change 3*C.card≤N.card+C.card.choose 2 at h
    rw [hC2,show (2:ℕ).choose 2=1 by decide] at h
    omega
  exact ⟨hE5,hD4,hN⟩

#print axioms oddu_actual_33_large_clean_two_small_fragiles_safe_branching_cap
end Wowii384b.Kernel
