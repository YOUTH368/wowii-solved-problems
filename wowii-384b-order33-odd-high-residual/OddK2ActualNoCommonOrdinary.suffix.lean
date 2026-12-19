/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
set_option maxHeartbeats 4000000
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the actual two-tie center, no opposite degree-three high can be
adjacent to both degree-four ties. No global degree-three uniqueness assumed. -/
theorem odd_t31_h29_two_ties_no_ordinary_common_support
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : OddMaxColoring G) (b : Bool) (hA : (highSide G c.1 b).card=15)
    (x y r : V) (hxy : x≠y) (hx : x∈oddD4Ties G c.1) (hy : y∈oddD4Ties G c.1)
    (hrQ : r∈highSide G c.1 (!b)) (hr3 : (cutNbrs G r).card=3)
    (hrx : G.Adj r x) (hry : G.Adj r y) : False := by
  classical
  let M := oddD4Mobile G c
  let P := highSide G c.1 b\M
  let Q := highSide G c.1 (!b)
  have hM2 := odd_t31_h29_d4_mobile_card_le_two G hc hShape hn hh ht hF c
  have hxM : x∈M := mem_oddD4Mobile.mpr ⟨c,Reachable.refl _,hx⟩
  have hyM : y∈M := mem_oddD4Mobile.mpr ⟨c,Reachable.refl _,hy⟩
  have hM : M={x,y} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hxM,singleton_subset_iff.mpr hyM⟩)
    (by rw [card_pair hxy]; exact hM2)).symm
  have hTie := odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF c.1 c.2 b hA
  have hxFrag := (mem_filter.mp (hTie ▸ hx)).1
  have hyFrag := (mem_filter.mp (hTie ▸ hy)).1
  have hxA := (mem_filter.mp hxFrag).1
  have hyA := (mem_filter.mp hyFrag).1
  have hxb := (highSide_mem.mp hxA).2
  have hMS : M⊆highSide G c.1 b := by
    rw [hM]
    exact insert_subset_iff.mpr ⟨hxA,singleton_subset_iff.mpr hyA⟩
  have hCenterSide : highSide G c.1 b = P∪{x,y} := by
    change highSide G c.1 b=(highSide G c.1 b\M)∪{x,y}
    rw [←hM,sdiff_union_of_subset hMS]
  have hP : P.card=13 := by
    change (highSide G c.1 b\M).card=13
    rw [card_sdiff_of_subset hMS,hA,hM,card_pair hxy]
  have hQ : Q.card=14 := by
    have h := highSide_card_add G c.1 b
    rw [hA,hh] at h
    exact (by omega : (highSide G c.1 (!b)).card=14)
  have hPQ : Disjoint P Q := (highSides_disjoint G c.1 b).mono_left sdiff_subset
  have hPM : Disjoint P M := Finset.disjoint_left.mpr (fun _ hp=> (mem_sdiff.mp hp).2)
  have hQM : Disjoint Q M := (highSides_disjoint G c.1 b).symm.mono_right hMS
  have hH : highVertices G=(P∪Q)∪M := by
    calc
      _ = highSide G c.1 b∪Q := (highSides_union G c.1 b).symm
      _ = (P∪M)∪Q := by rw [hCenterSide,hM]
      _ = _ := by ac_rfl
  have hH' : highVertices G=(P∪Q)∪{x,y} := hH.trans (congrArg _ hM)
  have hxN := (odd_t31_h29_degree_four_tie_actual G hc hShape hn hh ht hF c.1 c.2 b hA
    (mem_oddD4Ties.mp hx).1 (mem_oddD4Ties.mp hx).2).2
  have hyN := (odd_t31_h29_degree_four_tie_actual G hc hShape hn hh ht hF c.1 c.2 b hA
    (mem_oddD4Ties.mp hy).1 (mem_oddD4Ties.mp hy).2).2
  have hAd := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF c hx hy hxy
  let dx : OddMaxColoring G := ⟨Function.update c.1 x (!c.1 x),
    odd_tie_profile_flip_max G c.1 c.2 x (mem_oddD4Ties.mp hx).2⟩
  have hdx : (oddD4FlipGraph G).Adj c dx := ⟨x,hx,rfl⟩
  have hS0 : oddD4State G c c (!b)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvM,hvcol⟩ := mem_filter.mp hv
    have hh' := (highSide_mem.mp (hMS hvM)).2
    rw [hh'] at hvcol
    cases b <;> contradiction
  have hSx : oddD4State G c dx (!b)={x} := by
    rw [oddD4State_flip G c c dx (!b) (Reachable.refl _) hx rfl,hS0,
      if_neg (by rw [hxb]; cases b <;> decide)]
    rfl
  have hQM0 : highSide G c.1 (!b)\M=Q :=
    (Finset.sdiff_eq_self_iff_disjoint).mpr hQM
  have hAx : highSide G dx.1 (!b)=Q∪{x} := by
    rw [oddD4_highSide_fixed_union G c dx (!b) hdx.reachable,hSx,hQM0]
  have hCountQ (v : V) (hV : cutNbrs G v⊆highVertices G)
      (hf : v∈oddEffectiveFragile G c.1 b) : (cutNbrs G v∩Q).card=2 := by
    have hOut : cutNbrs G v\highSide G c.1 b=cutNbrs G v∩Q := by
      ext u
      simp only [mem_inter,mem_sdiff]
      constructor
      · rintro ⟨hu,hn⟩
        exact ⟨hu,(mem_union.mp ((highSides_union G c.1 b).symm ▸ hV hu)).resolve_left hn⟩
      · rintro ⟨hu,hq⟩
        exact ⟨hu,fun hs=>Finset.disjoint_left.mp (highSides_disjoint G c.1 b) hs hq⟩
    rw [←hOut]
    exact (mem_filter.mp hf).2
  have hxQ := hCountQ x hxN hxFrag
  have hyQ := hCountQ y hyN hyFrag
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hSupport (r : V) (hrQ : r∈Q) (hr3 : (cutNbrs G r).card=3)
      (hrx : G.Adj r x) (hry : G.Adj r y) :
      ∃ p∈P, cutNbrs G r={x,y,p} ∧ (G.Adj p x ∨ G.Adj p y) := by
    have hrH := (highSide_mem.mp hrQ).1
    have hXsub : ({x,y}:Finset V)⊆cutNbrs G r :=
      insert_subset_iff.mpr ⟨mem_cutNbrs.mpr hrx,singleton_subset_iff.mpr (mem_cutNbrs.mpr hry)⟩
    obtain ⟨p,hNp⟩ := card_eq_one.mp (show (cutNbrs G r\{x,y}).card=1 by
      rw [card_sdiff_of_subset hXsub,hr3,card_pair hxy])
    have hpD : p∈cutNbrs G r\{x,y} := hNp.symm ▸ mem_singleton_self _
    have hpN := (mem_sdiff.mp hpD).1
    have hpx : p≠x := fun he=>(mem_sdiff.mp hpD).2 (he.symm ▸ mem_insert_self _ _)
    have hpy : p≠y := fun he=>(mem_sdiff.mp hpD).2 (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hNr : cutNbrs G r={x,y,p} := by
      calc
        _ = (cutNbrs G r\{x,y})∪{x,y} := (sdiff_union_of_subset hXsub).symm
        _ = _ := by rw [hNp,union_comm]; simp [insert_union]
    have hpH : p∈highVertices G := by
      by_contra h
      have hpx' : ¬G.Adj p x := fun he=>h (hxN (mem_cutNbrs.mpr he.symm))
      have hpy' : ¬G.Adj p y := fun he=>h (hyN (mem_cutNbrs.mpr he.symm))
      have hr1 := odd_k2_three_neighbor_rank_if_last_isolated G hNr hpx' hpy'
      have h2 := hMin _ hrH
      omega
    have hpQ : p∉Q := by
      intro hpQ
      have hpDx := (highSide_mem.mp (hAx.symm ▸ mem_union_left ({x}:Finset V) hpQ)).2
      have hrDx := (highSide_mem.mp (hAx.symm ▸ mem_union_left ({x}:Finset V) hrQ)).2
      have hxDx := (highSide_mem.mp (hAx.symm ▸ mem_union_right Q (mem_singleton_self x))).2
      have hSub : crossNbrs G dx.1 r⊆{y} := by
        intro u hu
        obtain ⟨ha,hCross⟩ := mem_crossNbrs.mp hu
        have huN : u∈cutNbrs G r := mem_cutNbrs.mpr ha
        rw [hNr] at huN
        rcases ((by simpa only [mem_insert,mem_singleton] using huN):u=x∨u=y∨u=p) with h|h|h
        · exact (hCross (by rw [h,hrDx,hxDx])).elim
        · exact mem_singleton.mpr h
        · exact (hCross (by rw [h,hrDx,hpDx])).elim
      have huC := (card_le_card hSub).trans_eq (card_singleton y)
      let f := Function.update dx.1 r (!dx.1 r)
      have hSt := dx.2 f
      have hSum := flip_row_sum G dx.1 r
      change rowCost G dx.1 r + rowCost G f r = _ at hSum
      have hDiff : rowCost G f r≤rowCost G dx.1 r := by
        rw [cutScore_split G dx.1 r,cutScore_split G f r, maxCut_flip_sub G dx.1 r] at hSt
        omega
      simp only [rowCost_eq_card] at hDiff hSum
      omega
    have hpP : p∈P := by
      rw [hH] at hpH
      rcases mem_union.mp hpH with hpq|hm
      · exact (mem_union.mp hpq).resolve_right hpQ
      · change p∈M at hm
        rw [hM] at hm
        exact (((by simpa only [mem_insert,mem_singleton] using hm):p=x∨p=y).elim hpx hpy).elim
    have hpMobile : G.Adj p x ∨ G.Adj p y := by
      by_contra! h
      have h1 := odd_k2_three_neighbor_rank_if_last_isolated G hNr h.1 h.2
      have h2 := hMin r hrH
      omega
    exact ⟨p,hpP,hNr,hpMobile⟩
  obtain ⟨p,hpP,hNp,_⟩ := hSupport r hrQ hr3 hrx hry
  have hrH := (highSide_mem.mp hrQ).1
  have hRank (v u : V) (hvM : v∈M) (huM : u∈M)
      (hv : (cutNbrs G v).card=4) (hu : (cutNbrs G u).card=4)
      (hvQ : (cutNbrs G v∩Q).card=2) (had : G.Adj v u) (hvr : G.Adj v r) :
      triangleCount G v≤4 := by
    have hvH : v∈highVertices G := hH.symm ▸ mem_union_right _ hvM
    have huH : u∈highVertices G := hH.symm ▸ mem_union_right _ huM
    have hne : triangleCount G v≠triangleCount G u := fun he=>had.ne (hInj hvH huH he)
    have h5 := odd_p4_degree_four_adj_triangle_ne_le_five G had hv hu hne
    by_contra h4
    have ht5 : triangleCount G v=5 := by omega
    let B := cutNbrs G v∩Q
    have hrB : r∈B := mem_inter.mpr ⟨mem_cutNbrs.mpr hvr,hrQ⟩
    obtain ⟨a,ha⟩ := card_eq_one.mp (show (B.erase r).card=1 by
      rw [card_erase_of_mem hrB]; exact congrArg (fun n : ℕ => n-1) hvQ)
    have haE : a∈B.erase r := ha.symm ▸ mem_singleton_self _
    have har : a≠r := (mem_erase.mp haE).1
    obtain ⟨hvaN,haQ⟩ := mem_inter.mp (mem_erase.mp haE).2
    have hnr : ¬G.Adj r a := by
      intro he
      have hq := mem_cutNbrs.mpr he
      rw [hNp] at hq
      rcases ((by simpa only [mem_insert,mem_singleton] using hq):a=x∨a=y∨a=p)
        with rfl|rfl|rfl
      · exact Finset.disjoint_left.mp hQM haQ hxM
      · exact Finset.disjoint_left.mp hQM haQ hyM
      · exact Finset.disjoint_left.mp hPQ hpP haQ
    let N := cutNbrs G v
    have huN : u∈N := mem_cutNbrs.mpr had
    have hvN : v∉N := fun h => (mem_cutNbrs.mp h).ne rfl
    have hsub : insert v (N.erase u)⊆cutNbrs G u := by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact mem_cutNbrs.mpr had.symm
      · obtain ⟨hwu,hwN⟩ := mem_erase.mp hw
        have hpair : ({u,w}:Finset V)≠{r,a} := by
          intro he
          have hm : u∈({r,a}:Finset V) := he ▸ mem_insert_self _ _
          have huQ : u∈Q := by
            rcases ((by simpa only [mem_insert,mem_singleton] using hm):u=r∨u=a) with rfl|rfl
            · exact hrQ
            · exact haQ
          exact Finset.disjoint_left.mp hQM huQ huM
        exact mem_cutNbrs.mpr (adjacent_of_degree_four_single_nonedge_saturated G
          hv ht5 hvr (mem_cutNbrs.mp hvaN) har.symm hnr had (mem_cutNbrs.mp hwN) hwu.symm hpair)
    have hcard : (insert v (N.erase u)).card=4 := by
      rw [card_insert_of_notMem (fun h=>hvN (mem_erase.mp h).2),card_erase_of_mem huN]
      exact congrArg (fun n : ℕ => n) (show N.card-1+1=4 by
        change (cutNbrs G v).card-1+1=4; omega)
    have hSet := eq_of_subset_of_card_le hsub (by rw [hu,hcard])
    apply hne
    apply odd_closed_twins_triangleCount G v u had.ne
    intro w hwv hwu
    rw [←mem_cutNbrs,←mem_cutNbrs,←hSet,mem_insert,mem_erase]
    simp [hwv,hwu,N]
  have hx4 := (mem_oddD4Ties.mp hx).1
  have hy4 := (mem_oddD4Ties.mp hy).1
  have hxτ := hRank x y hxM hyM hx4 hy4 hxQ hAd hrx.symm
  have hyτ := hRank y x hyM hxM hy4 hx4 hyQ hAd.symm hry.symm
  have hUni (s : V) (hsH : s∈highVertices G) (hs3 : (cutNbrs G s).card=3) : s=r := by
    by_contra hsr
    have hrτ : triangleCount G r≤3 := by
      rw [odd_triangleCount_eq_edgePairs]
      exact (odd_edgePairs_card_le_choose G _).trans_eq (by rw [hr3]; decide)
    have hsτ : triangleCount G s≤3 := by
      rw [odd_triangleCount_eq_edgePairs]
      exact (odd_edgePairs_card_le_choose G _).trans_eq (by rw [hs3]; decide)
    have hsrτ : triangleCount G s≠triangleCount G r := fun he=>hsr (hInj hsH hrH he)
    have hxH := (highSide_mem.mp hxA).1
    have hyH := (highSide_mem.mp hyA).1
    have hxyτ : triangleCount G x≠triangleCount G y := fun he=>hxy (hInj hxH hyH he)
    have hxrτ : triangleCount G x≠triangleCount G r := fun he=>hrx.ne.symm (hInj hxH hrH he)
    have hyrτ : triangleCount G y≠triangleCount G r := fun he=>hry.ne.symm (hInj hyH hrH he)
    have hxsτ : triangleCount G x≠triangleCount G s := fun he=>by
      have hxS := hInj hxH hsH he
      rw [←hxS,hx4] at hs3
      omega
    have hysτ : triangleCount G y≠triangleCount G s := fun he=>by
      have hyS := hInj hyH hsH he
      rw [←hyS,hy4] at hs3
      omega
    have hr2 := hMin r hrH
    have hs2 := hMin s hsH
    have hx2 := hMin x hxH
    have hy2 := hMin y hyH
    omega
  exact odd_t31_h29_two_ties_no_unique_ordinary_common_support G hc hShape hn hh ht hF
    c b hA x y r hxy hx hy hrQ hr3 hUni hrx hry

#print axioms odd_t31_h29_two_ties_no_ordinary_common_support
end Wowii384b.Kernel
