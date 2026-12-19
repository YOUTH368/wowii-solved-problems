/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
set_option maxHeartbeats 4000000
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_k2_three_neighbor_rank_if_last_isolated
    (G : SimpleGraph V) {r x y p : V} (hN : cutNbrs G r={x,y,p})
    (hx : ¬G.Adj p x) (hy : ¬G.Adj p y) : triangleCount G r≤1 := by
  classical
  have hs : oddEdgePairs G (cutNbrs G r)⊆oddEdgePairs G {x,y} := by
    intro e he
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := (odd_mem_edgePairs G _ _).mp he
    rw [hN] at ha hb
    have hkeep (a b : V) (ha : a∈({x,y,p}:Finset V)) (hb : b∈({x,y,p}:Finset V))
        (had : G.Adj a b) : a∈({x,y}:Finset V) := by
      rcases ((by simpa only [mem_insert,mem_singleton] using ha):a=x∨a=y∨a=p) with h|h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_singleton.mpr h)
      · subst a
        rcases ((by simpa only [mem_insert,mem_singleton] using hb):b=x∨b=y∨b=p) with h|h|h
        · exact (hx (h ▸ had)).elim
        · exact (hy (h ▸ had)).elim
        · exact (had.ne h.symm).elim
    exact (odd_mem_edgePairs G _ _).mpr ⟨a,b,hkeep a b ha hb hab,hkeep b a hb ha hab.symm,hab,rfl⟩
  rw [odd_triangleCount_eq_edgePairs]
  exact (card_le_card hs).trans ((odd_edgePairs_card_le_choose G _).trans
    ((Nat.choose_le_choose 2 (show ({x,y}:Finset V).card≤2 from
      (card_insert_le x ({y}:Finset V)).trans_eq (by rw [card_singleton]))).trans_eq rfl))

/-- A common degree-three high opposite two simultaneous degree-four ties
is impossible when it is the graph's sole degree-three high. -/
theorem odd_t31_h29_two_ties_no_unique_ordinary_common_support
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : OddMaxColoring G) (b : Bool) (hA : (highSide G c.1 b).card=15)
    (x y r : V) (hxy : x≠y) (hx : x∈oddD4Ties G c.1) (hy : y∈oddD4Ties G c.1)
    (hrQ : r∈highSide G c.1 (!b)) (hr3 : (cutNbrs G r).card=3)
    (hUni : ∀ v∈highVertices G, (cutNbrs G v).card=3 → v=r)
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
  have hyb := (highSide_mem.mp hyA).2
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
  have hrxNe := hrx.ne
  have hryNe := hry.ne
  have hrH := (highSide_mem.mp hrQ).1
  have hrCol := (highSide_mem.mp hrQ).2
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
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hpH : p∈highVertices G := by
    by_contra h
    have hpx' : ¬G.Adj p x := fun he=>h (hxN (mem_cutNbrs.mpr he.symm))
    have hpy' : ¬G.Adj p y := fun he=>h (hyN (mem_cutNbrs.mpr he.symm))
    have hr1 := odd_k2_three_neighbor_rank_if_last_isolated G hNr hpx' hpy'
    have h2 := hMin _ hrH
    omega
  let dx : OddMaxColoring G := ⟨Function.update c.1 x (!c.1 x),
    odd_tie_profile_flip_max G c.1 c.2 x (mem_oddD4Ties.mp hx).2⟩
  let dy : OddMaxColoring G := ⟨Function.update c.1 y (!c.1 y),
    odd_tie_profile_flip_max G c.1 c.2 y (mem_oddD4Ties.mp hy).2⟩
  have hdx : (oddD4FlipGraph G).Adj c dx := ⟨x,hx,rfl⟩
  have hdy : (oddD4FlipGraph G).Adj c dy := ⟨y,hy,rfl⟩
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
  have hSy : oddD4State G c dy (!b)={y} := by
    rw [oddD4State_flip G c c dy (!b) (Reachable.refl _) hy rfl,hS0,
      if_neg (by rw [hyb]; cases b <;> decide)]
    rfl
  have hQM0 : highSide G c.1 (!b)\M=Q :=
    (Finset.sdiff_eq_self_iff_disjoint).mpr hQM
  have hAx : highSide G dx.1 (!b)=Q∪{x} := by
    rw [oddD4_highSide_fixed_union G c dx (!b) hdx.reachable,hSx,hQM0]
  have hAy : highSide G dy.1 (!b)=Q∪{y} := by
    rw [oddD4_highSide_fixed_union G c dy (!b) hdy.reachable,hSy,hQM0]
  have hLx : (Q∪({x}:Finset V)).card=15 := by
    rw [card_union_of_disjoint (hQM.mono_right (singleton_subset_iff.mpr hxM)),hQ,card_singleton]
  have hLy : (Q∪({y}:Finset V)).card=15 := by
    rw [card_union_of_disjoint (hQM.mono_right (singleton_subset_iff.mpr hyM)),hQ,card_singleton]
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
  have hFragD (d : OddMaxColoring G) (s : V)
      (hDmax : (oddD4FlipGraph G).Reachable c d)
      (hSide : highSide G d.1 (!b)=Q∪{s}) (hL : (Q∪({s}:Finset V)).card=15)
      (hsTie : s∈oddD4Ties G d.1) (hsM : s∈M) :
      OddP3CleanCut G (Q∪{s}) {s,r} := by
    refine ⟨d.1,!b,d.2,hSide,?_⟩
    have hEq : oddD4Ties G d.1=(oddEffectiveFragile G d.1 (!b)).filter
        (fun v=>(cutNbrs G v).card=4) :=
      odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF d.1 d.2 (!b) (hSide.symm ▸ hL)
    have hrOut (u : V) (hu : u∈({x,y}:Finset V)) (hne : u≠s) :
        cutNbrs G r\(Q∪{s})={u,p} := by
      have hsu : ({x,y}:Finset V)={s,u} := by
        symm
        exact eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hM ▸ hsM,singleton_subset_iff.mpr hu⟩)
          (by rw [card_pair hxy,card_pair hne.symm])
      have hPout : p∉Q∪({s}:Finset V) := fun he=>(mem_union.mp he).elim hpQ
        (fun hp=>Finset.disjoint_left.mp hPM hpP ((mem_singleton.mp hp).symm ▸ hsM))
      have huM : u∈M := hM.symm ▸ hu
      have hUout : u∉Q∪({s}:Finset V) := fun he=>(mem_union.mp he).elim
        (fun hh=>Finset.disjoint_left.mp hQM hh huM) (fun hh=>hne (mem_singleton.mp hh))
      have reorder (a b : V) : ({a,b,p}:Finset V)=insert p {a,b} := by
        ext v
        simp only [mem_insert,mem_singleton]
        constructor
        · rintro (ha|hb|hp)
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr hb)
          · exact Or.inl hp
        · rintro (hp|ha|hb)
          · exact Or.inr (Or.inr hp)
          · exact Or.inl ha
          · exact Or.inr (Or.inl hb)
      have he : ({x,y,p}:Finset V)={s,u,p} :=
        (reorder x y).trans ((congrArg (insert p) hsu).trans (reorder s u).symm)
      rw [hNr,he]
      ext v
      simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
      constructor
      · rintro ⟨hv,hN⟩
        exact hv.resolve_left (fun he=>hN (Or.inr he))
      · rintro (rfl|rfl)
        · exact ⟨Or.inr (Or.inl rfl),fun he=>hUout (mem_union.mpr (he.imp id mem_singleton.mpr))⟩
        · exact ⟨Or.inr (Or.inr rfl),fun he=>hPout (mem_union.mpr (he.imp id mem_singleton.mpr))⟩
    obtain ⟨u,hu,hne⟩ : ∃ u∈({x,y}:Finset V),u≠s := by
      by_contra! h
      have hh := card_le_card (show ({x,y}:Finset V)⊆{s} from fun u hu=>mem_singleton.mpr (h u hu))
      rw [card_pair hxy,card_singleton] at hh
      omega
    have hr2 : ((cutNbrs G r)\(Q∪{s})).card=2 := by
      rw [hrOut u hu hne,card_pair]
      exact fun he=>Finset.disjoint_left.mp hPM hpP (he ▸ (hM.symm ▸ hu))
    have hrF : r∈oddEffectiveFragile G d.1 (!b) :=
      mem_filter.mpr ⟨hSide.symm ▸ mem_union_left _ hrQ,hSide.symm ▸ hr2⟩
    ext v
    constructor
    · intro hf
      have hS := (mem_filter.mp hf).1
      have hH := (highSide_mem.mp hS).1
      have hdUp := odd_fragile_degree_at_most_four G d.1 d.2 (!b) hf
      have hdLow := mem_highVertices.mp hH
      by_cases hd3 : (cutNbrs G v).card=3
      · exact mem_insert_of_mem (mem_singleton.mpr (hUni v hH hd3))
      · have hvT : v∈oddD4Ties G d.1 := hEq.symm ▸ mem_filter.mpr ⟨hf,by omega⟩
        have hvM : v∈M := mem_oddD4Mobile.mpr ⟨d,hDmax,hvT⟩
        rw [hSide] at hS
        exact mem_insert.mpr (Or.inl (mem_singleton.mp ((mem_union.mp hS).resolve_left
          (fun h=>Finset.disjoint_left.mp hQM h hvM))))
    · intro hv
      rcases ((by simpa only [mem_insert,mem_singleton] using hv):v=s∨v=r) with rfl|rfl
      · exact (mem_filter.mp (hEq ▸ hsTie)).1
      · exact hrF
  have hFx := hFragD dx x hdx.reachable hAx hLx
    (oddD4_flip_preserves_tie G c dx hx rfl) hxM
  have hFy := hFragD dy y hdy.reachable hAy hLy
    (oddD4_flip_preserves_tie G c dy hy rfl) hyM
  have hFc : OddP3CleanCut G (P∪{x,y}) {x,y} := by
    refine ⟨c.1,b,c.2,hCenterSide,?_⟩
    ext v
    constructor
    · intro hv
      have hS := (mem_filter.mp hv).1
      have hHi := (highSide_mem.mp hS).1
      have hUp := odd_fragile_degree_at_most_four G c.1 c.2 b hv
      have hLo := mem_highVertices.mp hHi
      have hn3 : (cutNbrs G v).card≠3 := fun h=>
        Finset.disjoint_left.mp (highSides_disjoint G c.1 b) hS ((hUni v hHi h).symm ▸ hrQ)
      have hT : v∈oddD4Ties G c.1 := hTie.symm ▸ mem_filter.mpr ⟨hv,by omega⟩
      exact hM ▸ (show v∈M from mem_oddD4Mobile.mpr ⟨c,Reachable.refl _,hT⟩)
    · intro hv
      rcases ((by simpa only [mem_insert,mem_singleton] using hv):v=x∨v=y) with rfl|rfl
      · exact hxFrag
      · exact hyFrag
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
  have hCountP (v u : V) (hV : cutNbrs G v⊆highVertices G) (hd : (cutNbrs G v).card=4)
      (hQ2 : (cutNbrs G v∩Q).card=2) (ha : G.Adj v u)
      (hSet : M={v,u}) : (cutNbrs G v∩P).card=1 := by
    have hM1 : (cutNbrs G v∩M).card=1 := by
      have he : cutNbrs G v∩M={u} := by
        ext z
        rw [mem_inter]
        rw [hSet]
        simp only [mem_cutNbrs,mem_insert,mem_singleton]
        constructor
        · rintro ⟨ha,he|he⟩
          · exact (ha.ne he.symm).elim
          · exact he
        · rintro rfl
          exact ⟨ha,Or.inr rfl⟩
      rw [he,card_singleton]
    let N := cutNbrs G v
    have hCover : N∩((P∪Q)∪M)=N := inter_eq_left.mpr (hH ▸ hV)
    rw [inter_union_distrib_left,inter_union_distrib_left] at hCover
    have hD1 : Disjoint (N∩P) (N∩Q) := hPQ.mono inter_subset_right inter_subset_right
    have hD2 : Disjoint ((N∩P)∪(N∩Q)) (N∩M) := disjoint_union_left.mpr
      ⟨hPM.mono inter_subset_right inter_subset_right,hQM.mono inter_subset_right inter_subset_right⟩
    have hCnt := congrArg Finset.card hCover
    rw [card_union_of_disjoint hD2,card_union_of_disjoint hD1] at hCnt
    change (cutNbrs G v∩P).card+(cutNbrs G v∩Q).card+(cutNbrs G v∩M).card=(cutNbrs G v).card at hCnt
    rw [hQ2,hM1,hd] at hCnt
    omega
  have hxP := hCountP x y hxN (mem_oddD4Ties.mp hx).1 hxQ hAd hM
  have hyP := hCountP y x hyN (mem_oddD4Ties.mp hy).1 hyQ hAd.symm (hM.trans (pair_comm x y))

  let XP := P.filter (fun w => (G.Adj w x ∨ G.Adj w r) ∧ (G.Adj w y ∨ G.Adj w r))
  let XQ := Q.filter (fun w => G.Adj w x ∨ G.Adj w y)
  have hXP : XP⊆P := filter_subset _ _
  have hXQ : XQ⊆Q := filter_subset _ _
  have hPr (w : V) (hw : w∈P) (ha : G.Adj w r) : w=p := by
    have he := mem_cutNbrs.mpr ha.symm
    rw [hNr] at he
    rcases ((by simpa only [mem_insert,mem_singleton] using he):w=x∨w=y∨w=p) with he|he|he
    · exact (Finset.disjoint_left.mp hPM hw (he.symm ▸ hxM)).elim
    · exact (Finset.disjoint_left.mp hPM hw (he.symm ▸ hyM)).elim
    · exact he
  have hUnique (v w : V) (hw : w∈P)
      (hc : (cutNbrs G v∩P).card=1) (ha : G.Adj p v) (hb : G.Adj w v) : w=p := by
    have hs : cutNbrs G v∩P={p} :=
      (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_cutNbrs.mpr ha.symm,hpP⟩))
        (by rw [card_singleton,hc])).symm
    exact mem_singleton.mp (hs ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr hb.symm,hw⟩)
  have hXPc : XP.card≤1 := by
    apply (card_le_card (show XP⊆({p}:Finset V) from ?_)).trans_eq (card_singleton p)
    intro w hw
    obtain ⟨hwP,hE⟩ := mem_filter.mp hw
    apply mem_singleton.mpr
    by_cases hr : G.Adj w r
    · exact hPr w hwP hr
    rcases hpMobile with hp|hp
    · exact hUnique x w hwP hxP hp (hE.1.resolve_right hr)
    · exact hUnique y w hwP hyP hp (hE.2.resolve_right hr)
  have hrX : r∈XQ := mem_filter.mpr ⟨hrQ,Or.inl hrx⟩
  have hXQc : XQ.card≤3 := by
    have hs : XQ⊆(cutNbrs G x∩Q)∪(cutNbrs G y∩Q) := by
      intro w hw
      obtain ⟨hq,hx|hy⟩ := mem_filter.mp hw
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_cutNbrs.mpr hx.symm,hq⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_cutNbrs.mpr hy.symm,hq⟩)
    have hri : r∈(cutNbrs G x∩Q)∩(cutNbrs G y∩Q) :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨mem_cutNbrs.mpr hrx.symm,hrQ⟩,
        mem_inter.mpr ⟨mem_cutNbrs.mpr hry.symm,hrQ⟩⟩
    have hf := card_union_add_card_inter (cutNbrs G x∩Q) (cutNbrs G y∩Q)
    have hp := card_pos.mpr ⟨r,hri⟩
    have hs' := card_le_card hs
    omega
  have hNrQ : (cutNbrs G r∩Q).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hn',hq⟩ := mem_inter.mp hw
    rw [hNr] at hn'
    rcases ((by simpa only [mem_insert,mem_singleton] using hn'):w=x∨w=y∨w=p)
      with rfl|rfl|rfl
    · exact Finset.disjoint_left.mp hQM hq hxM
    · exact Finset.disjoint_left.mp hQM hq hyM
    · exact Finset.disjoint_left.mp hPQ hpP hq
  have hNrP : (cutNbrs G r∩P).card=1 := by
    have hEq : cutNbrs G r∩P={p} := by
      ext w
      exact ⟨fun h=>mem_singleton.mpr (hPr w (mem_inter.mp h).2 (mem_cutNbrs.mp (mem_inter.mp h).1).symm),
        fun h=>mem_inter.mpr ⟨(mem_singleton.mp h).symm ▸ hpN,(mem_singleton.mp h).symm ▸ hpP⟩⟩
    rw [hEq,card_singleton]
  have hrτ : triangleCount G r≤3 := by
    rw [odd_triangleCount_eq_edgePairs]
    exact (odd_edgePairs_card_le_choose G _).trans_eq (by rw [hr3]; decide)
  have hmQ (m : V) (hm : m∈M) : (cutNbrs G m∩Q).card≤2 := by
    rw [hM] at hm
    rcases ((by simpa only [mem_insert,mem_singleton] using hm):m=x∨m=y) with rfl|rfl <;> omega
  have hmτ (m : V) (hm : m∈M) : triangleCount G m≤5 := by
    rw [hM] at hm
    have hne : triangleCount G x≠triangleCount G y :=
      fun he=>hxy (hInj (highSide_mem.mp hxA).1 (highSide_mem.mp hyA).1 he)
    rcases ((by simpa only [mem_insert,mem_singleton] using hm):m=x∨m=y) with rfl|rfl
    · exact odd_p4_degree_four_adj_triangle_ne_le_five G hAd (mem_oddD4Ties.mp hx).1
        (mem_oddD4Ties.mp hy).1 hne
    · exact odd_p4_degree_four_adj_triangle_ne_le_five G hAd.symm (mem_oddD4Ties.mp hy).1
        (mem_oddD4Ties.mp hx).1 hne.symm

  have hCapLeaf (w s t : V) (hw : w∈P) (hs : s∈M) (htM : t∈M)
      (hst : s≠t) (hC : OddP3CleanCut G (Q∪{s}) {s,r})
      (hL : (Q∪({s}:Finset V)).card=15) (hns : ¬G.Adj w s) (hnr : ¬G.Adj w r) :
      (cutNbrs G w∩(P∪{t})).card≤1 := by
    apply odd_p3_clean_small_cut_capacity G (Q∪{s}) (P∪{t}) {s,r} hC
      (by rw [hL,ht]) hF
      (disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hPQ.symm,hQM.mono_right (singleton_subset_iff.mpr htM)⟩,
        disjoint_union_right.mpr ⟨(hPM.mono_right (singleton_subset_iff.mpr hs)).symm,
          disjoint_singleton.mpr hst⟩⟩) (mem_union_left _ hw)
    intro v hv
    rcases ((by simpa only [mem_insert,mem_singleton] using hv):v=s∨v=r) with rfl|rfl
    · exact hns
    · exact hnr
  have hRP (w : V) (hw : w∈P\XP) :
      ((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩M).card≤1) ∨
      ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩M).card=0) := by
    obtain ⟨hwP,hn⟩ := mem_sdiff.mp hw
    have hnr : ¬G.Adj w r := fun hr=>hn (mem_filter.mpr ⟨hwP,Or.inr hr,Or.inr hr⟩)
    have hnxny : ¬G.Adj w x ∨ ¬G.Adj w y := by
      by_cases hx' : G.Adj w x
      · exact Or.inr (fun hy'=>hn (mem_filter.mpr ⟨hwP,Or.inl hx',Or.inl hy'⟩))
      · exact Or.inl hx'
    have hCouple (s t : V) (hMS : M={s,t}) (hs : s∈M) (htM' : t∈M)
        (hst : s≠t) (hC : OddP3CleanCut G (Q∪{s}) {s,r})
        (hL : (Q∪({s}:Finset V)).card=15) (hns : ¬G.Adj w s) :
        ((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩M).card≤1) ∨
        ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩M).card=0) := by
      have hsS : cutNbrs G w∩M⊆{t} := by
        intro u hu
        obtain ⟨hN,hU⟩ := mem_inter.mp hu
        rw [hMS] at hU
        rcases ((by simpa only [mem_insert,mem_singleton] using hU):u=s∨u=t) with rfl|rfl
        · exact (hns (mem_cutNbrs.mp hN)).elim
        · exact mem_singleton_self _
      have hsCap := (card_le_card hsS).trans_eq (card_singleton t)
      have hpair : cutNbrs G w∩M⊆{t,s} := hsS.trans
        (singleton_subset_iff.mpr (mem_insert_self _ _))
      have hRole := odd_p3_small_singleton_role G P M w t s hPM htM'
        (hCapLeaf w s t hwP hs htM' hst hC hL hns hnr) hpair
      have hf : (cutNbrs G w∩P).card≤1 := by rcases hRole.1 with h|h <;> omega
      by_cases h0 : (cutNbrs G w∩P).card=0
      · exact Or.inl ⟨h0,hsCap⟩
      · refine Or.inr ⟨hf,card_eq_zero.mpr ?_⟩
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        have he := mem_singleton.mp (hRole.2 (by omega) hu)
        exact hns (he ▸ mem_cutNbrs.mp (mem_inter.mp hu).1)
    exact hnxny.elim (hCouple x y hM hxM hyM hxy hFx hLx)
      (hCouple y x (hM.trans (pair_comm x y)) hyM hxM hxy.symm hFy hLy)
  have hRQ (w : V) (hw : w∈Q\XQ) :
      (cutNbrs G w∩Q).card≤1 ∧ (cutNbrs G w∩M).card=0 := by
    obtain ⟨hwQ,hn⟩ := mem_sdiff.mp hw
    have ha : ∀ v∈({x,y}:Finset V), ¬G.Adj w v := by
      intro v hv had
      rcases ((by simpa only [mem_insert,mem_singleton] using hv):v=x∨v=y) with rfl|rfl
      · exact hn (mem_filter.mpr ⟨hwQ,Or.inl had⟩)
      · exact hn (mem_filter.mpr ⟨hwQ,Or.inr had⟩)
    refine ⟨odd_p3_clean_small_cut_capacity G (P∪{x,y}) Q {x,y} hFc
      (by rw [←hCenterSide,hA,ht]) hF
      (disjoint_union_left.mpr ⟨hPQ,by rw [←hM]; exact hQM.symm⟩) hwQ ha,
      card_eq_zero.mpr ?_⟩
    exact eq_empty_iff_forall_notMem.mpr
      (fun u hu=>ha u (hM ▸ (mem_inter.mp hu).2) (mem_cutNbrs.mp (mem_inter.mp hu).1))
  have hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1 := by
    obtain ⟨a,b',L,hL,_,ha,hb,hAs,hBs,_,hN,_⟩ :=
      odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c.1 c.2 b hA
    exact (odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c.1 b
      a b' L ha hb hL hAs hBs hN).2
  exact odd_k2_common_ordinary_role_frame_impossible G P Q M XP XQ r hP hQ hPQ hQM
    hXP hXQ hXPc hXQc hrX hNrQ hNrP hrτ hmQ hmτ hRP hRQ hH hh hInj hMin hBudget

#print axioms odd_t31_h29_two_ties_no_unique_ordinary_common_support
end Wowii384b.Kernel
