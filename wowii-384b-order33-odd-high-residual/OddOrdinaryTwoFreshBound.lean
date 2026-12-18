import OddOrdinaryFreshBound

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem ordinary_two_row_minimum (G : SimpleGraph V) (P : Finset V)
    (hP : CanOmit G P) {v : V} (hv : v∈P) : 2≤(cutNbrs G v\P).card := by
  obtain ⟨u,w,hu,hw,hne,ha,hb⟩ := hP v hv
  exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr ha,hu⟩,
    w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hb,hw⟩,hne⟩

theorem odd_eligible_pair_requires_original_three
    (G : SimpleGraph V) (B : Finset V) (hBase : CanOmit G B)
    (hB : B.card+2=((countSet G).card+1)/2) (hf : Fails G)
    {u v : V} (hu : u∉B) (hv : v∉B) (hne : u≠v)
    (hNew : ∀ x∈({u,v}:Finset V), 1<((cutNbrs G x\B)\({u,v}:Finset V)).card)
    (hNoFragile : ∀ w∈B, (cutNbrs G w\B).card=2 → ¬G.Adj w u ∧ ¬G.Adj w v) :
    ∃ w∈B, (cutNbrs G w\B).card=3 ∧ G.Adj w u ∧ G.Adj w v := by
  classical
  by_contra hNo
  let R : Finset V := {u,v}
  have hD : Disjoint B R := Finset.disjoint_left.mpr (by
    intro x hx hy
    rw [show x∈R ↔ x=u ∨ x=v by simp [R]] at hy
    exact hy.elim (fun e=>hu (e ▸ hx)) (fun e=>hv (e ▸ hx)))
  have hCard : (B∪R).card=B.card+2 := by rw [card_union_of_disjoint hD,show R.card=2 from card_pair hne]
  apply hf
  refine ⟨B∪R,?_,(hCard.trans hB).ge⟩
  intro x hx
  let N := cutNbrs G x\B
  have hSplit := card_sdiff_add_card_inter N R
  have hLoss : (N∩R).card≤2 := (card_le_card inter_subset_right).trans_eq (card_pair hne)
  have hLess (w : V) (hw : w∈R) (hAdj : ¬G.Adj x w) : (N∩R).card≤1 := by
    have hSub : N∩R⊆R.erase w := by
      intro a ha
      obtain ⟨haN,haR⟩ := mem_inter.mp ha
      exact mem_erase.mpr ⟨fun e=>hAdj (e ▸ mem_cutNbrs.mp (mem_sdiff.mp haN).1),haR⟩
    exact (card_le_card hSub).trans_eq (by rw [card_erase_of_mem hw,show R.card=2 from card_pair hne])
  have hKeep : 1<(N\R).card := by
    rcases mem_union.mp hx with h|h
    · have hBase2 := ordinary_two_row_minimum G B hBase h
      change 2≤N.card at hBase2
      by_cases hz : N.card=2
      · obtain ⟨hU,hV⟩ := hNoFragile x h hz
        have hEmpty : N∩R=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨haN,haR⟩ := mem_inter.mp ha
          have had := mem_cutNbrs.mp (mem_sdiff.mp haN).1
          rw [show a∈R ↔ a=u ∨ a=v by simp [R]] at haR
          exact haR.elim (fun e=> hU (e ▸ had)) (fun e=>hV (e ▸ had))
        rw [hEmpty,card_empty] at hSplit
        omega
      · by_cases he : N.card=3
        · have hA : ¬G.Adj x u ∨ ¬G.Adj x v := not_and_or.mp (fun hh=>hNo ⟨x,h,he,hh⟩)
          have h1 := hA.elim (hLess u (mem_insert_self _ _)) (hLess v (mem_insert_of_mem (mem_singleton_self _)))
          omega
        · omega
    · exact hNew x h
  obtain ⟨a,ha,d,hd,had⟩ := one_lt_card.mp hKeep
  have hGet (w : V) (hw : w∈N\R) : w∉B∪R ∧ G.Adj x w := by
    obtain ⟨hN,hR⟩ := mem_sdiff.mp hw
    obtain ⟨hwa,hwB⟩ := mem_sdiff.mp hN
    exact ⟨fun h=>(mem_union.mp h).elim hwB hR,mem_cutNbrs.mp hwa⟩
  exact ⟨a,d,(hGet a ha).1,(hGet d hd).1,had,(hGet a ha).2,(hGet d hd).2⟩


theorem odd_edgePairs_degree_sum_actual (G : SimpleGraph V) (T : Finset V) :
    2*(oddEdgePairs G T).card = ∑ v∈T,(cutNbrs G v∩T).card := by
  classical
  let E := oddEdgePairs G T
  have hCard (P : Finset V) (hP : P∈E) : P.card=2 := (mem_powersetCard.mp (mem_filter.mp hP).1).2
  have hSub (P : Finset V) (hP : P∈E) : P⊆T := (mem_powersetCard.mp (mem_filter.mp hP).1).1
  have hCount (v : V) (hv : v∈T) : (E.filter (fun P=>v∈P)).card=(cutNbrs G v∩T).card := by
    let N := cutNbrs G v∩T
    have hEq : E.filter (fun P=>v∈P)=N.image (fun w=>({v,w}:Finset V)) := by
      ext P
      constructor
      · intro hP
        obtain ⟨hP,hvP⟩ := mem_filter.mp hP
        obtain ⟨a,b,ha,hb,hab,hEq⟩ := (odd_mem_edgePairs G T P).mp hP
        rw [hEq,mem_insert,mem_singleton] at hvP
        rcases hvP with rfl|rfl
        · exact mem_image.mpr ⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr hab,hb⟩,hEq.symm⟩
        · exact mem_image.mpr ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr hab.symm,ha⟩,(pair_comm _ _).trans hEq.symm⟩
      · intro hP
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hP
        exact mem_filter.mpr ⟨(odd_mem_edgePairs G T _).mpr ⟨v,w,hv,(mem_inter.mp hw).2,
          mem_cutNbrs.mp (mem_inter.mp hw).1,rfl⟩,mem_insert_self _ _⟩
    rw [hEq,card_image_of_injOn]
    intro a ha b hb he
    have hne := (mem_cutNbrs.mp (mem_inter.mp (mem_coe.mp ha)).1).ne.symm
    change ({v,a}:Finset V)={v,b} at he
    have h : a∈({v,b}:Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left hne)
  calc
    2*E.card = ∑ P∈E, P.card := by
      rw [sum_const_nat (m:=2) hCard,Nat.mul_comm]
    _ = ∑ P∈E, (T.filter (fun v=>v∈P)).card := by
      apply sum_congr rfl
      intro P hP
      have hEq : T.filter (fun v=>v∈P)=P := by
        ext v
        rw [mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨hSub P hP h,h⟩⟩
      rw [hEq]
    _ = ∑ v∈T, (E.filter (fun P=>v∈P)).card := by simp_rw [card_filter]; exact sum_comm
    _ = _ := sum_congr rfl hCount

noncomputable def oddNewSiteForbidden (G : SimpleGraph V) (B T : Finset V) : Finset (Finset V) :=
   (oddEdgePairs G T).filter (fun P=>∃ u∈P,(cutNbrs G u\B).card=2)

theorem odd_eight_fresh_forbidden_le_twelve (G : SimpleGraph V) (B T : Finset V)
    (hT : T.card=8) (hD : Disjoint B T) :
    (oddNewSiteForbidden G B T).card≤12 := by
  classical
  let P := T.filter (fun u=>(cutNbrs G u\B).card=2)
  let N := fun u=>cutNbrs G u∩T
  let E := oddNewSiteForbidden G B T
  have hPsub : P⊆T := filter_subset _ _
  have hLow (u : V) (hu : u∈P) : (N u).card≤2 := by
    have hSub : N u⊆cutNbrs G u\B := by
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1,fun h=>Finset.disjoint_left.mp hD h (mem_inter.mp hv).2⟩
    exact (card_le_card hSub).trans_eq (mem_filter.mp hu).2
  change E.card≤12
  by_cases hP : P.card≤6
  · have hCov : E⊆P.biUnion (fun u=>(N u).image (fun v=>({u,v}:Finset V))) := by
      intro w hw
      obtain ⟨hW,hW2⟩ := mem_filter.mp hw
      obtain ⟨a,b,ha,hb,had,rfl⟩ := (odd_mem_edgePairs G T w).mp hW
      obtain ⟨u,hu,he⟩ := hW2
      rw [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨ha,he⟩,mem_image.mpr
          ⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hb⟩,rfl⟩⟩
      · exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hb,he⟩,mem_image.mpr
          ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,ha⟩,pair_comm _ _⟩⟩
    have hb := (card_le_card hCov).trans card_biUnion_le
    have hsum := sum_le_sum (s:=P) (fun u hu=>card_image_le.trans (hLow u hu) :
      ∀ u∈P, ((N u).image (fun v=>({u,v}:Finset V))).card≤2)
    rw [sum_const_nat (m:=2) (fun _ _=>rfl)] at hsum
    omega
  · have hP8 := (card_le_card hPsub).trans_eq hT
    have hQ : (T\P).card≤1 := by rw [card_sdiff_of_subset hPsub,hT]; omega
    have hSumP := sum_le_sum (s:=P) (fun u hu=>hLow u hu)
    rw [sum_const_nat (m:=2) (fun _ _=>rfl)] at hSumP
    have hSumQ := sum_le_sum (s:=T\P) (fun u _=>(card_le_card (inter_subset_right : N u⊆T)).trans_eq hT)
    change (∑ u∈T\P,(N u).card)≤∑ _u∈T\P,8 at hSumQ
    rw [sum_const_nat (m:=8) (fun _ _=>rfl)] at hSumQ
    have hEq := sum_sdiff (f:=fun u=>(N u).card) hPsub
    have hEdge := odd_edgePairs_degree_sum_actual G T
    change 2*(oddEdgePairs G T).card=∑ u∈T,(N u).card at hEdge
    have hSub : E⊆oddEdgePairs G T := filter_subset _ _
    have hb := card_le_card hSub
    omega

theorem odd_eight_fresh_blocker_pair_lower (G : SimpleGraph V) (B T C : Finset V)
    (hBase : CanOmit G B) (hB : B.card+2=((countSet G).card+1)/2) (hf : Fails G)
    (hT : T.card=8) (hOut : Disjoint B T) (h2 : ∀ u∈T,2≤(cutNbrs G u\B).card)
    (hNoFragile : ∀ w∈B, (cutNbrs G w\B).card=2 → ∀ u∈T, ¬G.Adj w u)
    (hRows : ∀ w∈B, (cutNbrs G w\B).card=3 → w∈C) :
    16≤∑ w∈C, ((cutNbrs G w∩T).card.choose 2) := by
  classical
  let E := oddNewSiteForbidden G B T
  let F := T.powersetCard 2\E
  have hES : E⊆T.powersetCard 2 := (filter_subset _ _).trans (filter_subset _ _)
  have hF : 16≤F.card := by
    have he := odd_eight_fresh_forbidden_le_twelve G B T hT hOut
    change E.card≤12 at he
    change 16≤(T.powersetCard 2\E).card
    rw [card_sdiff_of_subset hES,card_powersetCard,hT]
    have h28 : (8:ℕ).choose 2=28 := by decide
    omega
  have hCov : F⊆C.biUnion (fun w=>(cutNbrs G w∩T).powersetCard 2) := by
    intro P hP
    obtain ⟨hP,hPE⟩ := mem_sdiff.mp hP
    obtain ⟨hPT,hPC⟩ := mem_powersetCard.mp hP
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hPC
    have huP : u∈({u,v}:Finset V) := mem_insert_self _ _
    have hvP : v∈({u,v}:Finset V) := mem_insert_of_mem (mem_singleton_self _)
    have hu := hPT huP
    have hv := hPT hvP
    have hKeep (a b : V) (ha : a∈T) (hb : b∈T) (hne : a≠b)
        (hNot : ({a,b}:Finset V)∉E) : 1<((cutNbrs G a\B)\({a,b}:Finset V)).card := by
      let N := cutNbrs G a\B
      have hCard := card_sdiff_add_card_inter N ({a,b}:Finset V)
      have hEle : N∩({a,b}:Finset V)⊆{b} := by
        intro x hx
        obtain ⟨hxN,hxP⟩ := mem_inter.mp hx
        rw [mem_insert,mem_singleton] at hxP
        exact mem_singleton.mpr (hxP.resolve_left (fun e=>
          (mem_cutNbrs.mp (mem_sdiff.mp hxN).1).ne e.symm))
      have hLe := (card_le_card hEle).trans_eq (card_singleton b)
      have h2a := h2 a ha
      change 2≤N.card at h2a
      change 1<(N\{a,b}).card
      by_contra hn
      have hEq : N.card=2 := by omega
      have hbN : b∈N∩({a,b}:Finset V) := by
        have hCard1 : (N∩({a,b}:Finset V)).card=1 := by omega
        exact (eq_of_subset_of_card_le hEle (by rw [card_singleton,hCard1])).symm ▸ mem_singleton_self _
      have had := mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hbN).1).1
      exact hNot (mem_filter.mpr ⟨(odd_mem_edgePairs G T _).mpr ⟨a,b,ha,hb,had,rfl⟩,
        ⟨a,mem_insert_self _ _,hEq⟩⟩)
    have hNew (a : V) (ha : a∈({u,v}:Finset V)) : 1<((cutNbrs G a\B)\({u,v}:Finset V)).card := by
      rw [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hKeep _ _ hu hv hne hPE
      · rw [pair_comm]
        exact hKeep _ _ hv hu hne.symm (by rwa [pair_comm])
    obtain ⟨w,hw,hw3,wa,wb⟩ := odd_eligible_pair_requires_original_three G B hBase hB hf
      (fun h=>Finset.disjoint_left.mp hOut h hu) (fun h=>Finset.disjoint_left.mp hOut h hv) hne hNew
      (fun t ht h=>⟨hNoFragile t ht h u hu,hNoFragile t ht h v hv⟩)
    refine mem_biUnion.mpr ⟨w,hRows w hw hw3,mem_powersetCard.mpr ⟨?_,hPC⟩⟩
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    exact ha.elim (fun e=>e.symm ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr wa,hu⟩)
      (fun e=>e.symm ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr wb,hv⟩)
  exact hF.trans ((card_le_card hCov).trans (by simpa only [card_powersetCard] using
    (card_biUnion_le (s:=C) (t:=fun w=>(cutNbrs G w∩T).powersetCard 2))))

#print axioms odd_eight_fresh_blocker_pair_lower

noncomputable def oddOrdinaryTwoFresh (G : SimpleGraph V) (c : V→Bool) (q : Bool) : Finset V :=
  ((highSide G c q\oddOrdinaryOppMarks G c q)\oddEffectiveFragile G c q).filter
    (fun w=>2≤(cutNbrs G w\highSide G c (!q)).card)

theorem odd_order33_t31_h29_ordinary_two_fresh_bound
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ v∈oddEffectiveFragile G c q, (cutNbrs G v).card≠4) :
    (oddOrdinaryTwoFresh G c q).card≤7 := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let FA := oddEffectiveFragile G c q
  let FB := oddEffectiveFragile G c (!q)
  let F := FA∪FB
  let K := oddOrdinaryOppMarks G c (!q)
  let T := oddOrdinaryTwoFresh G c q
  by_contra hFew
  have h8C : 8≤T.card := by change ¬T.card≤7 at hFew; omega
  obtain ⟨S,hST,hS8⟩ := exists_subset_card_eq h8C
  let C := B.filter (fun v=>(cutNbrs G v\B).card=3)
  let C₀ := C\K
  let C₁ := C∩K
  have hAS : A.card=15 := hA
  have hBS : B.card=14 := by have he := highSide_card_add G c q; change A.card+B.card=_ at he; omega
  have hAs : A.card+1=((countSet G).card+1)/2 := by omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hAomit := highSide_omit G c hMax q
  have hBomit := highSide_omit G c hMax (!q)
  have hDis := highSides_disjoint G c q
  have hFA : FA⊆A := filter_subset _ _
  have hFB : FB⊆B := filter_subset _ _
  have hD (v : V) (hv : v∈F) : (cutNbrs G v).card=3 := by
    rcases mem_union.mp hv with hv|hv
    · have h1 := odd_fragile_degree_at_most_four G c hMax q hv
      have h2 := mem_highVertices.mp (highSide_mem.mp (hFA hv)).1
      have h3 := hNoFour v hv
      omega
    · exact odd_small_fragile_degree_three G c hMax q hAs hF hv
  obtain ⟨x,y,l,hl,him,hx,hy,hxS,hyS,_,hlS,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨hne,hPart,hO,_,_⟩ :=
    odd_order33_t31_h29_fragile_budget G hF hShape hn ht hh c hMax q hA x y l hx hy hl hxS hyS hlS
  have hF2 : F.card≤2 := by
    have hEq : F.filter (fun v=>(cutNbrs G v).card=3)=F := filter_eq_self.mpr hD
    change (F.filter (fun v=>(cutNbrs G v).card=3)).card≤2 at hO
    rwa [hEq] at hO
  have hF1 : 1≤F.card := (card_pos.mpr (hne.mono subset_union_left))
  have hFAC : FA.card≤F.card := card_le_card subset_union_left
  have hK : K=FA.biUnion (fun w=>cutNbrs G w∩B) := by simp [K,oddOrdinaryOppMarks,FA,B]
  have hKC : K.card≤2*FA.card := by
    rw [hK]
    apply card_biUnion_le.trans
    have he (w : V) (hw : w∈FA) : (cutNbrs G w∩B).card≤2 := by
      have hSub : cutNbrs G w∩B⊆cutNbrs G w\A := by
        intro v hv
        exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1,fun h=>Finset.disjoint_left.mp hDis h (mem_inter.mp hv).2⟩
      have hw2 := (mem_filter.mp hw).2
      exact (card_le_card hSub).trans_eq hw2
    simpa only [Finset.sum_const_nat (m:=2) (fun _ _=>rfl),Nat.mul_comm] using sum_le_sum (s:=FA) he
  have hRegB (w : V) (hw : w∈B) (hNK : w∉K) : (cutNbrs G w∩B).card≤1 := by
    by_contra hn
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (by omega : 1<(cutNbrs G w∩B).card)
    have hOut {r : V} (hr : r∈B) : r∉A := fun h=>Finset.disjoint_left.mp hDis h hr
    have hwu := mem_cutNbrs.mp (mem_inter.mp hu).1
    have hwv := mem_cutNbrs.mp (mem_inter.mp hv).1
    refine odd_regular_add_one_failure G A hAomit hF hAs (hOut hw)
      (hOut (mem_inter.mp hu).2) (hOut (mem_inter.mp hv).2) hwu.ne.symm hwv.ne.symm hne hwu hwv ?_
    intro r hr had
    have h2 := ordinary_two_row_minimum G A hAomit hr
    have hNot : (cutNbrs G r\A).card≠2 := by
      intro hEq
      exact hNK (hK.symm ▸ mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,hEq⟩,
        mem_inter.mpr ⟨mem_cutNbrs.mpr had,hw⟩⟩)
    omega
  have hLow (w : V) (hw : w∈C₀) : triangleCount G w≤6 := by
    obtain ⟨hwC,hN⟩ := mem_sdiff.mp hw
    obtain ⟨hwB,h3⟩ := mem_filter.mp hwC
    have hM := hRegB w hwB hN
    have he := card_sdiff_add_card_inter (cutNbrs G w) B
    change (cutNbrs G w\B).card=3 at h3
    exact (triangleCount_le_choose_cutNbrs G w).trans
      ((Nat.choose_le_choose 2 (by omega : (cutNbrs G w).card≤4)).trans_eq (by decide))
  have hC0Dis : Disjoint C₀ F := by
    apply Finset.disjoint_left.mpr
    intro w hC hF
    obtain ⟨hwB,h3⟩ := mem_filter.mp (mem_sdiff.mp hC).1
    change (cutNbrs G w\B).card=3 at h3
    rcases mem_union.mp hF with hh|hh
    · exact Finset.disjoint_left.mp hDis (hFA hh) hwB
    · have h2 := (mem_filter.mp hh).2
      change (cutNbrs G w\B).card=2 at h2
      omega
  have hLsub : C₀∪F⊆(highVertices G).filter (fun v=>triangleCount G v≤6) := by
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · exact mem_filter.mpr ⟨(highSide_mem.mp (mem_filter.mp (mem_sdiff.mp hw).1).1).1,hLow w hw⟩
    · have he := (triangleCount_le_choose_cutNbrs G w)
      rw [hD w hw] at he
      have hb : (3:ℕ).choose 2=3 := by decide
      rw [hb] at he
      have hH : w∈highVertices G := (mem_union.mp hw).elim
        (fun h=>(highSide_mem.mp (hFA h)).1) (fun h=>(highSide_mem.mp (hFB h)).1)
      exact mem_filter.mpr ⟨hH,by omega⟩
  have hC0 := (card_le_card hLsub).trans (odd_canonical_high_cutoff_light_card G hShape (by omega) (by omega) 6)
  rw [card_union_of_disjoint hC0Dis] at hC0
  have hSC (u : V) (hu : u∈S) : u∈A ∧ 2≤(cutNbrs G u\B).card :=
    ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp (hST hu)).1).1).1,(mem_filter.mp (hST hu)).2⟩
  have hSDis : Disjoint B S := hDis.symm.mono_right (fun _ hu=>(hSC _ hu).1)
  have hFreshNo (w : V) (hw : w∈B) (h2 : (cutNbrs G w\B).card=2) (u : V) (hu : u∈S) :
      ¬G.Adj w u := by
    intro had
    have hMark : u∈oddOrdinaryOppMarks G c q := mem_biUnion.mpr
      ⟨w,mem_filter.mpr ⟨hw,h2⟩,mem_inter.mpr ⟨mem_cutNbrs.mpr had,(hSC u hu).1⟩⟩
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp (hST hu)).1).1).2 hMark
  have hPair := odd_eight_fresh_blocker_pair_lower G B S C hBomit hBs hF hS8 hSDis
    (fun u hu=>(hSC u hu).2) hFreshNo (fun w hw h=>mem_filter.mpr ⟨hw,h⟩)
  let fn := fun (w : V)=>(cutNbrs G w∩S).card.choose 2
  have hCap₀ (w : V) (hw : w∈C₀) : fn w≤3 := by
    obtain ⟨hwB,h3⟩ := mem_filter.mp (mem_sdiff.mp hw).1
    have hSub : cutNbrs G w∩S⊆cutNbrs G w\B := by
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1,fun h=>Finset.disjoint_left.mp hSDis h (mem_inter.mp hv).2⟩
    exact (Nat.choose_le_choose 2 ((card_le_card hSub).trans_eq h3)).trans_eq (by decide)
  have hCap₁ (w : V) (hw : w∈C₁) : fn w≤1 := by
    obtain ⟨hwC,hwK⟩ := mem_inter.mp hw
    obtain ⟨hwB,h3⟩ := mem_filter.mp hwC
    rw [hK] at hwK
    obtain ⟨a,ha,hwN⟩ := mem_biUnion.mp hwK
    have haN := mem_cutNbrs.mp (mem_inter.mp hwN).1
    have haS : a∉S := fun h=>(mem_sdiff.mp (mem_filter.mp (hST h)).1).2 ha
    have haRow : a∈cutNbrs G w\B := mem_sdiff.mpr ⟨mem_cutNbrs.mpr haN.symm,
      fun h=>Finset.disjoint_left.mp hDis (hFA ha) h⟩
    have hSub : cutNbrs G w∩S⊆(cutNbrs G w\B).erase a := by
      intro v hv
      obtain ⟨hvN,hvS⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun e=>haS (e ▸ hvS),mem_sdiff.mpr ⟨hvN,fun h=>Finset.disjoint_left.mp hSDis h hvS⟩⟩
    have he := card_le_card hSub
    rw [card_erase_of_mem haRow,h3] at he
    exact (Nat.choose_le_choose 2 he).trans_eq (by decide)
  have hCDis : Disjoint C₀ C₁ := Finset.disjoint_left.mpr (fun _ h h'=>(mem_sdiff.mp h).2 (mem_inter.mp h').2)
  have hCeq : C₀∪C₁=C := by ext v; simp only [C₀,C₁,mem_union,mem_sdiff,mem_inter]; tauto
  have hSum₀ : (∑ w∈C₀,fn w)≤3*C₀.card := by
    simpa only [Finset.sum_const_nat (m:=3) (fun _ _=>rfl),Nat.mul_comm] using sum_le_sum (s:=C₀) hCap₀
  have hSum₁ : (∑ w∈C₁,fn w)≤C₁.card := by
    simpa only [Finset.sum_const_nat (m:=1) (fun _ _=>rfl),mul_one] using sum_le_sum (s:=C₁) hCap₁
  have hC1 : C₁.card≤2*FA.card := (card_le_card (inter_subset_right : C₁⊆K)).trans hKC
  change 16≤∑ w∈C,fn w at hPair
  rw [←hCeq,sum_union hCDis] at hPair
  omega

#print axioms odd_order33_t31_h29_ordinary_two_fresh_bound

/-- Large-side internal degree at least two occurs at no more than seven
unmarked sites, and no more than two additional marked sites. -/
theorem odd_order33_t31_h29_ordinary_internal_branching_bound
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ v∈oddEffectiveFragile G c q, (cutNbrs G v).card≠4) :
    let A := highSide G c q
    let Bf := oddEffectiveFragile G c (!q)
    Bf.card≤1 ∧
      (A.filter (fun v=>2≤(cutNbrs G v∩A).card)).card≤7+2*Bf.card := by
  classical
  dsimp only
  let A := highSide G c q
  let B := highSide G c (!q)
  let FA := oddEffectiveFragile G c q
  let FB := oddEffectiveFragile G c (!q)
  let K := oddOrdinaryOppMarks G c q
  let S := oddOrdinaryTwoFresh G c q
  have hDis := highSides_disjoint G c q
  have hAs : A.card+1=((countSet G).card+1)/2 := by change A.card=15 at hA; omega
  have hFA (v : V) (hv : v∈FA) : (cutNbrs G v).card=3 := by
    have h1 := odd_fragile_degree_at_most_four G c hMax q hv
    have h2 := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hv).1).1
    have h3 := hNoFour v hv
    omega
  obtain ⟨x,y,l,hl,him,hx,hy,hxS,hyS,_,hlS,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨hne,_,hO,_,_⟩ :=
    odd_order33_t31_h29_fragile_budget G hF hShape hn ht hh c hMax q hA x y l hx hy hl hxS hyS hlS
  have hEq : (FA∪FB).filter (fun v=>(cutNbrs G v).card=3)=FA∪FB := by
    apply filter_eq_self.mpr
    intro v hv
    exact (mem_union.mp hv).elim (hFA v) (fun h=>odd_small_fragile_degree_three G c hMax q hAs hF h)
  change ((FA∪FB).filter (fun v=>(cutNbrs G v).card=3)).card≤2 at hO
  have hFDis : Disjoint FA FB := hDis.mono (filter_subset _ _) (filter_subset _ _)
  rw [hEq,card_union_of_disjoint hFDis] at hO
  have hPos : 0<FA.card := card_pos.mpr hne
  refine ⟨by change FB.card≤1; omega,?_⟩
  have hS : S.card≤7 := odd_order33_t31_h29_ordinary_two_fresh_bound G hc hShape hn hh ht hF c hMax q hA hNoFour
  have hK : K.card≤2*FB.card := by
    change (FB.biUnion (fun w=>cutNbrs G w∩A)).card≤2*FB.card
    refine card_biUnion_le.trans ?_
    have he (w : V) (hw : w∈FB) : (cutNbrs G w∩A).card≤2 := by
      have hSub : cutNbrs G w∩A⊆cutNbrs G w\B := by
        intro v hv
        exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1,fun h=>Finset.disjoint_left.mp hDis (mem_inter.mp hv).2 h⟩
      exact (card_le_card hSub).trans_eq (mem_filter.mp hw).2
    simpa only [Finset.sum_const_nat (m:=2) (fun _ _=>rfl),Nat.mul_comm] using sum_le_sum (s:=FB) he
  have hU : A.filter (fun v=>2≤(cutNbrs G v∩A).card)⊆S∪K := by
    intro v hv
    obtain ⟨hvA,hd⟩ := mem_filter.mp hv
    by_cases hvK : v∈K
    · exact mem_union_right _ hvK
    · have hvF : v∉FA := by
        intro hvF
        have hD := hFA v hvF
        have hRow := (mem_filter.mp hvF).2
        change (cutNbrs G v\A).card=2 at hRow
        have he := card_sdiff_add_card_inter (cutNbrs G v) A
        omega
      have hSub : cutNbrs G v∩A⊆cutNbrs G v\B := by
        intro u hu
        exact mem_sdiff.mpr ⟨(mem_inter.mp hu).1,fun h=>Finset.disjoint_left.mp hDis (mem_inter.mp hu).2 h⟩
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA,hvK⟩,hvF⟩,hd.trans (card_le_card hSub)⟩)
  have hC := (card_le_card hU).trans (card_union_le _ _)
  change (A.filter (fun v=>2≤(cutNbrs G v∩A).card)).card≤7+2*FB.card
  omega

#print axioms odd_order33_t31_h29_ordinary_internal_branching_bound

end Wowii384b.Kernel
