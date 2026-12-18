namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem t33lo_both_clean_four_edges_forces_branching_five_and_near_complete
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q, 3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q), 3≤((cutNbrs G b)\highSide G c (!q)).card)
    (hK : (adjacentPairFamily G (highSide G c (!q))).card=4) :
    (by classical
      let A := highSide G c q
      let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
      let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
      exact 5≤E.card ∧ (E.card=5 → N.card≤1)) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let K := adjacentPairFamily G B
  let J := adjacentPairFamily G A
  let R := B.filter (fun b=>0<(cutNbrs G b∩B).card)
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  change K.card=4 at hK
  change 5≤E.card ∧ (E.card=5 → N.card≤1)
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAB : A∪B=H := highSides_union G c q
  have hBA : B∪A=H := by rw [union_comm,hAB]
  have hAC : A.card=16 := hBig
  have hBC : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    omega
  have hES : E⊆A := filter_subset _ _
  have hBM (b : V) (hb : b∈B) : (cutNbrs G b∩B).card≤1 :=
    t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hAll,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  obtain ⟨l,hl0⟩ := card_eq_one.mp (show (lowTwo G).card=1 by omega)
  have hl : l∈lowTwo G := by simp [hl0]
  have hCover (a : V) : a∈H ∨ a=l ∨ a=z := by
    rcases hCover0 a with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [hl0] using h))
    · exact Or.inr (Or.inr h)
  have hLow (v : V) : (∑ a ∈ (cutNbrs G v \ H), ((cutNbrs G a).card-1))≤1 :=
    t33lo_triangle_low_sum_bound G H hl hZ hCover v 1 (fun _=>le_rfl)
  have hAE {a : V} (ha : a∈A) (he : a∉E) : (cutNbrs G a∩A).card≤1 := by
    by_contra! hh
    exact he (mem_filter.mpr ⟨ha,hh⟩)
  have hEParts : (adjacentPairFamily G E).card+N.card=E.card.choose 2 := by
    exact (card_filter_add_card_filter_not _).trans (card_powersetCard _ _)
  obtain ⟨l',x,y,hLow',hx,hy,_,hL,hxBranch⟩ :=
    t33lo_both_clean_split_support_is_internal_branching G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hl' : l'∈lowTwo G := by simp [hLow']
  have hll : l'=l := by simpa [hl0] using hl'
  subst l'
  change 2≤(cutNbrs G x∩A).card at hxBranch
  have hxE : x∈E := mem_filter.mpr ⟨hx,hxBranch⟩
  have hxMissing := t33lo_both_clean_split_support_misses_at_most_one_branching G hF hShape hn ht hh
    c hMax q hBig hCleanA hCleanB hl hx hy hL hxBranch
  have hxMissing' : ((E\cutNbrs G x).erase x).card≤1 := by
    apply (card_le_card (t := A.filter (fun u=>u≠x ∧ ¬G.Adj x u ∧ 2≤(cutNbrs G u∩A).card)) ?_).trans hxMissing
    intro u hu
    obtain ⟨hux,hu⟩ := mem_erase.mp hu
    obtain ⟨huE,huN⟩ := mem_sdiff.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp huE).1,hux,fun h=>huN (mem_cutNbrs.mpr h),(mem_filter.mp huE).2⟩
  have hNoL {a : V} (ha : a∈A\E) : ¬G.Adj a l := by
    intro h
    have hm := mem_cutNbrs.mpr h.symm
    rw [hL] at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with h|h
    · exact (mem_sdiff.mp ha).2 (h.symm ▸ hxE)
    · exact Finset.disjoint_left.mp hDis (mem_sdiff.mp ha).1 (h.symm ▸ hy)
  have hTA {a : V} (ha : a∈A\E) : triangleCount G a≤19 := by
    have hNo := hNoL ha
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    have hBound := t33lo_triangle_local_bound G A B a ha 15 (hAE ha he) <|
      fun a' _ _=> (card_le_card (inter_subset_right :
        ((cutNbrs G a∩cutNbrs G a')∩B)⊆B)).trans_eq hBC
    rw [hAB] at hBound
    have hh := t33lo_triangle_low_sum_bound G H hl hZ hCover a 0
      (fun h=>False.elim (hNo (mem_cutNbrs.mp h)))
    change triangleCount G a≤K.card+15+_ at hBound
    omega
  have hTB {b : V} (hb : b∈B\R) : triangleCount G b≤J.card+1 := by
    obtain ⟨hb,hr⟩ := mem_sdiff.mp hb
    have hEmpty : (cutNbrs G b∩B).card=0 := by
      by_contra hh
      exact hr (mem_filter.mpr ⟨hb,by omega⟩)
    have hBound := t33lo_triangle_local_bound G B A b hb 0 (hBM b hb) <|
      fun b' hb' hadj=> False.elim
        ((by rw [hEmpty]; decide : ¬0<(cutNbrs G b∩B).card)
          (card_pos.mpr ⟨b',mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,hb'⟩⟩))
    rw [hBA] at hBound
    have hh := hLow b
    change triangleCount G b≤J.card+0+_ at hBound
    omega
  have hRC : R.card≤2*K.card := by
    have hRsub : R⊆K.biUnion id := by
      intro b hb
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨d,hd⟩ := card_pos.mp hb'
      obtain ⟨hdN,hdB⟩ := mem_inter.mp hd
      exact mem_biUnion.mpr ⟨{b,d},(odd_mem_edgePairs G B _).mpr
        ⟨b,d,hb,hdB,mem_cutNbrs.mp hdN,rfl⟩,mem_insert_self _ _⟩
    have hR := (card_le_card hRsub).trans card_biUnion_le
    have hS : (∑ P∈K,(id P).card)=2*K.card := by
      calc
        _ = ∑ P∈K,2 := by
          apply sum_congr rfl
          intro P hP
          exact (mem_powersetCard.mp (mem_filter.mp hP).1).2
        _ = _ := by simp [Nat.mul_comm]
    rwa [hS] at hR
  let X := (A\E)∪(B\R)
  have hXsub : X⊆H := by
    intro v hv
    rw [←hAB]
    exact (mem_union.mp hv).elim (fun h=>mem_union_left _ (mem_sdiff.mp h).1)
      (fun h=>mem_union_right _ (mem_sdiff.mp h).1)
  have hXsize : X.card+E.card+R.card=31 := by
    have hDis : Disjoint (A\E) (B\R) := hDis.mono sdiff_subset sdiff_subset
    have hAD := card_sdiff_add_card_eq_card hES
    have hBD := card_sdiff_add_card_eq_card (filter_subset _ _ : R⊆B)
    change (B\R).card+R.card=B.card at hBD
    change ((A\E)∪(B\R)).card+E.card+R.card=31
    rw [card_union_of_disjoint hDis]
    omega
  have hSize (C : ℕ) (U : Finset V) (hUH : U⊆H) (hU : ∀ v∈U, triangleCount G v≤C) :
      U.card≤(Icc 2 C : Finset ℕ).card := by
    have hSub : U.image (triangleCount G)⊆Icc 2 C := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨hMin v (hUH hv),hU v hv⟩
    have hCnt := card_le_card hSub
    rwa [card_image_of_injOn (hInj.mono hUH)] at hCnt
  have hExtend {b : V} (hb : b∈B) (hBR : 0<(cutNbrs G b∩B).card) : b∉X := by
    intro h
    rcases mem_union.mp h with h|h
    · exact Finset.disjoint_left.mp hDis (mem_sdiff.mp h).1 hb
    · exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hb,hBR⟩)
  have hAEcost := adjacentPairFamily_card_le_charged_edges G A E (A\E)
    (fun _ ha hn=>hAE ha hn) (fun _ ha hn _=>mem_sdiff.mpr ⟨ha,hn⟩)
  change J.card≤(A\E).card+(adjacentPairFamily G E).card at hAEcost
  have hAEparts := card_sdiff_add_card_eq_card hES
  constructor
  · by_contra! heSmall
    have hChoices : E.card=0 ∨ E.card=1 ∨ E.card=2 ∨ E.card=3 ∨ E.card=4 := by omega
    have hJ18 : J.card≤18 := by
      rcases hChoices with he|he|he|he|he
      all_goals rw [he] at hAEparts hEParts
      · have h0 : (0:ℕ).choose 2=0 := by decide
        omega
      · have h0 : (1:ℕ).choose 2=0 := by decide
        omega
      · have h0 : (2:ℕ).choose 2=1 := by decide
        omega
      · have h0 : (3:ℕ).choose 2=3 := by decide
        omega
      · have h0 : (4:ℕ).choose 2=6 := by decide
        omega
    have hC := hSize 19 X hXsub (fun _ hv=>(mem_union.mp hv).elim hTA
      (fun hb=>(hTB hb).trans (by omega)))
    have hFin : (Icc 2 19 : Finset ℕ).card=18 := by decide
    omega
  · intro heFive
    by_contra! hN2
    have hJ19 : J.card≤19 := by
      rw [heFive,show (5:ℕ).choose 2=10 by decide] at hEParts
      omega
    have hCaps := t33n_nonedge_caps G A B E hF (by omega) hDis hES
      (fun _ hv=>(mem_filter.mp hv).2) hCleanB hBM
      (fun b hb=>hMin b (highSide_mem.mp hb).1) (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
    rcases hCaps.1 with hbad|⟨b,hb,hbM,hbR⟩
    · change N.card≤1 at hbad
      omega
    · obtain ⟨hbB,hbRow⟩ := mem_filter.mp hb
      obtain ⟨d,hdN,hdB⟩ : ∃ d, d∈cutNbrs G b ∧ d∈B := by
        obtain ⟨d,hd⟩ := card_pos.mp hbM
        exact ⟨d,(mem_inter.mp hd).1,(mem_inter.mp hd).2⟩
      have hbd := mem_cutNbrs.mp hdN
      have hbX := hExtend hbB hbM
      have hdX := hExtend hdB (card_pos.mpr ⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr hbd.symm,hbB⟩⟩)
      have hdLow := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hCleanA hdB hbB hbd.symm hl
      have hdXno : ¬G.Adj d x := fun hdx=>
        t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
          hdB hbB hdx hbd.symm (fun a ha _=>hCleanA a ha)
      have hMate := t33n_matched_triangle_bound_without_support G A B H hAB hl hZ hCover
        hdB hbB hbd.symm hdLow hdXno (hBM d hdB) hbRow hDis
      have hDel := t33n_edge_erase_charge G A hx
      change _≤J.card at hDel
      have hd20 : triangleCount G d≤20 := by
        have hxDeg : 3≤(cutNbrs G x∩A).card := by
          have hs := card_sdiff_add_card_inter E (cutNbrs G x)
          have hM : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
          have he := card_erase_of_mem hM
          have hi : (E∩cutNbrs G x).card≤(cutNbrs G x∩A).card := card_le_card
            (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).2,hES (mem_inter.mp h).1⟩)
          omega
        omega
      let Y := insert b (insert d X)
      have hY : Y⊆H := insert_subset (highSide_mem.mp hbB).1 (insert_subset (highSide_mem.mp hdB).1 hXsub)
      have hYc : Y.card=X.card+2 := by
        change (insert b (insert d X)).card=_
        have h1 : b∉insert d X := by simp [hbd.ne,hbX]
        rw [card_insert_of_notMem h1,card_insert_of_notMem hdX]
      have hYR : ∀ v∈Y, triangleCount G v≤20 := by
        intro v hv
        rcases mem_insert.mp hv with rfl|hv
        · omega
        rcases mem_insert.mp hv with rfl|hv
        · exact hd20
        exact (mem_union.mp hv).elim (fun h=>(hTA h).trans (by omega))
          (fun h=>(hTB h).trans (by omega))
      have hC := hSize 20 Y hY hYR
      have hFinite : (Icc 2 20 : Finset ℕ).card=19 := by decide
      omega

#print axioms t33lo_both_clean_four_edges_forces_branching_five_and_near_complete
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_nonedge_caps_linked_sum (G : SimpleGraph V) (A B E : Finset V)
    (hF : Fails G) (hSize : B.card+2=((countSet G).card+1)/2)
    (hDis : Disjoint A B) (hES : E⊆A)
    (hEA : ∀ v∈E, 2≤(cutNbrs G v∩A).card)
    (hCleanB : ∀ v∈B, 3≤((cutNbrs G v)\B).card)
    (hBMatching : ∀ v∈B, (cutNbrs G v∩B).card≤1)
    (hMin : ∀ v∈B, 2≤triangleCount G v)
    (hInj : Set.InjOn (triangleCount G) (↑B : Set V)) :
    (by classical
      let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
      let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
      let L := F.filter (fun b=>0<(cutNbrs G b∩B).card)
      let W := fun b=>(((cutNbrs G b)\B).powersetCard 2).filter
        (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
      let I := (F\L).filter (fun b=>triangleCount G b=2)
      exact N.card≤I.card+∑ b∈L,(W b).card ∧ I.card≤1 ∧
        (∀ b∈F,(W b).card≤3 ∧ (W b).card+triangleCount G b≤6)) := by
  classical
  dsimp only
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
  let R : V → Finset (Finset V) := fun b=>((cutNbrs G b)\B).powersetCard 2
  let W : V → Finset (Finset V) := fun b=>(R b).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  have hAvB {v : V} (h : v∈A) : v∉B:=fun hb=>disjoint_left.mp hDis h hb
  have hKeep {v w : V} (hv : v∈E) (hvw : ¬G.Adj v w) :
      2≤(cutNbrs G v\(B∪{v,w})).card := by
    apply (hEA v hv).trans
    apply card_le_card
    intro r hr
    obtain ⟨hrN,hrA⟩ := mem_inter.mp hr
    refine mem_sdiff.mpr ⟨hrN,?_⟩
    intro he
    rcases mem_union.mp he with he | he
    · exact hAvB hrA he
    · simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl
      · exact (mem_cutNbrs.mp hrN).ne rfl
      · exact hvw (mem_cutNbrs.mp hrN)
  have hNSub : N ⊆ F.biUnion W := by
    intro T hT
    obtain ⟨hCard,hNC⟩ := mem_filter.mp hT
    obtain ⟨hTS,hTC⟩ := mem_powersetCard.mp hCard
    obtain ⟨x,u,hxu,rfl⟩ := card_eq_two.mp hTC
    have hx : x∈E := hTS (mem_insert_self x {u})
    have hu : u∈E := hTS (mem_insert_of_mem (mem_singleton_self u))
    have hNo : ¬G.Adj x u := by
      intro h
      have hp : ({x,u} : Finset V)∈adjacentPairFamily G E := (odd_mem_edgePairs G E _).mpr
        ⟨x,u,hx,hu,h,rfl⟩
      exact hNC (mem_filter.mp hp).2
    obtain ⟨b,hb,hRb,hbx,hbu⟩ := t33k_requires_blocker G B hF hSize hCleanB
      (hAvB (hES hx)) (hAvB (hES hu)) hxu (hKeep hx hNo)
      (by simpa only [pair_comm] using hKeep hu (fun he => hNo he.symm))
    have hxN := mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbx,hAvB (hES hx)⟩
    have huN := mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbu,hAvB (hES hu)⟩
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hRb⟩,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset hxN (singleton_subset_iff.mpr huN),card_pair hxu⟩,hNC⟩⟩
  have hW3 {b : V} (hb : b∈F) : (W b).card≤3 := by
    apply (card_le_card (filter_subset _ _)).trans
    change (R b).card≤3
    rw [show (R b).card=((cutNbrs G b)\B).card.choose 2 from card_powersetCard _ _,
      (mem_filter.mp hb).2]
    decide
  have hWDeg {b : V} (hb : b∈F) : (cutNbrs G b).card≤4 := by
    have x := card_sdiff_add_card_inter (cutNbrs G b) B
    have y := hBMatching b (mem_filter.mp hb).1
    have z := (mem_filter.mp hb).2
    omega
  have hWFull (b : V) : (W b).card + triangleCount G b≤(cutNbrs G b).card.choose 2 := by
    have hDisW : Disjoint (W b) (incidentPairImage G b) :=
      disjoint_left.mpr (fun _ hn hi=>(mem_filter.mp hn).2
        (fun _ hx _ hy hne => incidentPair_clique G b hi hx hy hne))
    have hS : W b ∪ incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2 := by
      intro T hT
      rcases mem_union.mp hT with hW | hI
      · obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp (mem_filter.mp hW).1
        exact mem_powersetCard.mpr ⟨hSub.trans sdiff_subset,hCard⟩
      · exact incidentPairImage_sub G b hI
    have hC := card_le_card hS
    rwa [card_union_of_disjoint hDisW,incidentPairImage_card,card_powersetCard] at hC
  have hW6 {b : V} (hb : b∈F) : (W b).card+triangleCount G b≤6 :=
    (hWFull b).trans ((Nat.choose_le_choose 2 (hWDeg hb)).trans (by decide))
  let L := F.filter (fun b=>0<(cutNbrs G b∩B).card)
  let I := (F\L).filter (fun b=>triangleCount G b=2)
  change N.card≤I.card+∑ b∈L,(W b).card ∧ I.card≤1 ∧ _
  have hFdisj : Disjoint L (F\L) := Finset.disjoint_sdiff
  have hFsum : (∑ b∈F,(W b).card)=(∑ b∈L,(W b).card)+(∑ b∈F\L,(W b).card) := by
    rw [←sum_union hFdisj,union_sdiff_of_subset (filter_subset _ _)]
  have hLow : (∑ b∈F\L,(W b).card)≤I.card := by
    have hl (b : V) (hb : b∈F\L) : (W b).card≤ (if triangleCount G b=2 then 1 else 0) := by
      obtain ⟨hbF,hbL⟩ := mem_sdiff.mp hb
      have hB0 : (cutNbrs G b∩B).card=0 := by
        by_contra h
        exact hbL (mem_filter.mpr ⟨hbF,by omega⟩)
      have hs := card_sdiff_add_card_inter (cutNbrs G b) B
      have hRow := (mem_filter.mp hbF).2
      have hDeg : (cutNbrs G b).card=3 := by omega
      have hW := hWFull b
      rw [hDeg,show (3:ℕ).choose 2=3 by decide] at hW
      have hLo := hMin b (mem_filter.mp hbF).1
      split <;> omega
    have h := sum_le_sum hl
    apply h.trans_eq
    rw [←sum_filter]
    simp [I]
  have hI : I.card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨haS,haR⟩ := mem_filter.mp ha
    obtain ⟨hbS,hbR⟩ := mem_filter.mp hb
    exact hInj (mem_filter.mp (mem_sdiff.mp haS).1).1
      (mem_filter.mp (mem_sdiff.mp hbS).1).1 (haR.trans hbR.symm)
  have hC := (card_le_card hNSub).trans card_biUnion_le
  rw [hFsum] at hC
  exact ⟨by omega,hI,fun b hb=>⟨hW3 hb,hW6 hb⟩⟩

private theorem t33n_two_linked_row_saturation
    {i r s p q : ℕ} (hi : i≤1) (hrs : 2≤r ∧ 2≤s ∧ r≠s)
    (hpr : p≤3 ∧ p+r≤6) (hqs : q≤3 ∧ q+s≤6)
    (hI : 0 < i → 3≤r ∧ 3≤s)
    (hSix : 6 ≤ i + p + q) : (r=3 ∧ p=3) ∨ (s=3 ∧ q=3) := by
  by_cases h : i=0
  · omega
  · have h' := hI (by omega)
    omega

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_saturated_row_mate_of_total (G : SimpleGraph V) (B : Finset V)
    {b : V} (hRow : ((cutNbrs G b)\B).card=3) (hMatch : (cutNbrs G b∩B).card≤1)
    (hSat : (by classical exact ((((cutNbrs G b)\B).powersetCard 2).filter
      (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))).card+triangleCount G b=6)) :
    ∃ d∈B, G.Adj b d ∧ (cutNbrs G b)\B⊆cutNbrs G d := by
  classical
  let M := cutNbrs G b
  let S := M\B
  let W := (S.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  let I := incidentPairImage G b
  change W.card+triangleCount G b=6 at hSat
  change S.card=3 at hRow
  have hs := card_sdiff_add_card_inter M B
  change S.card+(M∩B).card=M.card at hs
  change (M∩B).card≤1 at hMatch
  have hD : M.card=4 := by
    have hD : Disjoint W I := disjoint_left.mpr (fun _ hW hI=>
      (mem_filter.mp hW).2 (fun _ hu _ hv hne=>incidentPair_clique G b hI hu hv hne))
    have hS : W∪I⊆M.powersetCard 2 := by
      intro T ht
      rcases mem_union.mp ht with hW|hI
      · obtain ⟨hTS,hTC⟩ := mem_powersetCard.mp (mem_filter.mp hW).1
        exact mem_powersetCard.mpr ⟨hTS.trans sdiff_subset,hTC⟩
      · exact incidentPairImage_sub G b hI
    have hT := card_le_card hS
    rw [card_union_of_disjoint hD,show I.card=triangleCount G b from incidentPairImage_card G b,
      hSat,card_powersetCard] at hT
    by_contra hh
    have hcard : M.card≤3 := by omega
    have hUp := (Nat.choose_le_choose 2 hcard).trans (show (3:ℕ).choose 2≤3 by decide)
    omega
  have hPos : 0<(M∩B).card := by omega
  obtain ⟨d,hd⟩ := card_pos.mp hPos
  have hdB := (mem_inter.mp hd).2
  have hdM := (mem_inter.mp hd).1
  have hDis : Disjoint W I := disjoint_left.mpr (fun _ hW hI=>
    (mem_filter.mp hW).2 (fun _ hu _ hv hne=>incidentPair_clique G b hI hu hv hne))
  have hSub : W∪I⊆M.powersetCard 2 := by
    intro T ht
    rcases mem_union.mp ht with hW|hI
    · obtain ⟨hTS,hTC⟩ := mem_powersetCard.mp (mem_filter.mp hW).1
      exact mem_powersetCard.mpr ⟨hTS.trans sdiff_subset,hTC⟩
    · exact incidentPairImage_sub G b hI
  have hEq : W∪I=M.powersetCard 2 := by
    apply eq_of_subset_of_card_le hSub
    rw [card_union_of_disjoint hDis,show I.card=triangleCount G b from incidentPairImage_card G b,
      hSat,card_powersetCard,hD]
    decide
  refine ⟨d,hdB,mem_cutNbrs.mp hdM,?_⟩
  intro a ha
  have haM := (mem_sdiff.mp ha).1
  have haB := (mem_sdiff.mp ha).2
  have hda : d≠a := fun h=>haB (h ▸ hdB)
  have hPair : {d,a}∈M.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset hdM (singleton_subset_iff.mpr haM),card_pair hda⟩
  rw [←hEq] at hPair
  rcases mem_union.mp hPair with he|he
  · exact False.elim ((mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp he).1).1
      (mem_insert_self d {a}))).2 hdB)
  · exact mem_cutNbrs.mpr (incidentPair_clique G b he (mem_insert_self d {a})
      (mem_insert_of_mem (mem_singleton_self a)) hda)

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem t33lo_both_clean_four_edges_cannot_have_six_branch_at_most_three_strong
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q, 3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q), 3≤((cutNbrs G b)\highSide G c (!q)).card)
    (hK : (adjacentPairFamily G (highSide G c (!q))).card=4)
    (heSix : ((highSide G c q).filter (fun v=>2≤(cutNbrs G v∩highSide G c q).card)).card=6)
    (hdSmall : ((highSide G c q).filter (fun v=>3≤(cutNbrs G v∩highSide G c q).card)).card≤3) :
    False := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let D := A.filter (fun a=>3≤(cutNbrs G a∩A).card)
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let K := adjacentPairFamily G B
  let J := adjacentPairFamily G A
  let R := B.filter (fun b=>0<(cutNbrs G b∩B).card)
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  change K.card=4 at hK
  change E.card=6 at heSix
  change D.card≤3 at hdSmall
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAB : A∪B=H := highSides_union G c q
  have hBA : B∪A=H := by rw [union_comm,hAB]
  have hAC : A.card=16 := hBig
  have hBC : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    omega
  have hES : E⊆A := filter_subset _ _
  have hBM (b : V) (hb : b∈B) : (cutNbrs G b∩B).card≤1 :=
    t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hAll,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  obtain ⟨l,hl0⟩ := card_eq_one.mp (show (lowTwo G).card=1 by omega)
  have hl : l∈lowTwo G := by simp [hl0]
  have hCover (a : V) : a∈H ∨ a=l ∨ a=z := by
    rcases hCover0 a with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [hl0] using h))
    · exact Or.inr (Or.inr h)
  have hLow (v : V) : (∑ a ∈ (cutNbrs G v \ H), ((cutNbrs G a).card-1))≤1 :=
    t33lo_triangle_low_sum_bound G H hl hZ hCover v 1 (fun _=>le_rfl)
  have hEraw := t33lo_both_clean_large_branching_card_and_missing_pairs
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hN : 6≤N.card := hEraw.2.2.2.1 heSix hdSmall
  have hAE {a : V} (ha : a∈A) (he : a∉E) : (cutNbrs G a∩A).card≤1 := by
    by_contra! hh
    exact he (mem_filter.mpr ⟨ha,hh⟩)
  have hEParts : (adjacentPairFamily G E).card+N.card=E.card.choose 2 := by
    exact (card_filter_add_card_filter_not _).trans (card_powersetCard _ _)
  have hJ : J.card≤19 := by
    have hCh := adjacentPairFamily_card_le_charged_edges G A E (A\E)
      (fun _ ha hn=>hAE ha hn) (fun _ ha hn _=>mem_sdiff.mpr ⟨ha,hn⟩)
    have hDif := card_sdiff_add_card_eq_card hES
    change J.card≤(A\E).card+(adjacentPairFamily G E).card at hCh
    rw [heSix,show (6:ℕ).choose 2=15 by decide] at hEParts
    omega
  have hTA {a : V} (ha : a∈A\E) : triangleCount G a≤20 := by
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    have hBound := t33lo_triangle_local_bound G A B a ha 15 (hAE ha he) <|
      fun a' _ _=> (card_le_card (inter_subset_right :
        ((cutNbrs G a∩cutNbrs G a')∩B)⊆B)).trans_eq hBC
    rw [hAB] at hBound
    have hh := hLow a
    change triangleCount G a≤K.card+15+_ at hBound
    omega
  have hTB {b : V} (hb : b∈B\R) : triangleCount G b≤J.card+1 := by
    obtain ⟨hb,hr⟩ := mem_sdiff.mp hb
    have hEmpty : (cutNbrs G b∩B).card=0 := by
      by_contra hh
      exact hr (mem_filter.mpr ⟨hb,by omega⟩)
    have hBound := t33lo_triangle_local_bound G B A b hb 0 (hBM b hb) <|
      fun b' hb' hadj=> False.elim
        ((by rw [hEmpty]; decide : ¬0<(cutNbrs G b∩B).card)
          (card_pos.mpr ⟨b',mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,hb'⟩⟩))
    rw [hBA] at hBound
    have hh := hLow b
    change triangleCount G b≤J.card+0+_ at hBound
    omega
  have hRC : R.card≤2*K.card := by
    have hRsub : R⊆K.biUnion id := by
      intro b hb
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨d,hd⟩ := card_pos.mp hb'
      obtain ⟨hdN,hdB⟩ := mem_inter.mp hd
      exact mem_biUnion.mpr ⟨{b,d},(odd_mem_edgePairs G B _).mpr
        ⟨b,d,hb,hdB,mem_cutNbrs.mp hdN,rfl⟩,mem_insert_self _ _⟩
    have hR := (card_le_card hRsub).trans card_biUnion_le
    have hS : (∑ P∈K,(id P).card)=2*K.card := by
      calc
        _ = ∑ P∈K,2 := by
          apply sum_congr rfl
          intro P hP
          exact (mem_powersetCard.mp (mem_filter.mp hP).1).2
        _ = _ := by simp [Nat.mul_comm]
    rwa [hS] at hR
  let X := (A\E)∪(B\R)
  have hXsub : X⊆H := by
    intro v hv
    rw [←hAB]
    exact (mem_union.mp hv).elim (fun h=>mem_union_left _ (mem_sdiff.mp h).1)
      (fun h=>mem_union_right _ (mem_sdiff.mp h).1)
  have hXsize : X.card+E.card+R.card=31 := by
    have hDis : Disjoint (A\E) (B\R) := hDis.mono sdiff_subset sdiff_subset
    have hAD := card_sdiff_add_card_eq_card hES
    have hBD := card_sdiff_add_card_eq_card (filter_subset _ _ : R⊆B)
    change (B\R).card+R.card=B.card at hBD
    change ((A\E)∪(B\R)).card+E.card+R.card=31
    rw [card_union_of_disjoint hDis]
    omega
  have hSize (C : ℕ) (U : Finset V) (hUH : U⊆H) (hU : ∀ v∈U, triangleCount G v≤C) :
      U.card≤(Icc 2 C : Finset ℕ).card := by
    have hSub : U.image (triangleCount G)⊆Icc 2 C := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨hMin v (hUH hv),hU v hv⟩
    have hCnt := card_le_card hSub
    rwa [card_image_of_injOn (hInj.mono hUH)] at hCnt
  have hExtend {b : V} (hb : b∈B) (hBR : 0<(cutNbrs G b∩B).card) : b∉X := by
    intro h
    rcases mem_union.mp h with h|h
    · exact Finset.disjoint_left.mp hDis (mem_sdiff.mp h).1 hb
    · exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hb,hBR⟩)
  obtain ⟨l',x,y,hLow',hx,hy,_,hLowNbr,hxBranch⟩ :=
    t33lo_both_clean_split_support_is_internal_branching G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hl' : l'∈lowTwo G := by simp [hLow']
  have hll : l'=l := by simpa [hl0] using hl'
  subst l'
  change 2≤(cutNbrs G x∩A).card at hxBranch
  have hxE : x∈E := mem_filter.mpr ⟨hx,hxBranch⟩
  have hxMissing := t33lo_both_clean_split_support_misses_at_most_one_branching G hF hShape hn ht hh
    c hMax q hBig hCleanA hCleanB hl hx hy hLowNbr hxBranch
  have hxMissing' : ((E\cutNbrs G x).erase x).card≤1 := by
    apply (card_le_card (t := A.filter (fun u=>u≠x ∧ ¬G.Adj x u ∧ 2≤(cutNbrs G u∩A).card)) ?_).trans hxMissing
    intro u hu
    obtain ⟨hux,hu⟩ := mem_erase.mp hu
    obtain ⟨huE,huN⟩ := mem_sdiff.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp huE).1,hux,fun h=>huN (mem_cutNbrs.mpr h),(mem_filter.mp huE).2⟩
  have hxDeg : 4≤(cutNbrs G x∩A).card := by
    have hs := card_sdiff_add_card_inter E (cutNbrs G x)
    have hM : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
    have he := card_erase_of_mem hM
    have hi : (E∩cutNbrs G x).card≤(cutNbrs G x∩A).card := card_le_card
      (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).2,hES (mem_inter.mp h).1⟩)
    omega
  let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
  let L := F.filter (fun b=>0<(cutNbrs G b∩B).card)
  let W : V→Finset (Finset V) := fun b=>(((cutNbrs G b)\B).powersetCard 2).filter
    (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  let I := (F\L).filter (fun b=>triangleCount G b=2)
  have hBudget := t33n_nonedge_caps_linked_sum G A B E hF (by omega) hDis hES
    (fun _ hv=>(mem_filter.mp hv).2) hCleanB hBM (fun b hb=>hMin b (highSide_mem.mp hb).1)
    (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
  have hBudget1 : N.card≤I.card+∑ b∈L,(W b).card := hBudget.1
  have hBudget2 : I.card≤1 := hBudget.2.1
  have hBudget3 : ∀ b∈F,(W b).card≤3 ∧ (W b).card+triangleCount G b≤6 := hBudget.2.2
  have hLF {b : V} (hb : b∈L) : b∈F := (mem_filter.mp hb).1
  have hLB {b : V} (hb : b∈L) : b∈B := (mem_filter.mp (hLF hb)).1
  have hLR {b : V} (hb : b∈L) : 0<(cutNbrs G b∩B).card := (mem_filter.mp hb).2
  have hLT {b : V} (hb : b∈L) : triangleCount G b≤6 := by
    have h := (hBudget3 b (hLF hb)).2
    omega
  have hSum : (∑ b∈L,(W b).card)≤L.card*3 := by
    calc
      _ ≤ ∑ b∈L,3 := sum_le_sum (fun b hb=>(hBudget3 b (hLF hb)).1)
      _ = _ := by simp
  have hLC2 : 2≤L.card := by
    by_contra! h
    omega
  have hThree {a b d : V} (ha : a∈B) (hb : b∈B) (hd : d∈B)
      (haX : a∉X) (hbX : b∉X) (hdX : d∉X)
      (hab : a≠b) (had : a≠d) (hbd : b≠d)
      (haT : triangleCount G a≤20) (hbT : triangleCount G b≤20)
      (hdT : triangleCount G d≤20) : False := by
    let Y := insert a (insert b (insert d X))
    have hY : Y⊆H := insert_subset (highSide_mem.mp ha).1
      (insert_subset (highSide_mem.mp hb).1 (insert_subset (highSide_mem.mp hd).1 hXsub))
    have hYR : ∀ v∈Y, triangleCount G v≤20 := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact haT
      rcases mem_insert.mp hv with rfl|hv
      · exact hbT
      rcases mem_insert.mp hv with rfl|hv
      · exact hdT
      exact (mem_union.mp hv).elim hTA (fun h=>(hTB h).trans (by omega))
    have hCard : Y.card=X.card+3 := by
      change (insert a (insert b (insert d X))).card=_
      have h1 : a∉insert b (insert d X) := by simp [hab,had,haX]
      have h2 : b∉insert d X := by simp [hbd,hbX]
      rw [card_insert_of_notMem h1,card_insert_of_notMem h2,card_insert_of_notMem hdX]
    have hC := hSize 20 Y hY hYR
    have hFin : (Icc 2 20 : Finset ℕ).card=19 := by decide
    omega
  by_cases hLC3 : 3≤L.card
  · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1<L.card by omega)
    have hp : ({a,b}:Finset V)⊆L := insert_subset ha (singleton_subset_iff.mpr hb)
    have he := card_sdiff_add_card_eq_card hp
    rw [card_pair hab] at he
    obtain ⟨d,hd⟩ := card_pos.mp (show 0<(L\{a,b}).card by omega)
    obtain ⟨hdL,hdN⟩ := mem_sdiff.mp hd
    exact hThree (hLB ha) (hLB hb) (hLB hdL)
      (hExtend (hLB ha) (hLR ha)) (hExtend (hLB hb) (hLR hb)) (hExtend (hLB hdL) (hLR hdL))
      hab (fun h=>hdN (h ▸ mem_insert_self a {b}))
      (fun h=>hdN (h ▸ mem_insert_of_mem (mem_singleton_self b)))
      ((hLT ha).trans (by decide)) ((hLT hb).trans (by decide)) ((hLT hdL).trans (by decide))
  have hLC : L.card=2 := by omega
  obtain ⟨a,b,hab,hL⟩ := card_eq_two.mp hLC
  have ha : a∈L := hL.symm ▸ mem_insert_self a {b}
  have hb : b∈L := hL.symm ▸ mem_insert_of_mem (mem_singleton_self b)
  have hRankNe : triangleCount G a≠triangleCount G b := fun h=>hab
    (hInj (highSide_mem.mp (hLB ha)).1 (highSide_mem.mp (hLB hb)).1 h)
  have hGe {v : V} (hv : v∈L) : 0<I.card → 3≤triangleCount G v := by
    intro h
    obtain ⟨r,hr⟩ := card_pos.mp h
    obtain ⟨hr0,hr2⟩ := mem_filter.mp hr
    obtain ⟨hrF,hrN⟩ := mem_sdiff.mp hr0
    have hrB : r∈B := (mem_filter.mp hrF).1
    have hvLo := hMin v (highSide_mem.mp (hLB hv)).1
    by_contra! hv3
    have he := hInj (highSide_mem.mp hrB).1 (highSide_mem.mp (hLB hv)).1
      (hr2.trans (by omega))
    exact hrN (he.symm ▸ hv)
  rw [hL,sum_insert (by simp [hab]),sum_singleton] at hBudget1
  have hSat := t33n_two_linked_row_saturation hBudget2
    ⟨hMin a (highSide_mem.mp (hLB ha)).1,hMin b (highSide_mem.mp (hLB hb)).1,hRankNe⟩
    (hBudget3 a (hLF ha)) (hBudget3 b (hLF hb)) (fun h=>⟨hGe ha h,hGe hb h⟩) (by omega)
  have hContr {a b : V} (ha : a∈L) (hb : b∈L) (hab : a≠b)
      (has : triangleCount G a=3 ∧ (W a).card=3) : False := by
    have haRow := (mem_filter.mp (hLF ha)).2
    have hbRow := (mem_filter.mp (hLF hb)).2
    obtain ⟨d,hd,had,hSub⟩ := t33n_saturated_row_mate_of_total G B haRow (hBM a (hLB ha)) (by change (W a).card+triangleCount G a=6; omega)
    have hdb : d≠b := by
      intro he
      subst d
      have hSS : (cutNbrs G a)\B⊆(cutNbrs G b)\B := by
        intro v hv
        exact mem_sdiff.mpr ⟨hSub hv,(mem_sdiff.mp hv).2⟩
      have hEq := eq_of_subset_of_card_le hSS (by rw [haRow,hbRow])
      have hSub' : (cutNbrs G b)\B⊆cutNbrs G a := by rw [←hEq]; exact sdiff_subset
      have hr : triangleCount G a≠triangleCount G b := fun h=>hab
        (hInj (highSide_mem.mp (hLB ha)).1 (highSide_mem.mp (hLB hb)).1 h)
      exact (t33n_saturated_distinct_mates G B (hLB ha) (hLB hb) hd hr hBM had hSub
        ⟨a,hLB ha,had.symm,hSub'⟩).2 rfl
    have hdNoL := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hCleanA hd
      (hLB ha) had.symm hl
    have hdNoX : ¬G.Adj d x := fun hdx=>
      t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hLowNbr
        hd (hLB ha) hdx had.symm (fun a ha _=>hCleanA a ha)
    have hh := t33n_matched_triangle_bound_without_support G A B H hAB hl hZ hCover
      hd (hLB ha) had.symm hdNoL hdNoX (hBM d hd) haRow hDis
    have hDel := t33n_edge_erase_charge G A hx
    change _≤J.card at hDel
    exact hThree (hLB ha) (hLB hb) hd (hExtend (hLB ha) (hLR ha))
      (hExtend (hLB hb) (hLR hb))
      (hExtend hd (card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,hLB ha⟩⟩))
      hab had.ne hdb.symm ((hLT ha).trans (by decide)) ((hLT hb).trans (by decide)) (by omega)
  exact hSat.elim (hContr ha hb hab) (hContr hb ha hab.symm)

#print axioms t33lo_both_clean_four_edges_cannot_have_six_branch_at_most_three_strong
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem t33n_two_triples_cover_quad {a b c d : V}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (U W : Finset V) (hU : U.card=3) (hW : W.card=3)
    (hAC : a∈U ∧ c∈U ∨ a∈W ∧ c∈W)
    (hAD : a∈U ∧ d∈U ∨ a∈W ∧ d∈W)
    (hBC : b∈U ∧ c∈U ∨ b∈W ∧ c∈W)
    (hBD : b∈U ∧ d∈U ∨ b∈W ∧ d∈W) :
    (U={a,c,d} ∧ W={b,c,d}) ∨ (U={b,c,d} ∧ W={a,c,d}) ∨
      (U={a,b,c} ∧ W={a,b,d}) ∨ (U={a,b,d} ∧ W={a,b,c}) := by
  classical
  have hFourC : ({a,b,c,d}:Finset V).card=4 := by
    rw [card_insert_of_notMem (by simp [hab,hac,had]),card_insert_of_notMem (by simp [hbc,hbd]),card_pair hcd]
  have hNo4 (S : Finset V) (hS : S.card=3) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) : False := by
    have h := card_le_card (insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))))
    rw [hFourC,hS] at h
    omega
  have hEq {S : Finset V} (hS : S.card=3) {x y z : V} (hx : x∈S) (hy : y∈S) (hz : z∈S)
      (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) : S={x,y,z} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    rw [hS,card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz]
  have hPhase (U W : Finset V) (hU : U.card=3) (hW : W.card=3)
      (hacU : a∈U ∧ c∈U) (hAD : a∈U ∧ d∈U ∨ a∈W ∧ d∈W)
      (hBC : b∈U ∧ c∈U ∨ b∈W ∧ c∈W)
      (hBD : b∈U ∧ d∈U ∨ b∈W ∧ d∈W) :
      (U={a,c,d} ∧ W={b,c,d}) ∨ (U={a,b,c} ∧ W={a,b,d}) := by
    have hBW : b∈W ∧ d∈W := hBD.resolve_left (fun h=>hNo4 U hU hacU.1 h.1 hacU.2 h.2)
    rcases hAD with hAD | hAD
    · have hBCW := hBC.resolve_left (fun h=>hNo4 U hU hacU.1 h.1 hacU.2 hAD.2)
      exact Or.inl ⟨hEq hU hacU.1 hacU.2 hAD.2 hac had hcd,
        hEq hW hBW.1 hBCW.2 hBW.2 hbc hbd hcd⟩
    · have hBCU := hBC.resolve_right (fun h=>hNo4 W hW hAD.1 h.1 h.2 hBW.2)
      exact Or.inr ⟨hEq hU hacU.1 hBCU.1 hacU.2 hab hac hbc,
        hEq hW hAD.1 hBW.1 hBW.2 hab had hbd⟩
  rcases hAC with h|h
  · rcases hPhase U W hU hW h hAD hBC hBD with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases hPhase W U hW hU h hAD.symm hBC.symm hBD.symm with h|h
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem t33n_strong_support_partition_pairs
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card)
    {l x y : V} (hl : l∈lowTwo G) (hx : x∈highSide G c q) (hy : y∈highSide G c (!q))
    (hL : cutNbrs G l={x,y}) (hxBranch : 2≤(cutNbrs G x∩highSide G c q).card)
    (he : 3 ≤ (((highSide G c q).filter (fun v => 3 ≤ (cutNbrs G v∩highSide G c q).card)).erase x).card) :
    (let D := (highSide G c q).filter (fun v=>3≤(cutNbrs G v∩highSide G c q).card)
     (D.erase x).card=4 → x∈D →
       ∃ b₂∈highSide G c (!q), ∃ b₃∈highSide G c (!q),
         (cutNbrs G b₂∩highSide G c (!q))=∅ ∧ (cutNbrs G b₃∩highSide G c (!q))=∅ ∧
         (cutNbrs G b₂).card=3 ∧ (cutNbrs G b₃).card=3 ∧
         triangleCount G b₂=2 ∧ triangleCount G b₃=3 ∧ G.Adj b₂ x ∧ G.Adj b₃ x ∧
         D.erase x=(cutNbrs G b₂).erase x∪(cutNbrs G b₃).erase x) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  change 2≤(cutNbrs G x∩A).card at hxBranch
  let D := A.filter (fun v => 3 ≤ (cutNbrs G v ∩ A).card)
  change 3≤(D.erase x).card at he
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hB : B.card = 15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    change A.card=16 at hBig
    omega
  have hAvB {v : V} (hv : v ∈ A) : v ∉ B := fun hb => disjoint_left.mp hDis hv hb
  have hlHigh : l∉highVertices G := by
    intro h
    have := mem_lowTwo.mp hl
    have := mem_highVertices.mp h
    omega
  have hxl : G.Adj x l := (mem_cutNbrs.mp (by simp [hL] : x∈cutNbrs G l)).symm
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  let F := B.filter (fun b => G.Adj b x ∧ (cutNbrs G b∩B)=∅ ∧ (cutNbrs G b).card=3)
  have hFsmall {b : V} (hb : b∈F) : 2≤triangleCount G b ∧ triangleCount G b≤3 := by
    obtain ⟨hbB,_,_,hDeg⟩ := mem_filter.mp hb
    have hm := hMin b (highSide_mem.mp hbB).1
    have hUpper := card_le_card (show incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2
      from fun P hP => incidentPairImage_sub G b hP)
    rw [incidentPairImage_card,card_powersetCard,hDeg] at hUpper
    exact ⟨hm,hUpper.trans (by decide)⟩
  have hFInj : Set.InjOn (triangleCount G) (↑F : Set V) :=
    hInj.mono (fun b hb=>(highSide_mem.mp (mem_filter.mp hb).1).1)
  have hFS : F.image (triangleCount G) ⊆ Icc 2 3 := by
    intro n hn'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn'
    exact mem_Icc.mpr (hFsmall hb)
  have hFC : F.card≤2 := by
    have h := card_le_card hFS
    rwa [card_image_of_injOn hFInj,show (Icc 2 3 : Finset ℕ).card=2 by decide] at h
  have hBlock {u : V} (hu : u∈D.erase x) :
      ∃ b∈F, u∈(cutNbrs G b).erase x := by
    obtain ⟨hux,huD⟩ := mem_erase.mp hu
    obtain ⟨huA,huStrong⟩ := mem_filter.mp huD
    let X := (cutNbrs G x∩A).erase u
    have hX : X.Nonempty := by
      apply card_pos.mp
      rw [show X=(cutNbrs G x∩A).erase u from rfl]
      by_cases hm : u∈cutNbrs G x∩A
      · rw [card_erase_of_mem hm]
        omega
      · rw [erase_eq_of_notMem hm]
        omega
    obtain ⟨r,hr⟩ := hX
    obtain ⟨hru,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrN,hrA⟩ := mem_inter.mp hr'
    have hlOut : l∈(cutNbrs G x)\(B∪{x,u}) := by
      refine mem_sdiff.mpr ⟨mem_cutNbrs.mpr hxl,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hlHigh (highSide_mem.mp he).1
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim (fun hlx=>hlHigh (hlx ▸ (highSide_mem.mp hx).1))
          (fun hlu=>hlHigh (hlu ▸ (highSide_mem.mp huA).1))
    have hrOut : r∈(cutNbrs G x)\(B∪{x,u}) := by
      refine mem_sdiff.mpr ⟨hrN,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hAvB hrA he
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim (mem_cutNbrs.mp hrN).ne.symm hru
    have hxOut : 2≤((cutNbrs G x)\(B∪{x,u})).card :=
      one_lt_card.mpr ⟨l,hlOut,r,hrOut,fun e=>hlHigh (e ▸ (highSide_mem.mp hrA).1)⟩
    have huOut : 2≤((cutNbrs G u)\(B∪{x,u})).card := by
      have hc' : 2≤((cutNbrs G u∩A).erase x).card := by
        by_cases h : x∈cutNbrs G u∩A
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      apply hc'.trans
      apply card_le_card
      intro v hv
      obtain ⟨hvx,hv'⟩ := mem_erase.mp hv
      obtain ⟨hvN,hvA⟩ := mem_inter.mp hv'
      refine mem_sdiff.mpr ⟨hvN,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hAvB hvA he
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim hvx (mem_cutNbrs.mp hvN).ne.symm
    obtain ⟨b,hb,hRow,hbx,hbu⟩ := t33k_requires_blocker G B hF (by omega) hCleanB
      (hAvB hx) (hAvB huA) hux.symm hxOut huOut
    have hEmpty : cutNbrs G b∩B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
        hb (mem_inter.mp hv).2 hbx (mem_cutNbrs.mp (mem_inter.mp hv).1) (fun a ha _=>hCleanA a ha)
    have hDeg : (cutNbrs G b).card=3 := by
      have hs := card_sdiff_add_card_inter (cutNbrs G b) B
      rw [hEmpty,card_empty] at hs
      omega
    exact ⟨b,mem_filter.mpr ⟨hb,hbx,hEmpty,hDeg⟩,mem_erase.mpr ⟨hux,mem_cutNbrs.mpr hbu⟩⟩
  let W := F.biUnion (fun b => (cutNbrs G b).erase x)
  have hS : D.erase x⊆W := fun _ hu=>mem_biUnion.mpr (hBlock hu)
  have hW : W.card≤F.card*2 := by
    have hBound : W.card≤∑ b∈F,((cutNbrs G b).erase x).card := card_biUnion_le
    have hSum : (∑ b∈F,((cutNbrs G b).erase x).card)=F.card*2 := by
      calc
        _ = ∑ b∈F, 2 := by
          apply sum_congr rfl
          intro b hb
          obtain ⟨_,hbx,_,hDeg⟩ := mem_filter.mp hb
          rw [card_erase_of_mem (mem_cutNbrs.mpr hbx),hDeg]
        _ = _ := by simp
    rwa [hSum] at hBound
  have hDC := (card_le_card hS).trans hW
  have hFull : F.image (triangleCount G) = Icc 2 3 := by
    apply eq_of_subset_of_card_le hFS
    rw [card_image_of_injOn hFInj,show (Icc 2 3 : Finset ℕ).card=2 by decide]
    omega
  change (D.erase x).card=4 → x∈D → _
  intro hDE _
  have hWeq : D.erase x=W := eq_of_subset_of_card_le hS (by omega)
  have h2 : 2∈F.image (triangleCount G) := by rw [hFull]; decide
  have h3 : 3∈F.image (triangleCount G) := by rw [hFull]; decide
  obtain ⟨b₂,hb₂,ht₂⟩ := mem_image.mp h2
  obtain ⟨b₃,hb₃,ht₃⟩ := mem_image.mp h3
  have hne : b₂≠b₃ := fun h=>by rw [h] at ht₂; omega
  have hEq : F={b₂,b₃} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hb₂ (singleton_subset_iff.mpr hb₃))
    rwa [card_pair hne]
  have hP : D.erase x=(cutNbrs G b₂).erase x∪(cutNbrs G b₃).erase x := by
    rw [hWeq,show W=F.biUnion (fun b=>(cutNbrs G b).erase x) from rfl,hEq,
      biUnion_insert]
    simp
  obtain ⟨hb₂B,hb₂x,hb₂I,hb₂D⟩ := mem_filter.mp hb₂
  obtain ⟨hb₃B,hb₃x,hb₃I,hb₃D⟩ := mem_filter.mp hb₃
  exact ⟨b₂,hb₂B,b₃,hb₃B,hb₂I,hb₃I,hb₂D,hb₃D,ht₂,ht₃,hb₂x,hb₃x,hP⟩

end Wowii384b.Kernel
