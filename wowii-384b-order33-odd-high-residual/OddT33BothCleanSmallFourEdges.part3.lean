
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_strong_pairs_need_linked_blocker (G : SimpleGraph V)
    (A B D : Finset V) (hF : Fails G) (hSize : B.card+2=((countSet G).card+1)/2)
    (hDis : Disjoint A B) (hDS : D⊆A) (hD : 5≤D.card)
    (hDA : ∀ a∈D, 3≤(cutNbrs G a∩A).card)
    (hCleanB : ∀ b∈B, 3≤((cutNbrs G b)\B).card)
    (hMin : ∀ b∈B, 2≤triangleCount G b)
    (hInj : Set.InjOn (triangleCount G) (↑B : Set V)) :
    ∃ b∈B, ((cutNbrs G b)\B).card=3 ∧ 0<(cutNbrs G b∩B).card := by
  classical
  by_contra! hNone
  let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
  let P : V→Finset (Finset V) := fun b=>((cutNbrs G b)\B).powersetCard 2
  have hAvB {a : V} (ha : a∈A) : a∉B := fun hb=>disjoint_left.mp hDis ha hb
  have hKeep {a d : V} (ha : a∈D) : 2≤((cutNbrs G a)\(B∪{a,d})).card := by
    have hL := hDA a ha
    have hC : 2≤((cutNbrs G a∩A).erase d).card := by
      by_cases h : d∈cutNbrs G a∩A
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    refine hC.trans (card_le_card ?_)
    intro u hu
    obtain ⟨hne,hUI⟩ := mem_erase.mp hu
    obtain ⟨hUN,hUA⟩ := mem_inter.mp hUI
    refine mem_sdiff.mpr ⟨hUN,?_⟩
    intro hw
    rcases mem_union.mp hw with hB|hPair
    · exact hAvB hUA hB
    · simp only [mem_insert,mem_singleton] at hPair
      exact hPair.elim (mem_cutNbrs.mp hUN).ne.symm hne
  have hCover : D.powersetCard 2⊆F.biUnion P := by
    intro T ht
    obtain ⟨hSub,hC⟩ := mem_powersetCard.mp ht
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hC
    have hx := hSub (mem_insert_self x {y})
    have hy := hSub (mem_insert_of_mem (mem_singleton_self y))
    obtain ⟨b,hb,hRow,hbx,hby⟩ := t33k_requires_blocker G B hF hSize hCleanB
      (hAvB (hDS hx)) (hAvB (hDS hy)) hxy (hKeep hx)
      (by simpa only [pair_comm] using (hKeep (d:=x) hy))
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hRow⟩,
      mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbx,hAvB (hDS hx)⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hby,hAvB (hDS hy)⟩)),hC⟩⟩
  have hFR : F.image (triangleCount G)⊆Icc 2 3 := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    obtain ⟨hbB,hRow⟩ := mem_filter.mp hb
    have he : (cutNbrs G b∩B).card=0 := by have hh := hNone b hbB hRow; omega
    have hs := card_sdiff_add_card_inter (cutNbrs G b) B
    have hDeg : (cutNbrs G b).card=3 := by omega
    have hr := card_le_card (incidentPairImage_sub G b)
    rw [incidentPairImage_card,card_powersetCard,hDeg] at hr
    exact mem_Icc.mpr ⟨hMin b hbB,hr.trans (by decide)⟩
  have hFC := card_le_card hFR
  rw [card_image_of_injOn (hInj.mono (fun _ h=>(mem_filter.mp h).1)),
    show (Icc 2 3 : Finset ℕ).card=2 by decide] at hFC
  change F.card≤2 at hFC
  have hCoverC := (card_le_card hCover).trans card_biUnion_le
  have hSum : (∑ b∈F,(P b).card)=3*F.card := by
    calc
      _ = ∑ b∈F,3 := by
        apply sum_congr rfl
        intro b hb
        change (((cutNbrs G b)\B).powersetCard 2).card=3
        rw [card_powersetCard,(mem_filter.mp hb).2]
        decide
      _ = _ := by simp [Nat.mul_comm]
  rw [card_powersetCard,hSum] at hCoverC
  have hEx := (Nat.choose_le_choose 2 hD)
  have h5 : (5:ℕ).choose 2=10 := by decide
  omega

end Wowii384b.Kernel
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem t33lo_both_clean_small_side_at_least_four_edges
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q, 3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q), 3≤((cutNbrs G b)\highSide G c (!q)).card) :
    4≤(adjacentPairFamily G (highSide G c (!q))).card := by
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
  change 4≤K.card
  by_contra! hK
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
  have hE : E.card≤6 := hEraw.1
  have hN : E.card=6 → 4≤N.card := hEraw.2.1
  have hAE {a : V} (ha : a∈A) (he : a∉E) : (cutNbrs G a∩A).card≤1 := by
    by_contra! hh
    exact he (mem_filter.mpr ⟨ha,hh⟩)
  have hEParts : (adjacentPairFamily G E).card+N.card=E.card.choose 2 := by
    exact (card_filter_add_card_filter_not _).trans (card_powersetCard _ _)
  have hJ : J.card≤21 := by
    have hCh := adjacentPairFamily_card_le_charged_edges G A E (A\E)
      (fun _ ha hn=>hAE ha hn) (fun _ ha hn _=>mem_sdiff.mpr ⟨ha,hn⟩)
    have hDif := card_sdiff_add_card_eq_card hES
    have hCases : E.card=0 ∨ E.card=1 ∨ E.card=2 ∨ E.card=3 ∨ E.card=4 ∨ E.card=5 ∨ E.card=6 := by omega
    change J.card≤(A\E).card+(adjacentPairFamily G E).card at hCh
    rcases hCases with he|he|he|he|he|he|he
    all_goals rw [he] at hEParts hDif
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
    · have h0 : (5:ℕ).choose 2=10 := by decide
      omega
    · have h0 : (6:ℕ).choose 2=15 := by decide
      have hFour := hN he
      omega
  have hTA {a : V} (ha : a∈A\E) : triangleCount G a≤19 := by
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
  have hDS : D⊆A := filter_subset _ _
  have hD : D.card≤5 := (t33lo_both_clean_large_strong_vertices_le_five
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB).1
  have hCaps := t33n_nonedge_caps G A B E hF (by omega) hDis hES
    (fun _ hv=>(mem_filter.mp hv).2) hCleanB hBM
    (fun b hb=>hMin b (highSide_mem.mp hb).1) (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
  have hSize (C : ℕ) (U : Finset V) (hUH : U⊆H) (hU : ∀ v∈U, triangleCount G v≤C) :
      U.card≤(Icc 2 C : Finset ℕ).card := by
    have hSub : U.image (triangleCount G)⊆Icc 2 C := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨hMin v (hUH hv),hU v hv⟩
    have hCnt := card_le_card hSub
    rwa [card_image_of_injOn (hInj.mono hUH)] at hCnt
  have hSmall (C : ℕ) (h₁ : 19≤C) (h₂ : J.card+1≤C) :
      ∀ v∈X, triangleCount G v≤C := by
    intro v hv
    exact (mem_union.mp hv).elim (fun ha=>(hTA ha).trans h₁) (fun hb=>(hTB hb).trans h₂)
  have hExtend {b : V} (hb : b∈B) (hBR : 0<(cutNbrs G b∩B).card) : b∉X := by
    intro h
    rcases mem_union.mp h with h|h
    · exact Finset.disjoint_left.mp hDis (mem_sdiff.mp h).1 hb
    · exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hb,hBR⟩)
  have hRank6 {b : V} (hb : b∈B) (hRow : ((cutNbrs G b)\B).card=3) :
      triangleCount G b≤6 := by
    have hs := card_sdiff_add_card_inter (cutNbrs G b) B
    have hm := hBM b hb
    have hDeg : (cutNbrs G b).card≤4 := by omega
    have hI := card_le_card (incidentPairImage_sub G b)
    rw [incidentPairImage_card,card_powersetCard] at hI
    exact hI.trans ((Nat.choose_le_choose 2 hDeg).trans (by decide))
  have hExtendSmall (C : ℕ) (h₁ : 19≤C) (h₂ : J.card+1≤C)
      (b : V) (hb : b∈B) (hbM : 0<(cutNbrs G b∩B).card) (hbR : triangleCount G b≤6) :
      X.card+1≤(Icc 2 C : Finset ℕ).card := by
    have hH : insert b X⊆H := insert_subset (highSide_mem.mp hb).1 hXsub
    have hB : ∀ v∈insert b X, triangleCount G v≤C := by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · omega
      · exact hSmall C h₁ h₂ v h
    have hs := hSize C (insert b X) hH hB
    rwa [card_insert_of_notMem (hExtend hb hbM)] at hs
  have hAEcost := adjacentPairFamily_card_le_charged_edges G A E (A\E)
    (fun _ ha hn=>hAE ha hn) (fun _ ha hn _=>mem_sdiff.mpr ⟨ha,hn⟩)
  change J.card≤(A\E).card+(adjacentPairFamily G E).card at hAEcost
  have hAEparts := card_sdiff_add_card_eq_card hES
  by_cases heSmall : E.card≤4
  · have hc : E.card.choose 2≤(4:ℕ).choose 2 := Nat.choose_le_choose 2 heSmall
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
    have hCount := hSize 19 X hXsub (hSmall 19 (by omega) (by omega))
    have hFinite : (Icc 2 19 : Finset ℕ).card=18 := by decide
    omega
  by_cases heFive : E.card=5
  · have hN1 := hEraw.2.2.2.2.2 heFive
    change 1≤N.card at hN1
    have hJ20 : J.card≤20 := by
      rw [heFive,show (5:ℕ).choose 2=10 by decide] at hEParts
      omega
    obtain ⟨b,hb,hbM,hbR⟩ : ∃ b∈B, 0<(cutNbrs G b∩B).card ∧ triangleCount G b≤6 := by
      rcases hCaps.1 with h|⟨b,hb,hm,hr⟩
      · have hd := hEraw.2.2.2.2.1 heFive h
        change D.card=5 at hd
        obtain ⟨b,hb,hr,hm⟩ := t33n_strong_pairs_need_linked_blocker G A B D hF (by omega)
          hDis hDS (by omega) (fun _ hv=>(mem_filter.mp hv).2) hCleanB
          (fun b hb=>hMin b (highSide_mem.mp hb).1) (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
        exact ⟨b,hb,hm,hRank6 hb hr⟩
      · exact ⟨b,(mem_filter.mp hb).1,hm,hr⟩
    have hCount := hExtendSmall 21 (by omega) (by omega) b hb hbM hbR
    have hFinite : (Icc 2 21 : Finset ℕ).card=20 := by decide
    omega
  have heSix : E.card=6 := by
    change (A.filter (fun a=>2≤(cutNbrs G a∩A).card)).card≤6 at hE
    change E.card≤6 at hE
    omega
  by_cases hdSmall : D.card≤3
  · have hN6 := hEraw.2.2.2.1 heSix hdSmall
    change 6≤N.card at hN6
    have hJ19 : J.card≤19 := by
      rw [heSix,show (6:ℕ).choose 2=15 by decide] at hEParts
      omega
    rcases hCaps.1 with hbad|⟨b,hb,hbM,hbR⟩
    · change N.card≤1 at hbad
      omega
    · have hCount := hExtendSmall 20 (by omega) (by omega) b (mem_filter.mp hb).1 hbM hbR
      have hFinite : (Icc 2 20 : Finset ℕ).card=19 := by decide
      omega
  have hdNe : D.card≠4 := hEraw.2.2.1 heSix
  have hdFive : D.card=5 := by omega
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
  have hxDeg : 4≤(cutNbrs G x∩A).card := by
    have hs := card_sdiff_add_card_inter E (cutNbrs G x)
    have hM : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
    have he := card_erase_of_mem hM
    have hi : (E∩cutNbrs G x).card≤(cutNbrs G x∩A).card := card_le_card
      (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).2,hES (mem_inter.mp h).1⟩)
    omega
  have hxD : x∈D := mem_filter.mpr ⟨hx,by omega⟩
  have hRes := (t33n_strong_support_consumes_ranks G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB
    hl hx hy hL hxBranch (by change 3≤(D.erase x).card; rw [card_erase_of_mem hxD]; omega)).1
  obtain ⟨b₄,hb₄,b₅,hb₅,h₄,h₅,hw₄,hw₅⟩ := t33n_nonedge_caps_saturated G A B E hF (by omega)
    hDis hES (fun _ hv=>(mem_filter.mp hv).2) hCleanB hBM
    (fun b hb=>hMin b (highSide_mem.mp hb).1) (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
    (hN heSix) (fun b hb hbτ=>hRes b (mem_filter.mp hb).1 hbτ)
  obtain ⟨hb₄B,hb₄Row⟩ := mem_filter.mp hb₄
  obtain ⟨hb₅B,hb₅Row⟩ := mem_filter.mp hb₅
  obtain ⟨d,hd,hbd,hSub₄⟩ := t33n_saturated_row_mate G B hb₄Row (hBM b₄ hb₄B)
    (by omega) (by rw [h₄,hw₄])
  have hMate₅ := t33n_saturated_row_mate G B hb₅Row (hBM b₅ hb₅B)
    (by omega) (by rw [h₅,hw₅])
  have hdNe := t33n_saturated_distinct_mates G B hb₄B hb₅B hd (by omega) hBM hbd hSub₄ hMate₅
  obtain ⟨e,he,hbe,_⟩ := hMate₅
  have hb₄X := hExtend hb₄B (card_pos.mpr ⟨d,mem_inter.mpr ⟨mem_cutNbrs.mpr hbd,hd⟩⟩)
  have hb₅X := hExtend hb₅B (card_pos.mpr ⟨e,mem_inter.mpr ⟨mem_cutNbrs.mpr hbe,he⟩⟩)
  have hdX := hExtend hd (card_pos.mpr ⟨b₄,mem_inter.mpr ⟨mem_cutNbrs.mpr hbd.symm,hb₄B⟩⟩)
  have hdLow := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hCleanA hd hb₄B hbd.symm hl
  have hdXno : ¬G.Adj d x := fun hdx=>
    t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
      hd hb₄B hdx hbd.symm (fun a ha _=>hCleanA a ha)
  have hMateBound := t33n_matched_triangle_bound_without_support G A B H hAB hl hZ hCover
    hd hb₄B hbd.symm hdLow hdXno (hBM d hd) hb₄Row hDis
  have hDel := t33n_edge_erase_charge G A hx
  change _≤J.card at hDel
  have hDto22 : triangleCount G d≤22 := by omega
  let Y := insert b₄ (insert b₅ (insert d X))
  have hY : Y⊆H := insert_subset (highSide_mem.mp hb₄B).1
      (insert_subset (highSide_mem.mp hb₅B).1 (insert_subset (highSide_mem.mp hd).1 hXsub))
  have hYR : ∀ v∈Y, triangleCount G v≤22 := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · omega
    rcases mem_insert.mp hv with rfl|hv
    · omega
    rcases mem_insert.mp hv with rfl|hv
    · exact hDto22
    · exact hSmall 22 (by omega) (by omega) v hv
  have h54 : b₄≠b₅ := fun h=>by rw [h] at h₄; omega
  have hYc : Y.card=X.card+3 := by
    change (insert b₄ (insert b₅ (insert d X))).card=X.card+3
    have h1 : b₄∉insert b₅ (insert d X) := by simp [h54,hdNe.1.symm,hb₄X]
    have h2 : b₅∉insert d X := by simp [hdNe.2.symm,hb₅X]
    rw [card_insert_of_notMem h1,card_insert_of_notMem h2,card_insert_of_notMem hdX]
  have hCount := hSize 22 Y hY hYR
  have hI : (Icc 2 22 : Finset ℕ).card=21 := by decide
  omega

#print axioms t33lo_both_clean_small_side_at_least_four_edges
end Wowii384b.Kernel

