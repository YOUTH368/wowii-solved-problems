
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem t33lo_tri_restricted_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

private theorem t33lo_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem t33lo_restricted_common_inter (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  classical
  rw [inter_right_comm,t33lo_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,t33lo_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem t33lo_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
    (hSH : S⊆H) :
    adjacentPairFamily (highRestrictionGraph G H) S = adjacentPairFamily G S := by
  classical
  ext P
  unfold adjacentPairFamily
  constructor <;> intro hh
  · obtain ⟨hP,hC⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hP,fun x hx y hy hne => (hC hx hy hne).1⟩
  · obtain ⟨hP,hC⟩ := mem_filter.mp hh
    have hPH := (mem_powersetCard.mp hP).1.trans hSH
    exact mem_filter.mpr ⟨hP,fun x hx y hy hne=>⟨hC hx hy hne,hPH hx,hPH hy⟩⟩


private theorem t33lo_triangle_local_bound (G : SimpleGraph V) (A B : Finset V)
    (v : V) (hv : v ∈ A) (k : ℕ)
    (hDeg : (cutNbrs G v ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj v a → ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G v ≤ (adjacentPairFamily G B).card + k +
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
  rw [t33lo_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right)] at hGeom
  have hEdge : adjacentPairFamily G (cutNbrs J v ∩ B) ⊆ adjacentPairFamily G B := by
    intro P hP
    obtain ⟨hP0,hPC⟩ := mem_filter.mp hP
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hP0
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans inter_subset_right,hCard⟩,hPC⟩
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right
    (hGeom.trans (Nat.add_le_add_right (card_le_card hEdge) k)) _)

private theorem t33lo_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
    {l z w : V} (hl : l ∈ lowTwo G) (hZ : cutNbrs G z = {w})
    (hCover : ∀ a, a ∈ H ∨ a = l ∨ a = z) (v : V) (k : ℕ)
    (hW : l ∈ cutNbrs G v → 1 ≤ k) :
    (∑ a ∈ (cutNbrs G v \ H), ((cutNbrs G a).card - 1)) ≤ k := by
  classical
  let S := cutNbrs G v \ H
  have hZ0 : (cutNbrs G z).card - 1 = 0 := by simp [hZ]
  have hL1 : (cutNbrs G l).card - 1 = 1 := by rw [mem_lowTwo.mp hl]
  by_cases hL : l ∈ S
  · have hSub : S.erase l ⊆ ({z} : Finset V) := by
      intro a ha
      have hh := mem_erase.mp ha
      obtain h | h | h := hCover a
      · exact False.elim ((mem_sdiff.mp hh.2).2 h)
      · exact False.elim (hh.1 h)
      · exact mem_singleton.mpr h
    have h0 : (∑ a ∈ S.erase l, ((cutNbrs G a).card - 1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      rw [mem_singleton.mp (hSub ha),hZ0]
    change (∑ a ∈ S, ((cutNbrs G a).card - 1)) ≤ k
    rw [←sum_erase_add _ _ hL,h0,hL1,Nat.zero_add]
    exact hW (mem_sdiff.mp hL).1
  · change (∑ a ∈ S, ((cutNbrs G a).card - 1)) ≤ k
    have h0 : (∑ a ∈ S, ((cutNbrs G a).card - 1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      obtain h | h | h := hCover a
      · exact False.elim ((mem_sdiff.mp ha).2 h)
      · exact False.elim (hL (h ▸ ha))
      · rw [h,hZ0]
    omega


theorem t33lo_both_clean_small_side_at_least_three_edges
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q, 3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q), 3≤((cutNbrs G b)\highSide G c (!q)).card) :
    3≤(adjacentPairFamily G (highSide G c (!q))).card := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let K := adjacentPairFamily G B
  let J := adjacentPairFamily G A
  let R := B.filter (fun b=>0<(cutNbrs G b∩B).card)
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  change 3≤K.card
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
  have hTA {a : V} (ha : a∈A\E) : triangleCount G a≤22 := by
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    have hBound := t33lo_triangle_local_bound G A B a ha 15 (hAE ha he) <|
      fun a' _ _=> (card_le_card (inter_subset_right :
        ((cutNbrs G a∩cutNbrs G a')∩B)⊆B)).trans_eq hBC
    rw [hAB] at hBound
    have hh := hLow a
    change triangleCount G a≤K.card+15+_ at hBound
    omega
  have hTB {b : V} (hb : b∈B\R) : triangleCount G b≤22 := by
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
  have hXrange : X.image (triangleCount G)⊆Icc 2 22 := by
    intro n h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨hMin v (hXsub hv),(mem_union.mp hv).elim hTA hTB⟩
  have hI : (Icc 2 22 : Finset ℕ).card=21 := by decide
  have hXI : (X.image (triangleCount G)).card=X.card := card_image_of_injOn (hInj.mono hXsub)
  have hXC := card_le_card hXrange
  rw [hXI,hI] at hXC
  have hE6 : E.card=6 := by omega
  have hN4 := hN hE6
  have hCaps := t33n_nonedge_caps G A B E hF (by omega) hDis hES
    (fun _ hv=>(mem_filter.mp hv).2) hCleanB hBM
    (fun b hb=>hMin b (highSide_mem.mp hb).1) (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
  rcases hCaps.1 with hbad|⟨b,hb,hbR,hbRank⟩
  · change N.card≤1 at hbad
    omega
  · have hbB : b∈B := (mem_filter.mp hb).1
    have hbR : b∈R := mem_filter.mpr ⟨hbB,hbR⟩
    have hbX : b∉X := by
      intro h
      rcases mem_union.mp h with h|h
      · exact disjoint_left.mp hDis (mem_sdiff.mp h).1 hbB
      · exact (mem_sdiff.mp h).2 hbR
    have hIn : triangleCount G b∈Icc 2 22 := mem_Icc.mpr
      ⟨hMin b (highSide_mem.mp hbB).1,by omega⟩
    have htX : triangleCount G b∉X.image (triangleCount G) := by
      intro h
      obtain ⟨v,hv,he⟩ := mem_image.mp h
      exact hbX (hInj (hXsub hv) (highSide_mem.mp hbB).1 he ▸ hv)
    have hRange : insert (triangleCount G b) (X.image (triangleCount G))⊆Icc 2 22 :=
      insert_subset hIn hXrange
    have ht := card_le_card hRange
    rw [card_insert_of_notMem htX,hXI,hI] at ht
    omega

#print axioms t33lo_both_clean_small_side_at_least_three_edges
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_nonedge_caps_saturated (G : SimpleGraph V) (A B E : Finset V)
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
      let W := fun b=>(((cutNbrs G b)\B).powersetCard 2).filter
        (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
      exact 4≤N.card → (∀ b∈F, triangleCount G b≤3 → (cutNbrs G b).card=3) →
        ∃ b₄∈F, ∃ b₅∈F, triangleCount G b₄=4 ∧ triangleCount G b₅=5 ∧
          (W b₄).card=2 ∧ (W b₅).card=1) := by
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
  have hRange : F.image (triangleCount G) ⊆ Icc 2 6 := by
    intro k hk
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    have h := hW6 hb
    exact mem_Icc.mpr ⟨hMin b (mem_filter.mp hb).1,by omega⟩
  have hInjF : Set.InjOn (triangleCount G) (↑F : Set V) :=
    hInj.mono (fun b hb => (mem_filter.mp hb).1)
  have hSum (C : ℕ → ℕ) (hC : ∀ b∈F, (W b).card≤C (triangleCount G b)) :
      N.card≤∑ k∈Icc 2 6,C k := by
    calc
      N.card ≤ (F.biUnion W).card := card_le_card hNSub
      _ ≤ ∑ b∈F,(W b).card := card_biUnion_le
      _ ≤ ∑ b∈F,C (triangleCount G b) := sum_le_sum hC
      _ = ∑ k∈F.image (triangleCount G),C k := (sum_image hInjF).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hRange (fun _ _ _=>Nat.zero_le _)
  intro hN hReserve
  change 4≤N.card at hN
  have hbnd (b : V) (hb : b∈F) : (W b).card ≤
      (if triangleCount G b≤3 then 3-triangleCount G b else min 3 (6-triangleCount G b)) := by
    by_cases h : triangleCount G b≤3
    · rw [if_pos h]
      have hh := hWFull b
      rw [hReserve b hb h] at hh
      have hn : (3:ℕ).choose 2=3 := by decide
      omega
    · rw [if_neg h]
      exact le_min (hW3 hb) (by have := hW6 hb; omega)
  have hExact (r k : ℕ) (hr : (r=4 ∧ k=2) ∨ (r=5 ∧ k=1)) :
      ∃ b∈F, triangleCount G b=r ∧ (W b).card=k := by
    by_contra! hNo
    let C : ℕ→ℕ := fun r' =>
      if r'=r then k-1 else if r'≤3 then 3-r' else min 3 (6-r')
    have hB (b : V) (hb : b∈F) : (W b).card≤C (triangleCount G b) := by
      have h := hbnd b hb
      by_cases he : triangleCount G b=r
      · have hh := hNo b hb he
        change (W b).card≤ (if triangleCount G b=r then k-1 else if triangleCount G b≤3 then 3-triangleCount G b else min 3 (6-triangleCount G b))
        rw [if_pos he]
        rw [he] at h
        rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          have hh' := hW6 hb <;> omega
      · simpa only [C,if_neg he] using h
    have hh := hSum C hB
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hFin : (∑ r'∈Icc 2 6,C r')=3 := by decide
      omega
    · have hFin : (∑ r'∈Icc 2 6,C r')=3 := by decide
      omega
  obtain ⟨b₄,hb₄,h₄,hw₄⟩ := hExact 4 2 (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨b₅,hb₅,h₅,hw₅⟩ := hExact 5 1 (Or.inr ⟨rfl,rfl⟩)
  exact ⟨b₄,hb₄,b₅,hb₅,h₄,h₅,hw₄,hw₅⟩

end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_saturated_row_mate (G : SimpleGraph V) (B : Finset V)
    {b : V} (hRow : ((cutNbrs G b)\B).card=3) (hMatch : (cutNbrs G b∩B).card≤1)
    (hRank : 4≤triangleCount G b)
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
    have hT := card_le_card (show I⊆M.powersetCard 2 from incidentPairImage_sub G b)
    change I.card≤_ at hT
    rw [show I.card=triangleCount G b from incidentPairImage_card G b,card_powersetCard] at hT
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

private theorem t33n_saturated_distinct_mates (G : SimpleGraph V) (B : Finset V)
    {b₄ b₅ d : V} (hb₄ : b₄∈B) (hb₅ : b₅∈B) (hd : d∈B)
    (hRank : triangleCount G b₄≠triangleCount G b₅)
    (hMatch : ∀ b∈B, (cutNbrs G b∩B).card≤1)
    (hMate₄ : G.Adj b₄ d) (hSub₄ : (cutNbrs G b₄)\B⊆cutNbrs G d)
    (hMate₅ : ∃ e∈B, G.Adj b₅ e ∧ (cutNbrs G b₅)\B⊆cutNbrs G e) :
    d≠b₄ ∧ d≠b₅ := by
  refine ⟨hMate₄.ne.symm,?_⟩
  intro he
  subst d
  obtain ⟨e,he,hadj,hSub₅⟩ := hMate₅
  have heq := card_le_one.mp (hMatch b₅ hb₅) e (mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,he⟩)
    b₄ (mem_inter.mpr ⟨mem_cutNbrs.mpr hMate₄.symm,hb₄⟩)
  subst e
  apply hRank
  apply triangleCount_eq_of_twins_on G (univ : Finset V)
  · intro r _ hr₄ hr₅
    by_cases hrB : r∈B
    · constructor
      · intro h
        exact (hr₅ (card_le_one.mp (hMatch b₄ hb₄) r
          (mem_inter.mpr ⟨mem_cutNbrs.mpr h,hrB⟩) b₅
          (mem_inter.mpr ⟨mem_cutNbrs.mpr hMate₄,hb₅⟩))).elim
      · intro h
        exact (hr₄ (card_le_one.mp (hMatch b₅ hb₅) r
          (mem_inter.mpr ⟨mem_cutNbrs.mpr h,hrB⟩) b₄
          (mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,hb₄⟩))).elim
    · exact ⟨fun h=>mem_cutNbrs.mp (hSub₄ (mem_sdiff.mpr ⟨mem_cutNbrs.mpr h,hrB⟩)),
        fun h=>mem_cutNbrs.mp (hSub₅ (mem_sdiff.mpr ⟨mem_cutNbrs.mpr h,hrB⟩))⟩
  · exact fun _ _ _ _=>subset_univ _

end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_edge_erase_charge (G : SimpleGraph V) (A : Finset V)
    {x : V} (hx : x∈A) :
    (adjacentPairFamily G (A.erase x)).card+(cutNbrs G x∩A).card≤
      (adjacentPairFamily G A).card := by
  classical
  let T := (cutNbrs G x∩A).image (fun v=>({x,v}:Finset V))
  have hTC : T.card=(cutNbrs G x∩A).card := by
    apply card_image_of_injOn
    intro u hu v _ he
    change ({x,u}:Finset V)={x,v} at he
    have h : u∈({x,v}:Finset V) := by rw [←he]; simp
    rcases mem_insert.mp h with h|h
    · exact ((mem_cutNbrs.mp (mem_inter.mp hu).1).ne h.symm).elim
    · exact mem_singleton.mp h
  have hTS : T⊆adjacentPairFamily G A := by
    intro P hP
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hP
    obtain ⟨hrN,hrA⟩ := mem_inter.mp hr
    exact (odd_mem_edgePairs G A _).mpr ⟨x,r,hx,hrA,mem_cutNbrs.mp hrN,rfl⟩
  have hDis : Disjoint (adjacentPairFamily G (A.erase x)) T := by
    apply Finset.disjoint_left.mpr
    intro P hp hP
    obtain ⟨r,_,rfl⟩ := mem_image.mp hP
    exact (mem_erase.mp ((mem_powersetCard.mp (mem_filter.mp hp).1).1
      (mem_insert_self x {r}))).1 rfl
  have hAll : adjacentPairFamily G (A.erase x) ∪ T ⊆ adjacentPairFamily G A := by
    intro P hP
    rcases mem_union.mp hP with hP|hP
    · obtain ⟨u,v,hu,hv,huv,rfl⟩ := (odd_mem_edgePairs G (A.erase x) _).mp hP
      exact (odd_mem_edgePairs G A _).mpr ⟨u,v,mem_of_mem_erase hu,mem_of_mem_erase hv,huv,rfl⟩
    · exact hTS hP
  have hh := card_le_card hAll
  rwa [card_union_of_disjoint hDis,hTC] at hh

private theorem t33n_matched_triangle_bound_without_support (G : SimpleGraph V)
    (A B H : Finset V) (hAB : A∪B=H)
    {l z w x b d : V}
    (hl : l∈lowTwo G) (hZ : cutNbrs G z={w}) (hCover : ∀ a, a∈H ∨ a=l ∨ a=z)
    (hd : d∈B) (hb : b∈B) (hdb : G.Adj d b)
    (hNoL : ¬G.Adj d l) (hNoX : ¬G.Adj d x)
    (hBMatch : (cutNbrs G d∩B).card≤1) (hRow : ((cutNbrs G b)\B).card=3)
    (hDis : Disjoint A B) :
    triangleCount G d≤(adjacentPairFamily G (A.erase x)).card+3 := by
  classical
  have hBound := t33lo_triangle_local_bound G B (A.erase x) d hd 3 hBMatch (fun v hv hadj=>by
    have he := card_le_one.mp hBMatch v (mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,hv⟩)
      b (mem_inter.mpr ⟨mem_cutNbrs.mpr hdb,hb⟩)
    subst v
    have hS : (cutNbrs G d∩cutNbrs G b)∩A.erase x⊆(cutNbrs G b)\B := by
      intro r hr
      obtain ⟨hN,hA⟩ := mem_inter.mp hr
      exact mem_sdiff.mpr ⟨(mem_inter.mp hN).2,
        fun h=>disjoint_left.mp hDis (mem_of_mem_erase hA) h⟩
    exact (card_le_card hS).trans_eq hRow)
  have hSet : cutNbrs G d\(B∪A.erase x)=cutNbrs G d\H := by
    ext a
    constructor
    · intro ha
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,?_⟩
      intro haH
      have hN := mem_cutNbrs.mp (mem_sdiff.mp ha).1
      have hOut := (mem_sdiff.mp ha).2
      have haa := mem_union.mp (hAB.symm ▸ haH)
      rcases haa with hA|hB
      · exact hOut (mem_union_right _ (mem_erase.mpr ⟨fun he=>hNoX (he ▸ hN),hA⟩))
      · exact hOut (mem_union_left _ hB)
    · intro ha
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,?_⟩
      intro h
      apply (mem_sdiff.mp ha).2
      rw [←hAB]
      exact (mem_union.mp h).elim (mem_union_right _) (fun hm=>mem_union_left _ (mem_of_mem_erase hm))
  rw [hSet] at hBound
  have hLow0 := t33lo_triangle_low_sum_bound G H hl hZ hCover d 0
      (fun h=>False.elim (hNoL (mem_cutNbrs.mp h)))
  omega

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_nonedge_caps_saturated_partition (G : SimpleGraph V) (A B E : Finset V)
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
      let W := fun b=>(((cutNbrs G b)\B).powersetCard 2).filter
        (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
      exact 4≤N.card → (∀ b∈F, triangleCount G b≤3 → (cutNbrs G b).card=3) →
        (∀ b∈F,W b⊆N) ∧ (∀ b∈F,∀ d∈F,b≠d → Disjoint (W b) (W d))) := by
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
  have hRange : F.image (triangleCount G) ⊆ Icc 2 6 := by
    intro k hk
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    have h := hW6 hb
    exact mem_Icc.mpr ⟨hMin b (mem_filter.mp hb).1,by omega⟩
  have hInjF : Set.InjOn (triangleCount G) (↑F : Set V) :=
    hInj.mono (fun b hb => (mem_filter.mp hb).1)
  have hSum (C : ℕ → ℕ) (hC : ∀ b∈F, (W b).card≤C (triangleCount G b)) :
      N.card≤∑ k∈Icc 2 6,C k := by
    calc
      N.card ≤ (F.biUnion W).card := card_le_card hNSub
      _ ≤ ∑ b∈F,(W b).card := card_biUnion_le
      _ ≤ ∑ b∈F,C (triangleCount G b) := sum_le_sum hC
      _ = ∑ k∈F.image (triangleCount G),C k := (sum_image hInjF).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hRange (fun _ _ _=>Nat.zero_le _)
  intro hN hReserve
  change 4≤N.card at hN
  have hbnd (b : V) (hb : b∈F) : (W b).card ≤
      (if triangleCount G b≤3 then 3-triangleCount G b else min 3 (6-triangleCount G b)) := by
    by_cases h : triangleCount G b≤3
    · rw [if_pos h]
      have hh := hWFull b
      rw [hReserve b hb h] at hh
      have hn : (3:ℕ).choose 2=3 := by decide
      omega
    · rw [if_neg h]
      exact le_min (hW3 hb) (by have := hW6 hb; omega)
  let C : ℕ→ℕ := fun r=>if r≤3 then 3-r else min 3 (6-r)
  have hSum4 : (∑ b∈F,(W b).card)≤4 := by
    calc
      _ ≤ ∑ b∈F,C (triangleCount G b) := sum_le_sum hbnd
      _ = ∑ r∈F.image (triangleCount G),C r := (sum_image hInjF).symm
      _ ≤ ∑ r∈Icc 2 6,C r := sum_le_sum_of_subset_of_nonneg hRange (fun _ _ _=>Nat.zero_le _)
      _ = 4 := by decide
  have hEq : N=F.biUnion W := eq_of_subset_of_card_le hNSub
    (le_trans (card_biUnion_le.trans hSum4) hN)
  refine ⟨?_,?_⟩
  · intro b hb T hT
    change T∈N
    rw [hEq]
    exact mem_biUnion.mpr ⟨b,hb,hT⟩
  · intro b hb d hd hbd
    apply Finset.disjoint_left.mpr
    intro T hTb hTd
    change T∈W b at hTb
    change T∈W d at hTd
    change b∈F at hb
    change d∈F at hd
    let W' : V→Finset (Finset V) := fun r=>if r=b then (W r).erase T else W r
    have hWS : F.biUnion W⊆F.biUnion W' := by
      intro P hP
      obtain ⟨r,hr,hPr⟩ := mem_biUnion.mp hP
      by_cases hrEq : r=b
      · subst r
        by_cases hp : P=T
        · subst P
          exact mem_biUnion.mpr ⟨d,hd,by simpa only [W',if_neg hbd.symm] using hTd⟩
        · exact mem_biUnion.mpr ⟨b,hb,by simpa [W',hp] using hPr⟩
      · exact mem_biUnion.mpr ⟨r,hr,by simpa [W',hrEq] using hPr⟩
    have hSum' : (∑ r∈F.erase b,(W' r).card)=(∑ r∈F.erase b,(W r).card) := by
      apply sum_congr rfl
      intro r hr
      simp [W',(mem_erase.mp hr).1]
    have hCC := (card_le_card (hNSub.trans hWS)).trans card_biUnion_le
    rw [←sum_erase_add _ _ hb,hSum',show W' b=(W b).erase T by simp [W'],
      card_erase_of_mem hTb] at hCC
    rw [←sum_erase_add _ _ hb] at hSum4
    have hTp := card_pos.mpr (show (W b).Nonempty from ⟨T,hTb⟩)
    omega

end Wowii384b.Kernel
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem t33n_strong_support_exact_rows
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
     (D.erase x).card=4 → x∈D → ∀ r∈Icc (2:ℕ) 3, ∃ b∈highSide G c (!q),
       (cutNbrs G b∩highSide G c (!q))=∅ ∧ (cutNbrs G b).card=3 ∧
       triangleCount G b=r ∧ cutNbrs G b⊆D) := by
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
  intro hDE hxD r hr
  have hWeq : D.erase x=W := eq_of_subset_of_card_le hS (by omega)
  rw [←hFull] at hr
  obtain ⟨w,hw,hEq⟩ := mem_image.mp hr
  refine ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2.2.1,(mem_filter.mp hw).2.2.2,hEq,?_⟩
  intro r hr
  by_cases hrx : r=x
  · exact hrx.symm ▸ hxD
  · have hrW : r∈W := mem_biUnion.mpr ⟨w,hw,mem_erase.mpr ⟨hrx,hr⟩⟩
    exact mem_of_mem_erase (hWeq ▸ hrW)

end Wowii384b.Kernel
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem t33n_support_nonadjacent_block_rank_two
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card)
    {l x y : V} (hl : l ∈ lowTwo G)
    (hx : x ∈ highSide G c q) (hy : y ∈ highSide G c (!q))
    (hL : cutNbrs G l = {x,y}) (hxBranch : 2 ≤ (cutNbrs G x ∩ highSide G c q).card)
    {u : V} (huA : u∈highSide G c q) (hux : u≠x) (hxu : ¬G.Adj x u)
    (huBranch : 2≤(cutNbrs G u∩highSide G c q).card) :
    ∃ b∈highSide G c (!q), (cutNbrs G b).card=3 ∧ triangleCount G b=2 ∧ G.Adj b x ∧ G.Adj b u := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAvB {v : V} (hv : v∈A) : v∉B := fun h=>disjoint_left.mp hDis hv h
  have hBC : B.card=15 := by
    have htAB := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at htAB
    change A.card=16 at hBig
    omega
  obtain ⟨_,hMin,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hBlock {u : V} (huA : u∈A) (hux : u≠x) (hxu : ¬G.Adj x u)
      (huBranch : 2≤(cutNbrs G u∩A).card) :
      ∃ b∈B, (cutNbrs G b).card=3 ∧ triangleCount G b=2 ∧ G.Adj b x ∧ G.Adj b u := by
    have hKeep {v w : V} (hnAdj : ¬G.Adj v w)
        (hvB : 2≤(cutNbrs G v∩A).card) :
        2≤(cutNbrs G v\(B∪{v,w})).card := by
      apply hvB.trans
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
        · exact hnAdj (mem_cutNbrs.mp hrN)
    obtain ⟨b,hb,hR,hbx,hbu⟩ := t33k_requires_blocker G B hF (by omega) hCleanB
      (hAvB hx) (hAvB huA) hux.symm (hKeep hxu hxBranch)
      (by simpa [pair_comm] using hKeep (fun h=>hxu h.symm) huBranch)
    have hd := t33n_blocker_support_degree_three G hF ht c hMax q hBig hCleanA hl hx hy hL hb hbx hR
    have hUpper : triangleCount G b≤2 := by
      have hS := incidentPairImage_sub G b
      have hM : {x,u} ∈ (cutNbrs G b).powersetCard 2 := by
        apply mem_powersetCard.mpr
        exact ⟨insert_subset (mem_cutNbrs.mpr hbx) (singleton_subset_iff.mpr (mem_cutNbrs.mpr hbu)),card_pair hux.symm⟩
      have hAbsent := nonadj_pair_not_incidentImage G b x u hxu hux.symm
      have hSub : incidentPairImage G b ⊆ ((cutNbrs G b).powersetCard 2).erase {x,u} :=
        fun P hP=>mem_erase.mpr ⟨fun e=>hAbsent (e ▸ hP),hS hP⟩
      have hC := card_le_card hSub
      rw [incidentPairImage_card,card_erase_of_mem hM,card_powersetCard,hd] at hC
      exact hC
    exact ⟨b,hb,hd,by have := hMin b (highSide_mem.mp hb).1; omega,hbx,hbu⟩
  exact hBlock huA hux hxu huBranch

end Wowii384b.Kernel

