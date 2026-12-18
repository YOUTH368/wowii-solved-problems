      have hDE : (D.erase x).card=4 := by rw [card_erase_of_mem hxD]; omega
      obtain ⟨b,_,hbDeg,hbRank,hbD⟩ :=
        (t33n_strong_support_consumes_ranks G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB
          hl hx hy hL hxBranch (by change 3≤(D.erase x).card; omega)).2 hDE hxD
      obtain ⟨T,hT,hTN⟩ : ∃ T∈(cutNbrs G b).powersetCard 2,
          T∉incidentPairImage G b := by
        by_contra! h
        have hS := card_le_card h
        rw [card_powersetCard,hbDeg,incidentPairImage_card,hbRank] at hS
        exact (by decide : ¬((3:ℕ).choose 2≤2)) hS
      obtain ⟨hTSub,hTc⟩ := mem_powersetCard.mp hT
      have hTD := hTSub.trans hbD
      have hTN' : T∈N := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hTD.trans hSub,hTc⟩,?_⟩
        intro hClique
        apply hTN
        obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hTc
        have hu := hTSub (mem_insert_self u {v})
        have hv := hTSub (mem_insert_of_mem (mem_singleton_self v))
        rw [odd_incidentPairImage_eq_edgePairs]
        exact (odd_mem_edgePairs G (cutNbrs G b) _).mpr
          ⟨u,v,hu,hv,hClique (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v)) huv,rfl⟩
      obtain ⟨v,hv⟩ := card_pos.mp (show 0<(E\D).card by omega)
      obtain ⟨hvE,hvD⟩ := mem_sdiff.mp hv
      have hvDeg : (cutNbrs G v∩A).card≤2 := by
        by_contra! he
        exact hvD (mem_filter.mpr ⟨filter_subset _ _ hvE,he⟩)
      let Q : Finset (Finset V) := ((E\cutNbrs G v).erase v).image (fun u=>{v,u})
      have hQCard : Q.card=((E\cutNbrs G v).erase v).card := by
        apply card_image_of_injOn
        intro i hi j _ hEq
        change ({v,i}:Finset V)={v,j} at hEq
        have hm : i∈({v,j}:Finset V) := by rw [←hEq]; simp
        rcases mem_insert.mp hm with h|h
        · exact ((mem_erase.mp hi).1 h).elim
        · exact mem_singleton.mp h
      have hQSub : Q⊆N.erase T := by
        intro P hP
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hP
        obtain ⟨huv,huE,huN⟩ := (show u≠v ∧ u∈E ∧ u∉cutNbrs G v from
          ⟨(mem_erase.mp hu).1,(mem_sdiff.mp (mem_erase.mp hu).2).1,
            (mem_sdiff.mp (mem_erase.mp hu).2).2⟩)
        refine mem_erase.mpr ⟨fun he=>hvD (hTD (he ▸ mem_insert_self v {u})),?_⟩
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hvE
          (singleton_subset_iff.mpr huE),card_pair huv.symm⟩,?_⟩
        intro h
        exact huN (mem_cutNbrs.mpr (h (mem_insert_self v {u})
          (mem_insert_of_mem (mem_singleton_self u)) huv.symm))
      have hQQ := card_le_card hQSub
      rw [hQCard,card_erase_of_mem hTN'] at hQQ
      have hLo := hMissingDegree hvE
      omega
  · have hR := hReserve (by omega) (by omega)
    have hm := hMissing 2 3 (by omega) (by omega)
    have hC : (2:ℕ).choose 2=1 := by decide
    omega

  · have hMiss := hMissing 3 3 (by omega) (by omega)
    have hC : (3:ℕ).choose 2=3 := by decide
    omega
  · by_contra! hNone
    have hd := hD5 he (by omega)
    have hxD : x∈D := mem_filter.mpr ⟨hx,by have := hMissingDegree hxE; omega⟩
    have hDE : (D.erase x).card=4 := by rw [card_erase_of_mem hxD]; omega
    obtain ⟨b,_,hbDeg,hbRank,hbD⟩ :=
      (t33n_strong_support_consumes_ranks G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB
        hl hx hy hL hxBranch (by change 3≤(D.erase x).card; omega)).2 hDE hxD
    have hN0 : N=∅ := card_eq_zero.mp (by omega)
    have hEs : (cutNbrs G b).powersetCard 2⊆incidentPairImage G b := by
      intro T hT
      obtain ⟨hS,hTC⟩ := mem_powersetCard.mp hT
      have hPC : T∈E.powersetCard 2 := mem_powersetCard.mpr ⟨hS.trans (hbD.trans hSub),hTC⟩
      have hC : G.IsClique (↑T : Set V) := by
        by_contra hc
        have hNm : T∈N := mem_filter.mpr ⟨hPC,hc⟩
        rw [hN0] at hNm
        exact notMem_empty _ hNm
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hTC
      rw [odd_incidentPairImage_eq_edgePairs]
      exact (odd_mem_edgePairs G (cutNbrs G b) _).mpr ⟨u,v,hS (mem_insert_self _ _),
        hS (mem_insert_of_mem (mem_singleton_self _)),
        hC (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) huv,rfl⟩
    have hCd := card_le_card hEs
    rw [card_powersetCard,hbDeg,incidentPairImage_card,hbRank] at hCd
    exact (by decide : ¬((3:ℕ).choose 2≤2)) hCd

#print axioms oddu_close_t33lo_both_clean_large_branching_card_and_missing_pairs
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

theorem oddu_both_clean_small_side_not_five_edges
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c) (q : Bool)
    (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q,3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q),3≤((cutNbrs G b)\highSide G c (!q)).card) :
    (adjacentPairFamily G (highSide G c (!q))).card≠5 := by
  classical
  intro hK
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let D := A.filter (fun a=>3≤(cutNbrs G a∩A).card)
  let K := adjacentPairFamily G B
  let J := adjacentPairFamily G A
  let M := B.filter (fun a=>0<(cutNbrs G a∩B).card)
  change K.card=5 at hK
  have hAC : A.card=16 := hBig
  have hBC : B.card=15 := by
    have h := highSide_card_add G c q
    change A.card+B.card=H.card at h
    change H.card=31 at hh
    omega
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAB : A∪B=H := highSides_union G c q
  have hBA : B∪A=H := by rw [union_comm,hAB]
  have hBudget := oddu_close_oddu_both_clean_split_support_matching_budget G hF hc hShape hn ht hh
    c hMax q hBig hCleanA hCleanB
  have hE6 : E.card≤6 := by
    have h := hBudget.2.1
    change 2*K.card+E.card≤16 at h
    omega
  obtain ⟨l,x,y,hLow,hx,hy,hL,hx2,hxBal,hxB⟩ := hBudget.2.2
  change 2≤(cutNbrs G x∩A).card at hx2
  change (cutNbrs G x∩A).card+1≤(cutNbrs G x∩B).card at hxBal
  change 2*K.card+(cutNbrs G x∩B).card≤15 at hxB
  have hxA4 : (cutNbrs G x∩A).card≤4 := by omega
  have hxE : x∈E := mem_filter.mpr ⟨hx,hx2⟩
  let A' := A.erase x
  let J' := adjacentPairFamily G A'
  have hDel : J'.card+(cutNbrs G x∩A).card=J.card := oddu_charge_edges_erase G A hx
  have hAS : E⊆A := filter_subset _ _
  have hOuter {a : V} (ha : a∈A) (haE : a∉E) : (cutNbrs G a∩A).card≤1 := by
    by_contra! h
    exact haE (mem_filter.mpr ⟨ha,h⟩)
  have hCharge := adjacentPairFamily_card_le_charged_edges G A E (A\E)
      (fun v hv hve=>hOuter hv hve) (fun v hv hve _=>mem_sdiff.mpr ⟨hv,hve⟩)
  change J.card≤(A\E).card+(adjacentPairFamily G E).card at hCharge
  have hCountE := card_sdiff_add_card_eq_card hAS
  have hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1 :=
    fun b hb=>t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,hw,_,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hl : l∈lowTwo G := by simp [hLow]
  have hCover (a : V) : a∈H ∨ a=l ∨ a=z := by
    rcases hCover0 a with ha|ha|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl (by simpa [hLow] using ha))
    · exact Or.inr (Or.inr ha)
  have hLowB (v : V) : (∑ a∈cutNbrs G v\H,((cutNbrs G a).card-1))≤1 :=
    t33lo_triangle_low_sum_bound G H hl hZ hCover v 1 (fun _=>le_rfl)
  have hNoX {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) : ¬G.Adj b x :=
    fun hbx=>t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
      hb hd hbx hbd (fun a ha _=>hCleanA a ha)
  have hNoL {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) : ¬G.Adj b l :=
    t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hCleanA hb hd hbd hl
  have hEqSet {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) :
      cutNbrs G b\(B∪A')=cutNbrs G b\H := by
    ext v
    constructor
    · intro h
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,?_⟩
      intro hv
      rw [←hAB] at hv
      have hN := mem_cutNbrs.mp (mem_sdiff.mp h).1
      have hOut := (mem_sdiff.mp h).2
      rcases mem_union.mp hv with hA|hB
      · exact hOut (mem_union_right _ (mem_erase.mpr ⟨fun he=>hNoX hb hd hbd (he ▸ hN),hA⟩))
      · exact hOut (mem_union_left _ hB)
    · intro h
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,?_⟩
      intro he
      apply (mem_sdiff.mp h).2
      rw [←hAB]
      exact (mem_union.mp he).elim (mem_union_right _) (fun h=>mem_union_left _ (mem_of_mem_erase h))
  have hMB : M⊆B := filter_subset _ _
  have hMate : ∀ b∈M,∃ d∈M,G.Adj b d := by
    intro b hb
    obtain ⟨d,hd⟩ := card_pos.mp (mem_filter.mp hb).2
    obtain ⟨hdN,hdB⟩ := mem_inter.mp hd
    have hbd := mem_cutNbrs.mp hdN
    exact ⟨d,mem_filter.mpr ⟨hdB,card_pos.mpr ⟨b,mem_inter.mpr
      ⟨mem_cutNbrs.mpr hbd.symm,hMB hb⟩⟩⟩,hbd⟩
  have hRankM {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) :
      triangleCount G b≤J'.card+((cutNbrs G b∩cutNbrs G d)∩A').card := by
    let n := ((cutNbrs G b∩cutNbrs G d)∩A').card
    have hExact := t33lo_triangle_exact_opposite G B A' b hb n (hBM b hb) (fun v hv hAdj=>by
      have he := card_le_one.mp (hBM b hb) v (mem_inter.mpr ⟨mem_cutNbrs.mpr hAdj,hv⟩)
        d (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd,hd⟩)
      subst v
      exact le_rfl)
    rw [hEqSet hb hd hbd] at hExact
    have h0 := t33lo_triangle_low_sum_bound G H hl hZ hCover b 0
      (fun h=>False.elim (hNoL hb hd hbd (mem_cutNbrs.mp h)))
    have he := card_le_card (oddu_pairs_mono G (inter_subset_right : cutNbrs G b∩A'⊆A'))
    change _≤J'.card at he
    omega
  have hAU {a : V} (ha : a∈A\E) : triangleCount G a≤21 := by
    obtain ⟨haA,haE⟩ := mem_sdiff.mp ha
    have hh := t33lo_triangle_local_bound G A B a haA 15 (hOuter haA haE) (fun v _ _=>
      (card_le_card (inter_subset_right : ((cutNbrs G a∩cutNbrs G v)∩B)⊆B)).trans_eq hBC)
    rw [hAB] at hh
    change triangleCount G a≤K.card+15+_ at hh
    have hl := hLowB a
    omega
  have hBU {b : V} (hb : b∈B\M) : triangleCount G b≤J.card+1 := by
    obtain ⟨hbB,hbM⟩ := mem_sdiff.mp hb
    have he : (cutNbrs G b∩B).card=0 := by
      by_contra! h
      exact hbM (mem_filter.mpr ⟨hbB,by omega⟩)
    have h := t33lo_triangle_local_bound G B A b hbB 0 (hBM b hbB)
      (fun v hv he'=>by
        have hp := card_pos.mpr (show (cutNbrs G b∩B).Nonempty from ⟨v,mem_inter.mpr ⟨mem_cutNbrs.mpr he',hv⟩⟩)
        omega)
    rw [hBA] at h
    change triangleCount G b≤J.card+0+_ at h
    have hl := hLowB b
    omega
  have hOut (n : ℕ) (h₁ : 21<n) (h₂ : J.card+1<n) :
      ∀ v∈H, v∉E → v∉M → triangleCount G v<n := by
    intro v hv he hm
    rw [←hAB] at hv
    rcases mem_union.mp hv with hA|hB
    · exact (hAU (mem_sdiff.mpr ⟨hA,he⟩)).trans_lt h₁
    · exact (hBU (mem_sdiff.mpr ⟨hB,hm⟩)).trans_lt h₂
  have hxNear : E.card≤(cutNbrs G x∩A).card+2 := by
    have hMiss := oddu_close_t33lo_both_clean_split_support_misses_at_most_one_branching
      G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB hl hx hy hL hx2
    have hMiss' : ((E\cutNbrs G x).erase x).card≤1 := by
      apply (card_le_card (t:=A.filter (fun u=>u≠x ∧ ¬G.Adj x u ∧ 2≤(cutNbrs G u∩A).card)) ?_).trans hMiss
      intro u hu
      obtain ⟨hux,hud⟩ := mem_erase.mp hu
      obtain ⟨huE,huN⟩ := mem_sdiff.mp hud
      obtain ⟨huA,huD⟩ := mem_filter.mp huE
      exact mem_filter.mpr ⟨huA,hux,fun h=>huN (mem_cutNbrs.mpr h),huD⟩
    have hxS : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
    have h := card_sdiff_add_card_inter E (cutNbrs G x)
    have he := card_erase_of_mem hxS
    have hI : (E∩cutNbrs G x).card≤(cutNbrs G x∩A).card := by
      rw [inter_comm E]
      exact card_le_card (inter_subset_inter Subset.rfl hAS)
    omega
  let P := A.filter (fun a=>((cutNbrs G a)\A).card=3 ∧ ∃ b∈M,G.Adj a b)
  have hPA {a : V} (ha : a∈P) : a∈A := (mem_filter.mp ha).1
  have hP3 {a : V} (ha : a∈P) : ((cutNbrs G a)\A).card=3 := (mem_filter.mp ha).2.1
  have hPx : x∉P := by
    intro h
    obtain ⟨b,hb,hxb⟩ := (mem_filter.mp h).2.2
    obtain ⟨d,hd,hbd⟩ := hMate b hb
    exact hNoX (hMB hb) (hMB hd) hbd hxb.symm
  have hPDeg {a : V} (ha : a∈P) : (cutNbrs G a∩A).card≤3 := by
    have haA := hPA ha
    have haS : (crossNbrs G c a).card≤3 := by
      refine (card_le_card (t := cutNbrs G a\A) ?_).trans_eq (hP3 ha)
      intro u hu
      obtain ⟨huN,huC⟩ := mem_crossNbrs.mp hu
      exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr huN,fun h=>huC
        ((highSide_mem.mp haA).2.trans (highSide_mem.mp h).2.symm)⟩
    have haSt := maximal_cut_stable G c hMax a
    have haPart := card_sdiff_add_card_inter (cutNbrs G a) A
    have haRow := hP3 ha
    omega
  have hPOuter {a : V} (ha : a∈P\E) : triangleCount G a≤4 := by
    obtain ⟨haP,haE⟩ := mem_sdiff.mp ha
    have haA := hPA haP
    have hNo : ¬G.Adj a l := by
      intro h
      have hm := mem_cutNbrs.mpr h.symm
      rw [hL] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with h|h
      · exact haE (h.symm ▸ hxE)
      · exact Finset.disjoint_left.mp hDis haA (h.symm ▸ hy)
    exact oddu_outer_blocker_rank_four G A B H hAB a haA (hOuter haA haE) (hP3 haP).le
      hDis hBM hl hZ hCover hNo
  have hPBound (r : ℕ) (hr : ∀ a∈P\E,r≤triangleCount G a) :
      P.card≤E.card-1+(Icc r 4 : Finset ℕ).card := by
    have hS : P∩E⊆E.erase x := by
      intro a ha
      exact mem_erase.mpr ⟨fun h=>hPx (h ▸ (mem_inter.mp ha).1),(mem_inter.mp ha).2⟩
    have hI := card_le_card hS
    rw [card_erase_of_mem hxE] at hI
    have hR : (P\E).image (triangleCount G)⊆Icc r 4 := by
      intro n hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨hr _ ha,hPOuter ha⟩
    have hC := card_le_card hR
    rw [card_image_of_injOn (hInj.mono (fun a h=>(highSide_mem.mp (hPA (mem_sdiff.mp h).1)).1))] at hC
    have hSum := card_sdiff_add_card_inter P E
    omega
  have hPH {a : V} (ha : a∈P) : a∈H := (highSide_mem.mp (hPA ha)).1
  have hPMin : ∀ a∈P\E,2≤triangleCount G a := fun a ha=>hMin a (hPH (mem_sdiff.mp ha).1)
  have hP3min {p : V} (hp : p∈B) (hp2 : triangleCount G p=2) :
      ∀ a∈P\E,3≤triangleCount G a := by
    intro a ha
    have hτ := hPMin a ha
    by_contra! h
    have he := hInj (hPH (mem_sdiff.mp ha).1) (highSide_mem.mp hp).1 (by omega)
    exact Finset.disjoint_left.mp hDis (hPA (mem_sdiff.mp ha).1) (he.symm ▸ hp)
  have hSize : A.card+1=((countSet G).card+1)/2 := by omega
  have hChoose (r : ℕ) (h₁ : 21<r) (h₂ : J.card+1<r) :
      (M.filter (fun b=>r≤triangleCount G b)).card + E.card+(r-2)≥31 :=
    oddu_high_count_lower r (triangleCount G) H E M hh hMin hInj (hOut r h₁ h₂)
  have hGroup (i j : V) (hi : i∈M) (hj : j∈M) (hij : G.Adj i j)
      (r s : ℕ) (hr : r≤triangleCount G i) (hs : J'.card+s≤r) :
      ∀ a∈({i,j}:Finset V),s≤(cutNbrs G a∩A').card := by
    have hT := hRankM (hMB hi) (hMB hj) hij
    have hC₁ : ((cutNbrs G i∩cutNbrs G j)∩A').card≤(cutNbrs G i∩A').card :=
      card_le_card (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩)
    have hC₂ : ((cutNbrs G i∩cutNbrs G j)∩A').card≤(cutNbrs G j∩A').card :=
      card_le_card (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).2,(mem_inter.mp h).2⟩)
    intro a ha
    rcases mem_insert.mp ha with he|he
    · subst a; omega
    · have he := mem_singleton.mp he
      subst a; omega
  have hA' : A'.card=15 := by
    change (A.erase x).card=15
    rw [card_erase_of_mem hx,hAC]
  have hCommon {b d : V} {s t : ℕ} (hs : s≤(cutNbrs G b∩A').card)
      (ht : t≤(cutNbrs G d∩A').card) (hst : 16≤s+t) :
      ∃ v∈A,G.Adj b v ∧ G.Adj d v := by
    by_contra! hn
    have hD : Disjoint (cutNbrs G b∩A') (cutNbrs G d∩A') := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      exact hn v (mem_of_mem_erase (mem_inter.mp hv).2) (mem_cutNbrs.mp (mem_inter.mp hv).1)
        (mem_cutNbrs.mp (mem_inter.mp hv').1)
    have hC := card_le_card (show (cutNbrs G b∩A')∪(cutNbrs G d∩A')⊆A'
      from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint hD,hA'] at hC
    omega
  have hForce (r1 r2 r3 s1 s2 s3 : ℕ)
      (hR1 : 1≤(M.filter (fun b=>r1≤triangleCount G b)).card)
      (hR2 : 3≤(M.filter (fun b=>r2≤triangleCount G b)).card)
      (hR3 : 5≤(M.filter (fun b=>r3≤triangleCount G b)).card)
      (hs1 : J'.card+s1≤r1) (hs2 : J'.card+s2≤r2) (hs3 : s3=0 ∨ J'.card+s3≤r3) :
      ((16≤s1+s2 ∧ 16≤s1+s3 ∧ 16≤s2+s3) → 24≤3*P.card) ∧
      ((16≤s1+s2 ∧ 16≤s1+s3) → 16≤2*P.card) ∧
      (16≤s1+s2 → 8≤2*P.card) := by
    obtain ⟨b₁,hb₁,d₁,hd₁,b₂,hb₂,d₂,hd₂,b₃,hb₃,d₃,hd₃,had₁,had₂,had₃,hd12,hd13,hd23⟩ :=
      oddu_three_matched_pairs_of_thresholds G B M hMB hBM hMate
        _ _ _ (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) hR1 hR2 hR3
    let L : Finset V := {b₁,d₁}
    let R : Finset V := {b₂,d₂}
    let S : Finset V := {b₃,d₃}
    have hLM : L⊆M := insert_subset (mem_filter.mp hb₁).1 (singleton_subset_iff.mpr hd₁)
    have hRM : R⊆M := insert_subset (mem_filter.mp hb₂).1 (singleton_subset_iff.mpr hd₂)
    have hSM : S⊆M := insert_subset (mem_filter.mp hb₃).1 (singleton_subset_iff.mpr hd₃)
    have hL : L.card=2 := card_pair had₁.ne
    have hR : R.card=2 := card_pair had₂.ne
    have hS : S.card=2 := card_pair had₃.ne
    have hCL := oddu_pair_closed G B M hMB hBM (mem_filter.mp hb₁).1 hd₁ had₁
    have hCR := oddu_pair_closed G B M hMB hBM (mem_filter.mp hb₂).1 hd₂ had₂
    have hRL := hGroup b₁ d₁ (mem_filter.mp hb₁).1 hd₁ had₁ r1 s1 (mem_filter.mp hb₁).2 hs1
    have hRR := hGroup b₂ d₂ (mem_filter.mp hb₂).1 hd₂ had₂ r2 s2 (mem_filter.mp hb₂).2 hs2
    have hRS : ∀ a∈S, s3≤(cutNbrs G a∩A').card := by
      rcases hs3 with h|h
      · intro a ha; omega
      · exact hGroup b₃ d₃ (mem_filter.mp hb₃).1 hd₃ had₃ r3 s3 (mem_filter.mp hb₃).2 h
    have hAdjLR : ∀ i∈L, ∀ j∈R, ¬G.Adj i j := by
      intro i hi j hj h
      exact Finset.disjoint_left.mp hd12 (hCL i hi j (hRM hj) h) hj
    have hAdjLS : ∀ i∈L, ∀ j∈S, ¬G.Adj i j := by
      intro i hi j hj h
      exact Finset.disjoint_left.mp hd13 (hCL i hi j (hSM hj) h) hj
    have hAdjRS : ∀ i∈R, ∀ j∈S, ¬G.Adj i j := by
      intro i hi j hj h
      exact Finset.disjoint_left.mp hd23 (hCR i hi j (hSM hj) h) hj
    have hh₁ (h : 16≤s1+s2) : ∀ i∈L,∀ j∈R,∃ v∈A,G.Adj i v ∧ G.Adj j v :=
      fun _ hi _ hj=>hCommon (hRL _ hi) (hRR _ hj) h
    have hh₂ (h : 16≤s1+s3) : ∀ i∈L,∀ j∈S,∃ v∈A,G.Adj i v ∧ G.Adj j v :=
      fun _ hi _ hj=>hCommon (hRL _ hi) (hRS _ hj) h
    have hh₃ (h : 16≤s2+s3) : ∀ i∈R,∀ j∈S,∃ v∈A,G.Adj i v ∧ G.Adj j v :=
      fun _ hi _ hj=>hCommon (hRR _ hi) (hRS _ hj) h
    refine ⟨?_,?_,?_⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact oddu_tripartite_demand_global G A B M hDis hMB hMate hF hSize hCleanA
        L R S hLM hRM hSM hL hR hS hd12 hd13 hd23 hAdjLR hAdjLS hAdjRS (hh₁ h₁) (hh₂ h₂) (hh₃ h₃)
    · rintro ⟨h₁,h₂⟩
      have h := oddu_bipartite_demand_global G A B M hDis hMB hMate hF hSize hCleanA L (R∪S)
        hLM (union_subset hRM hSM) (disjoint_union_right.mpr ⟨hd12,hd13⟩)
        (fun i hi j hj=>(mem_union.mp hj).elim (hAdjLR i hi j) (hAdjLS i hi j))
        (fun i hi j hj=>(mem_union.mp hj).elim (hh₁ h₁ i hi j) (hh₂ h₂ i hi j))
      rw [hL,card_union_of_disjoint hd23,hR,hS] at h
      exact h
    · intro h₁
      have h := oddu_bipartite_demand_global G A B M hDis hMB hMate hF hSize hCleanA
        L R hLM hRM hd12 hAdjLR (hh₁ h₁)
      rw [hL,hR] at h
      exact h
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  have hNP : (adjacentPairFamily G E).card+N.card=E.card.choose 2 :=
    (card_filter_add_card_filter_not _).trans (card_powersetCard _ _)
  have hEraw := oddu_close_t33lo_both_clean_large_branching_card_and_missing_pairs
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  by_cases hE4 : E.card≤4
  · have hJ18 : J.card≤18 := by
      have he : E.card=0 ∨ E.card=1 ∨ E.card=2 ∨ E.card=3 ∨ E.card=4 := by omega
      rcases he with h0|h1|h2|h3|h4
      all_goals (first | rw [h0] at hNP hCountE | rw [h1] at hNP hCountE | rw [h2] at hNP hCountE | rw [h3] at hNP hCountE | rw [h4] at hNP hCountE)
      · have hh : (0:ℕ).choose 2=0 := by decide
        omega
      · have hh : (1:ℕ).choose 2=0 := by decide
        omega
      · have hh : (2:ℕ).choose 2=1 := by decide
        omega
      · have hh : (3:ℕ).choose 2=3 := by decide
        omega
      · have hh : (4:ℕ).choose 2=6 := by decide
        omega
    have h1 := hChoose 28 (by decide) (by omega)
    have h2 := hChoose 26 (by decide) (by omega)
    have h3 := hChoose 24 (by decide) (by omega)
    have hF := (hForce 28 26 24 12 10 8 (by omega) (by omega) (by omega)
      (by omega) (by omega) (Or.inr (by omega))).1 (by decide)
    have hB := hPBound 2 hPMin
    rw [show (Icc 2 4 : Finset ℕ).card=3 by decide] at hB
    omega
  by_cases hE5 : E.card=5
  · have hN1 : 1≤N.card := hEraw.2.2.2.2.2 hE5
    have hJ20 : J.card≤20 := by
      rw [hE5,show (5:ℕ).choose 2=10 by decide] at hNP
      omega
    have h1 := hChoose 27 (by decide) (by omega)
    have h2 := hChoose 25 (by decide) (by omega)
    have h3 := hChoose 23 (by decide) (by omega)
    have hF := (hForce 27 25 23 10 8 6 (by omega) (by omega) (by omega)
      (by omega) (by omega) (Or.inr (by omega))).2.1 (by decide)
    have hB := hPBound 2 hPMin
    rw [show (Icc 2 4 : Finset ℕ).card=3 by decide] at hB
    omega
  have hE : E.card=6 := by omega
  have hx4 : (cutNbrs G x∩A).card=4 := by omega
  have hD4 : D.card≠4 := hEraw.2.2.1 hE
  have hD5 : D.card≤5 := (oddu_close_t33lo_both_clean_large_strong_vertices_le_five
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB).1
  by_cases hDSmall : D.card≤3
  · have hN6 : 6≤N.card := hEraw.2.2.2.1 hE hDSmall
    have hJ19 : J.card≤19 := by
      rw [hE,show (6:ℕ).choose 2=15 by decide] at hNP
      omega
    obtain ⟨r,hrE,hrx,hrN⟩ : ∃ r∈E,r≠x ∧ ¬G.Adj x r := by
      have hs := card_sdiff_add_card_inter E (cutNbrs G x)
      have hI : (E∩cutNbrs G x).card≤4 := by
        rw [inter_comm E]
        exact (card_le_card (inter_subset_inter Subset.rfl hAS)).trans hx4.le
      have hxIn : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
      have he := card_erase_of_mem hxIn
      obtain ⟨r,hr⟩ := card_pos.mp (show 0<((E\cutNbrs G x).erase x).card by omega)
      exact ⟨r,(mem_sdiff.mp (mem_erase.mp hr).2).1,(mem_erase.mp hr).1,
        fun h=>(mem_sdiff.mp (mem_erase.mp hr).2).2 (mem_cutNbrs.mpr h)⟩
    obtain ⟨p,hp,_,_,hp2,_,_,_⟩ := t33lo_nonadjacent_branch_has_unique_two_triangle_blocker
      G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB hLow hx hy hL (hAS hrE)
      hrx.symm hrN (mem_filter.mp hrE).2
    have h1 := hChoose 26 (by decide) (by omega)
    have h2 := hChoose 24 (by decide) (by omega)
    have h3 := hChoose 22 (by decide) (by omega)
    have hF := (hForce 26 24 22 11 9 7 (by omega) (by omega) (by omega)
      (by omega) (by omega) (Or.inr (by omega))).1 (by decide)
    have hB := hPBound 3 (hP3min hp hp2)
    rw [show (Icc 3 4 : Finset ℕ).card=2 by decide] at hB
    omega
  have hD : D.card=5 := by omega
  have hN4 : 4≤N.card := hEraw.2.1 hE
  have hJ21 : J.card≤21 := by
    rw [hE,show (6:ℕ).choose 2=15 by decide] at hNP
    omega
  have hxD : x∈D := mem_filter.mpr ⟨hx,by omega⟩
  have hRes := (t33n_strong_support_consumes_ranks G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB
    hl hx hy hL hx2 (by change 3≤(D.erase x).card; rw [card_erase_of_mem hxD]; omega)).1
  let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
  have hRes' : ∀ b∈F,triangleCount G b≤3 → (cutNbrs G b).card=3 :=
    fun b hb h=>hRes b (mem_filter.mp hb).1 h
  have hCaps := t33n_nonedge_caps G A B E hF (by omega) hDis hAS
    (fun _ hv=>(mem_filter.mp hv).2) hCleanB hBM
    (fun b hb=>hMin b (highSide_mem.mp hb).1) (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
  have hN : N.card=4 := le_antisymm (hCaps.2.2 hRes') hN4
  obtain ⟨b₄,hb₄,_,_,h₄,_,_,_⟩ := t33n_nonedge_caps_saturated G A B E hF (by omega)
    hDis hAS (fun _ hv=>(mem_filter.mp hv).2) hCleanB hBM
    (fun b hb=>hMin b (highSide_mem.mp hb).1) (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
    hN4 hRes'
  have hb₄B : b₄∈B := (mem_filter.mp hb₄).1
  obtain ⟨b₂,hb₂,b₃,hb₃,_,_,_,_,hb₂Rank,hb₃Rank⟩ :=
    (oddu_close_t33lo_both_clean_large_strong_vertices_le_five G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB).2 hD
  have hPSub : P⊆E := by
    intro a ha
    by_contra hN
    have ha4 := hPOuter (mem_sdiff.mpr ⟨ha,hN⟩)
    have ha2 := hMin a (hPH ha)
    have hCases : triangleCount G a=2 ∨ triangleCount G a=3 ∨ triangleCount G a=4 := by omega
    have hNotEq {b : V} (hb : b∈B) (h : triangleCount G a=triangleCount G b) : False :=
      Finset.disjoint_left.mp hDis (hPA ha) ((hInj (hPH ha) (highSide_mem.mp hb).1 h).symm ▸ hb)
    exact hCases.elim (fun h=>hNotEq hb₂ (h.trans hb₂Rank.symm))
      (fun h=>h.elim (fun h=>hNotEq hb₃ (h.trans hb₃Rank.symm)) (fun h=>hNotEq hb₄B (h.trans h₄.symm)))
  have hDE : D⊆E := by
    intro a ha
    obtain ⟨haA,haD⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haA,by omega⟩
  let U := E\D
  have hUC : U.card=1 := by
    have h := card_sdiff_add_card_eq_card hDE
    change U.card+D.card=E.card at h
    omega
  obtain ⟨u,hU⟩ := card_eq_one.mp hUC
  have hu : u∈E\D := by rw [←show U=E\D from rfl,hU]; simp
  have huE := (mem_sdiff.mp hu).1
  have huD := (mem_sdiff.mp hu).2
  have hDerase : E.erase u=D := by
    ext a
    constructor
    · intro ha
      obtain ⟨hne,haE⟩ := mem_erase.mp ha
      by_contra haD
      have h : a∈U := mem_sdiff.mpr ⟨haE,haD⟩
      rw [hU,mem_singleton] at h
      exact hne h
    · intro ha
      exact mem_erase.mpr ⟨fun h=>huD (h ▸ ha),hDE ha⟩
  have hu2 : (cutNbrs G u∩E).card≤2 := by
    have huA := hAS huE
    have hUp : (cutNbrs G u∩A).card≤2 := by
      by_contra! h
      exact huD (mem_filter.mpr ⟨huA,h⟩)
    exact (card_le_card (inter_subset_inter Subset.rfl hAS)).trans hUp
  have hED := oddu_charge_edges_erase G E huE
  rw [hDerase] at hED
  have hD9 : 9≤(adjacentPairFamily G D).card := by
    rw [hE,show (6:ℕ).choose 2=15 by decide] at hNP
    omega
  let Z := (D.powersetCard 2).filter (fun (a : Finset V)=>¬G.IsClique (↑a : Set V))
  have hZ1 : Z.card≤1 := by
    have h : (adjacentPairFamily G D).card+Z.card=D.card.choose 2 :=
      (card_filter_add_card_filter_not _).trans (card_powersetCard _ _)
    rw [hD,show (5:ℕ).choose 2=10 by decide] at h
    omega
  have hPCD : (P∩D).card≤2 := by
    have hSub : P∩D⊆Z.biUnion id := by
      intro a ha
      obtain ⟨haP,haD⟩ := mem_inter.mp ha
      have hnd : (D∩cutNbrs G a).card≤3 := by
        rw [inter_comm D]
        exact (card_le_card (inter_subset_inter Subset.rfl (hDE.trans hAS))).trans (hPDeg haP)
      have haOut : a∈D\cutNbrs G a := mem_sdiff.mpr ⟨haD,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
      have hs := card_sdiff_add_card_inter D (cutNbrs G a)
      have ht := card_erase_of_mem haOut
      obtain ⟨v,hv⟩ := card_pos.mp (show 0<((D\cutNbrs G a).erase a).card by omega)
      obtain ⟨hvne,hv'⟩ := mem_erase.mp hv
      obtain ⟨hvD,hvN⟩ := mem_sdiff.mp hv'
      refine mem_biUnion.mpr ⟨{a,v},mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset haD (singleton_subset_iff.mpr hvD),card_pair hvne.symm⟩,?_⟩,mem_insert_self _ _⟩
      intro h
      exact hvN (mem_cutNbrs.mpr (h (mem_insert_self a {v}) (mem_insert_of_mem (mem_singleton_self v)) hvne.symm))
    have hC := (card_le_card hSub).trans card_biUnion_le
    have hSum : (∑ P∈Z,(id P).card)=2*Z.card := by
      calc
        _ = ∑ P∈Z,2 := sum_congr rfl (fun P hp=>(mem_powersetCard.mp (mem_filter.mp hp).1).2)
        _ = _ := by simp [Nat.mul_comm]
    rw [hSum] at hC
    omega
  have hP3 : P.card≤3 := by
    have hs := card_sdiff_add_card_inter P D
    have hC : (P\D).card≤U.card := card_le_card (sdiff_subset_sdiff hPSub Subset.rfl)
    omega
  have h1 := hChoose 26 (by decide) (by omega)
  have h2 := hChoose 24 (by decide) (by omega)
  have hM10 : M.card=10 := by
    have h := oddu_card_match_endpoints G B hBM
    change M.card=2*K.card at h
    omega
  have h3 : 5≤(M.filter (fun b=>2≤triangleCount G b)).card := by
    have hEq : M.filter (fun b=>2≤triangleCount G b)=M :=
      filter_eq_self.mpr (fun b hb=>hMin b (highSide_mem.mp (hMB hb)).1)
    rw [hEq,hM10]
    decide
  have hF := (hForce 26 24 2 9 7 0 (by omega) (by omega) h3
    (by omega) (by omega) (Or.inl rfl)).2.2 (by decide)
  omega

#print axioms oddu_both_clean_small_side_not_five_edges
end Wowii384b.Kernel
