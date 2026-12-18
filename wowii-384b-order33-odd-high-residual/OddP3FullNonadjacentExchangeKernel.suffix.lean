/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_three_budget_pair_exchange
    (G : SimpleGraph V) (A C R : Finset V) (w : V) (F : Finset (Finset V))
    (hwA : w∈A) (hCA : Disjoint C A)
    (hF : Fails G) (hTar : A.card+1=((countSet G).card+1)/2)
    (hNum : (∑ v∈R.filter (fun v=>((cutNbrs G v)\A).card=3),
      (((cutNbrs G v)\A)∩C).card.choose 2)+F.card<C.card.choose 2)
    (hRows : ∀ v∈R, 3≤((cutNbrs G v)\A).card)
    (hNew : ∀ v∈C, G.Adj v w ∧ ∃ u, u∉A ∧ u∉C ∧ G.Adj v u)
    (hProtected : ∀ E⊆C, E.card=2 → E∉F →
      ∀ v∈A.erase w\R, ∃ a b : V,
        a∉A.erase w∪E ∧ b∉A.erase w∪E ∧ a≠b ∧ G.Adj v a ∧ G.Adj v b) :
    False := by
  classical
  let N (v : V) := cutNbrs G v\A
  let D := R.filter (fun v=>(N v).card=3)
  let B := D.biUnion (fun v=>(N v∩C).powersetCard 2)
  have hB : B.card≤∑ v∈D,(N v∩C).card.choose 2 := by
    simpa only [card_powersetCard] using
      (card_biUnion_le (s:=D) (t:=fun v=>(N v∩C).powersetCard 2))
  have hB' := (card_union_le B F).trans (Nat.add_le_add_right hB F.card)
  obtain ⟨E,hEc,hEn⟩ : ∃ E∈C.powersetCard 2, E∉B∪F := by
    by_contra! h
    have hLe := card_le_card (show C.powersetCard 2 ⊆ B∪F from h)
    rw [card_powersetCard] at hLe
    exact (Nat.not_lt_of_ge (hLe.trans hB')) hNum
  obtain ⟨heC,he2⟩ := mem_powersetCard.mp hEc
  have heF : E∉F := fun h=>hEn (mem_union_right _ h)
  have hE (v : V) (hv : v∈D) : ¬E⊆N v := by
    intro h
    exact hEn (mem_union_left _ (mem_biUnion.mpr
      ⟨v,hv,mem_powersetCard.mpr ⟨subset_inter h heC,he2⟩⟩))
  let O := A.erase w∪E
  have hDis : Disjoint (A.erase w) E := hCA.symm.mono (erase_subset _ _) heC
  have hO : O.card=((countSet G).card+1)/2 := by
    change (A.erase w∪E).card=_
    rw [card_union_of_disjoint hDis,card_erase_of_mem hwA,he2]
    have hpos := card_pos.mpr ⟨w,hwA⟩
    omega
  have hwO : w∉O := fun h=>(mem_union.mp h).elim
    (fun hh=>(mem_erase.mp hh).1 rfl) (fun he=>Finset.disjoint_left.mp hCA (heC he) hwA)
  have hKeep (v u : V) (hu : u∈N v\E) : u∉O ∧ G.Adj v u := by
    obtain ⟨hn,hE⟩ := mem_sdiff.mp hu
    obtain ⟨had,hna⟩ := mem_sdiff.mp hn
    exact ⟨fun h=>(mem_union.mp h).elim (fun hh=>hna (mem_erase.mp hh).2) hE,mem_cutNbrs.mp had⟩
  apply hF
  refine ⟨O,?_,by rw [hO]⟩
  intro v hv
  rcases mem_union.mp hv with hvA|hvE
  · by_cases hvR : v∈R
    · have h3 : 3≤(N v).card := hRows v hvR
      have h2 : (N v∩E).card≤2 := (card_le_card inter_subset_right).trans_eq he2
      have hMass := card_sdiff_add_card_inter (N v) E
      have hLeft : 1<(N v\E).card := by
        by_cases hc : (N v).card=3
        · have hlt : (N v∩E).card≠2 := by
            intro he
            have hEq : N v∩E=E := eq_of_subset_of_card_le inter_subset_right (by rw [he2,he])
            exact hE v (mem_filter.mpr ⟨hvR,hc⟩) (hEq ▸ inter_subset_left)
          omega
        · omega
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hLeft
      exact ⟨a,b,(hKeep v a ha).1,(hKeep v b hb).1,hab,(hKeep v a ha).2,(hKeep v b hb).2⟩
    · exact hProtected E heC he2 heF v (mem_sdiff.mpr ⟨hvA,hvR⟩)
  · obtain ⟨hvw,u,huA,huC,hvu⟩ := hNew v (heC hvE)
    have huO : u∉O := fun h=>(mem_union.mp h).elim
      (fun hh=>huA (mem_erase.mp hh).2) (fun he=>huC (heC he))
    exact ⟨w,u,hwO,huO,(fun he=>huA (he ▸ hwA)),hvw,hvu⟩


omit [Fintype V] in
private theorem odd_three_budget_sum (D J X : Finset V) (p : V → ℕ)
    (hX : X⊆J)
    (h : ∀ v∈D, p v≤(if v∈X then 3 else if v∈J then 1 else 0)) :
    (∑ v∈D,p v)≤J.card+2*X.card := by
  classical
  calc
    _ ≤ ∑ v∈D, ((if v∈J then 1 else 0)+(if v∈X then 2 else 0)) := by
      apply sum_le_sum
      intro v hv
      have he := h v hv
      by_cases hx : v∈X
      · simp [hx,hX hx] at he ⊢
        exact he
      · by_cases hj : v∈J <;> simpa [hx,hj] using he
    _ = (D.filter (fun v=>v∈J)).card + (D.filter (fun v=>v∈X)).card*2 := by
      rw [sum_add_distrib,←sum_filter,←sum_filter]
      simp
    _ ≤ _ := by
      have hJ := card_le_card (show D.filter (fun v=>v∈J)⊆J from fun _ h=>(mem_filter.mp h).2)
      have hX := card_le_card (show D.filter (fun v=>v∈X)⊆X from fun _ h=>(mem_filter.mp h).2)
      omega

#print axioms odd_three_budget_pair_exchange
theorem odd_three_center_lower
    (G : SimpleGraph V) (Q X : Finset V) (hQ : Q.card=13) (hX : X⊆Q)
    (hK : X.card=1 ∨ X.card=3)
    (hDeg : ∀ v∈Q\X, (cutNbrs G v∩Q).card≤1)
    :
    let C := (Q\X).filter (fun v=>0<(cutNbrs G v∩X).card)
    2*(oddEdgePairs G Q).card ≤ C.card+(if X.card=1 then 12 else 16) := by
  classical
  let L := Q\X
  let C := L.filter (fun v=>0<(cutNbrs G v∩X).card)
  let R := L\C
  have hLX : Disjoint L X := Finset.disjoint_left.mpr (fun _ he=> (mem_sdiff.mp he).2)
  have hUnion : L∪X=Q := sdiff_union_of_subset hX
  have hLc : L.card=13-X.card := by change (Q\X).card=_; rw [card_sdiff_of_subset hX,hQ]
  have hCs : C⊆L := filter_subset _ _
  have hCc := card_le_card hCs
  have hRc : R.card=L.card-C.card := card_sdiff_of_subset hCs
  have hXnbr (v : V) (hv : v∈L) : (cutNbrs G v∩X).card≤1 :=
    (card_le_card (inter_subset_inter Subset.rfl hX)).trans (hDeg v hv)
  have hCross : (∑ v∈L,(cutNbrs G v∩X).card)=C.card := by
    calc
      _ = ∑ v∈L, if 0<(cutNbrs G v∩X).card then 1 else 0 := by
        apply sum_congr rfl
        intro v hv
        have h := hXnbr v hv
        split <;> omega
      _ = C.card := by
        rw [show C=L.filter (fun v=>0<(cutNbrs G v∩X).card) from rfl]
        rw [←sum_filter]
        simp
  have hSide (v u : V) (hv : v∈L) (hu : u∈L) (hadj : G.Adj v u) : v∈R := by
    refine mem_sdiff.mpr ⟨hv,?_⟩
    intro h
    obtain ⟨a,ha⟩ := card_pos.mp (mem_filter.mp h).2
    have hne : u≠a := fun h=> (mem_sdiff.mp hu).2 (h.symm ▸ (mem_inter.mp ha).2)
    have he : 2≤(cutNbrs G v∩Q).card :=
      one_lt_card.mpr ⟨u,mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,(mem_sdiff.mp hu).1⟩,
        a,mem_inter.mpr ⟨(mem_inter.mp ha).1,hX (mem_inter.mp ha).2⟩,hne⟩
    have hdeg := hDeg v hv
    omega
  have hSub : oddEdgePairs G L ⊆ oddEdgePairs G R := by
    intro e he
    obtain ⟨v,u,hv,hu,ha,rfl⟩ := (odd_mem_edgePairs G _ _).mp he
    exact (odd_mem_edgePairs G _ _).mpr ⟨v,u,hSide v u hv hu ha,hSide u v hu hv ha.symm,ha,rfl⟩
  have hDouble := odd_degree_one_edges_double_card_le G R (by
    intro v hv
    exact (card_le_card (inter_subset_inter Subset.rfl
      ((sdiff_subset : R⊆L).trans sdiff_subset))).trans (hDeg v (mem_sdiff.mp hv).1))
  have hInner := card_le_card hSub
  have hSum := odd_edgePairs_card_union G L X hLX
  rw [hUnion,hCross] at hSum
  have hCho := odd_edgePairs_card_le_choose G X
  change 2*(oddEdgePairs G Q).card ≤ C.card+(if X.card=1 then 12 else 16)
  rcases hK with hk|hk
  · rw [hk] at hCho ⊢
    change (oddEdgePairs G X).card≤0 at hCho
    change 2*(oddEdgePairs G Q).card≤C.card+12
    omega
  · rw [hk] at hCho ⊢
    change (oddEdgePairs G X).card≤3 at hCho
    change 2*(oddEdgePairs G Q).card≤C.card+16
    omega

private theorem odd_three_center_candidates
    (G : SimpleGraph V) (Q X : Finset V) (w : V)
    (hQ : Q.card=13) (hX : X⊆Q) (hK : X.card=1 ∨ X.card=3)
    (hDeg : ∀ v∈Q\X, (cutNbrs G v∩Q).card≤1)
    (hEN : 23≤(oddEdgePairs G Q).card+(cutNbrs G w∩Q).card) :
    ∃ C : Finset V, C⊆Q ∧ Disjoint C X ∧
      (X.card=1 → (oddEdgePairs G Q).card≤C.card+2) ∧
      (X.card=3 → (oddEdgePairs G Q).card≤C.card+6) ∧
      (∀ v∈C, ∀ u∈C, ¬G.Adj v u) ∧
      ∀ v∈C, G.Adj v w ∧ ∃ u∈X, G.Adj v u := by
  classical
  let L := (Q\X).filter (fun v=>0<(cutNbrs G v∩X).card)
  let C := L∩cutNbrs G w
  have hLQ : L⊆Q := (filter_subset _ _).trans sdiff_subset
  have hC (v : V) (hv : v∈C) : v∈L := (mem_inter.mp hv).1
  have hLow := odd_three_center_lower G Q X hQ hX hK hDeg
  change 2*(oddEdgePairs G Q).card≤L.card+(if X.card=1 then 12 else 16) at hLow
  have hN := card_le_card (show (L\cutNbrs G w)⊆Q\(cutNbrs G w∩Q) from by
    intro v hv
    obtain ⟨hvL,hvn⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨hLQ hvL,fun he=>hvn (mem_inter.mp he).1⟩)
  rw [card_sdiff_of_subset inter_subset_right,hQ] at hN
  have hQn := (card_le_card (show cutNbrs G w∩Q⊆Q from inter_subset_right)).trans_eq hQ
  have hMass := card_sdiff_add_card_inter L (cutNbrs G w)
  change (L\cutNbrs G w).card+C.card=L.card at hMass
  have hCtr (v : V) (hv : v∈C) : ∃ u∈X, G.Adj v u := by
    obtain ⟨u,hu⟩ := card_pos.mp (mem_filter.mp (hC v hv)).2
    exact ⟨u,(mem_inter.mp hu).2,mem_cutNbrs.mp (mem_inter.mp hu).1⟩
  refine ⟨C,fun v hv=>hLQ (hC v hv),Finset.disjoint_left.mpr
    (fun v hv=>(mem_sdiff.mp (mem_filter.mp (hC v hv)).1).2),
    ?_,?_,?_,fun v hv=>⟨(mem_cutNbrs.mp (mem_inter.mp hv).2).symm,hCtr v hv⟩⟩
  · intro he
    simp only [he,if_true] at hLow
    omega
  · intro he
    simp only [he,Nat.reduceEqDiff,if_false] at hLow
    omega
  · intro v hv u hu hvu
    obtain ⟨a,haX,hva⟩ := hCtr v hv
    have huL := (mem_filter.mp (hC u hu)).1
    have hne : u≠a := fun he=>(mem_sdiff.mp huL).2 (he.symm ▸ haX)
    have hvL := (mem_filter.mp (hC v hv)).1
    have hs : 2≤(cutNbrs G v∩Q).card := one_lt_card.mpr
      ⟨u,mem_inter.mpr ⟨mem_cutNbrs.mpr hvu,hLQ (hC u hu)⟩,
        a,mem_inter.mpr ⟨mem_cutNbrs.mpr hva,hX haX⟩,hne⟩
    have h := hDeg v hvL
    omega

private theorem odd_three_triangle_split (G : SimpleGraph V) (v : V) (A : Finset V) :
    let I := cutNbrs G v∩A
    let O := cutNbrs G v\A
    triangleCount G v=(oddEdgePairs G I).card+(oddEdgePairs G O).card+
      ∑ u∈I,(cutNbrs G u∩O).card := by
  classical
  let N := cutNbrs G v
  let I := N∩A
  let O := N\A
  have hD : Disjoint I O := Finset.disjoint_left.mpr (fun u ha hb=>
    (mem_sdiff.mp hb).2 (mem_inter.mp ha).2)
  have hU : I∪O=N := by
    ext u
    simp only [I,O,mem_inter,mem_sdiff,mem_union]
    tauto
  change triangleCount G v=(oddEdgePairs G I).card+(oddEdgePairs G O).card+
    ∑ u∈I,(cutNbrs G u∩O).card
  calc
    _ = (oddEdgePairs G N).card := odd_triangleCount_eq_edgePairs G v
    _ = (oddEdgePairs G (I∪O)).card := by rw [hU]
    _ = _ := odd_edgePairs_card_union G I O hD

private theorem odd_three_no_mobile_block_rank
    (G : SimpleGraph V) (v : V) (A C : Finset V)
    (hO : (cutNbrs G v\A).card=3) (hI : (cutNbrs G v∩A).card≤1)
    (hHit : 2≤((cutNbrs G v\A)∩C).card)
    (hInd : ∀ a∈C, ∀ b∈C, ¬G.Adj a b) :
    triangleCount G v≤5 := by
  classical
  let I := cutNbrs G v∩A
  let O := cutNbrs G v\A
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hHit
  have hpair : ({a,b}:Finset V)∈O.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_inter.mp ha).1,
      singleton_subset_iff.mpr (mem_inter.mp hb).1⟩,card_pair hab⟩
  have hsub : oddEdgePairs G O ⊆ O.powersetCard 2 := filter_subset _ _
  have hNe : oddEdgePairs G O≠O.powersetCard 2 := by
    intro he
    have hh := (mem_filter.mp (he.symm ▸ hpair)).2
    exact hInd a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 (hh (by simp) (by simp) hab)
  have hOe := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hNe⟩)
  change O.card=3 at hO
  rw [card_powersetCard,hO] at hOe
  change (oddEdgePairs G O).card<3 at hOe
  have hIe : (oddEdgePairs G I).card≤0 :=
    (odd_edgePairs_card_le_choose G I).trans ((Nat.choose_le_choose 2 hI).trans_eq (by decide))
  have hCross : (∑ u∈I,(cutNbrs G u∩O).card)≤3 := by
    calc
      _ ≤ ∑ _u∈I,3 := sum_le_sum (fun _ _=>(card_le_card inter_subset_right).trans_eq hO)
      _ ≤ 3 := by
        have h : I.card≤1 := hI
        simp
        omega
  have h := odd_three_triangle_split G v A
  change triangleCount G v=(oddEdgePairs G I).card+(oddEdgePairs G O).card+
    ∑ u∈I,(cutNbrs G u∩O).card at h
  omega

/-- A constrained fixed row cannot block three distinct candidate pairs
without having triangle count at most four. -/
private theorem odd_three_full_candidate_row_rank
    (G : SimpleGraph V) (v m n : V) (S C : Finset V)
    (hmn : m≠n) (hSM : Disjoint S {m,n})
    (hO : cutNbrs G v\(S∪{m,n}) ⊆ C)
    (hOc : ((cutNbrs G v)\(S∪{m,n})).card=3)
    (hInd : ∀ a∈C, ∀ b∈C, ¬G.Adj a b)
    (hD : (cutNbrs G v∩S).card≤1)
    (hJ : (cutNbrs G v∩S).card=1 → cutNbrs G v∩({m,n}:Finset V)⊆{m})
    (hmC : Disjoint (cutNbrs G m) C) (hnC : (cutNbrs G n∩C).card≤2) :
    triangleCount G v≤4 := by
  classical
  let I := cutNbrs G v∩S
  let J := cutNbrs G v∩({m,n}:Finset V)
  let O := cutNbrs G v\(S∪{m,n})
  have hD' : Disjoint I J := hSM.mono inter_subset_right inter_subset_right
  have hO0 : (oddEdgePairs G O).card=0 := by
    apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro p hp
    obtain ⟨a,b,ha,hb,hab,_⟩ := (odd_mem_edgePairs G _ _).mp hp
    exact hInd a (hO ha) b (hO hb) hab
  have hm0 : (cutNbrs G m∩O).card=0 := by
    apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro p hp
    exact Finset.disjoint_left.mp hmC (mem_inter.mp hp).1 (hO (mem_inter.mp hp).2)
  have hn2 : (cutNbrs G n∩O).card≤2 :=
    (card_le_card (inter_subset_inter Subset.rfl hO)).trans hnC
  have hI : (∑ u∈I,(cutNbrs G u∩O).card)≤I.card*3 := by
    calc
      _ ≤ ∑ _u∈I,3 := sum_le_sum (fun _ _=>(card_le_card inter_subset_right).trans_eq hOc)
      _ = _ := by simp
  have hJ2 : (∑ u∈J,(cutNbrs G u∩O).card)≤2 := by
    calc
      _ ≤ ∑ u∈({m,n}:Finset V),(cutNbrs G u∩O).card :=
        sum_le_sum_of_subset inter_subset_right
      _ ≤ 2 := by rw [sum_insert (by simpa only [mem_singleton] using hmn),sum_singleton,hm0]; omega
  have hτ := odd_three_triangle_split G v (S∪{m,n})
  rw [inter_union_distrib_left] at hτ
  change triangleCount G v=(oddEdgePairs G (I∪J)).card+(oddEdgePairs G O).card+
    ∑ u∈I∪J,(cutNbrs G u∩O).card at hτ
  rw [sum_union hD',hO0] at hτ
  have hD1 : I.card≤1 := hD
  by_cases he : I.card=1
  · have hj : J⊆{m} := hJ he
    have hJ1 := (card_le_card hj).trans_eq (card_singleton m)
    have hsum0 : (∑ u∈J,(cutNbrs G u∩O).card)≤0 := by
      calc
        _ ≤ ∑ u∈({m}:Finset V),(cutNbrs G u∩O).card := sum_le_sum_of_subset hj
        _ ≤ 0 := by rw [sum_singleton,hm0]
    have hIJ : (I∪J).card≤2 := by rw [card_union_of_disjoint hD']; omega
    have he' : (oddEdgePairs G (I∪J)).card≤1 := (odd_edgePairs_card_le_choose G (I∪J)).trans
      ((Nat.choose_le_choose 2 hIJ).trans_eq (by decide))
    omega
  · have hh : I.card=0 := by omega
    have hJc : J.card≤2 := (card_le_card inter_subset_right).trans_eq (card_pair hmn)
    have hIJ : (I∪J).card≤2 := by rw [card_union_of_disjoint hD']; omega
    have he' : (oddEdgePairs G (I∪J)).card≤1 := (odd_edgePairs_card_le_choose G (I∪J)).trans
      ((Nat.choose_le_choose 2 hIJ).trans_eq (by decide))
    rw [hh,Nat.zero_mul] at hI
    omega

private theorem odd_three_rank26_saturation
    (G : SimpleGraph V) (P Q M : Finset V) (w : V)
    (hQ : Q.card=13) (hPQ : Disjoint P Q) (hPM : Disjoint P M) (hQM : Disjoint Q M)
    (hEQ : (oddEdgePairs G Q).card≤13)
    (hMQ : ∀ m∈M, (cutNbrs G m∩Q).card≤2)
    (hH : highVertices G=(P∪Q)∪M)
    (hBudget : ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1)
    (hRole : ((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩M).card≤2) ∨
      ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩M).card≤1))
    (hStrong : (cutNbrs G w∩P).card=1 → ∀ m∈cutNbrs G w∩M, (cutNbrs G m∩Q).card≤1) :
    triangleCount G w≤29 ∧ (26≤triangleCount G w →
      (cutNbrs G w∩P).card=1 ∧
      23≤(oddEdgePairs G Q).card+(cutNbrs G w∩Q).card ∧
      ((oddEdgePairs G Q).card≤11 → (cutNbrs G w∩M).card=1)) := by
  classical
  let NP := cutNbrs G w∩P
  let NQ := cutNbrs G w∩Q
  let NM := cutNbrs G w∩M
  let L := cutNbrs G w\highVertices G
  have hD : Disjoint (NP∪NM) NQ := disjoint_union_left.mpr
    ⟨hPQ.mono inter_subset_right inter_subset_right,hQM.symm.mono inter_subset_right inter_subset_right⟩
  have hD2 : Disjoint NP NM := hPM.mono inter_subset_right inter_subset_right
  have hCover : cutNbrs G w ⊆ ((NP∪NM)∪NQ)∪L := by
    intro z hz
    by_cases hh : z∈highVertices G
    · rw [hH] at hh
      rcases mem_union.mp hh with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz,hp⟩)))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz,hq⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz,hm⟩)))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,hh⟩)
  have hCap := odd_triangle_count_high_partition_cap G w (NP∪NM) NQ L hD hCover hBudget
  rw [sum_union hD2] at hCap
  have hEsub : oddEdgePairs G NQ ⊆ oddEdgePairs G Q := by
    intro e he
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := (odd_mem_edgePairs G _ _).mp he
    exact (odd_mem_edgePairs G _ _).mpr ⟨a,b,(mem_inter.mp ha).2,(mem_inter.mp hb).2,hab,rfl⟩
  have hE := card_le_card hEsub
  have hQup : NQ.card≤13 := (card_le_card inter_subset_right).trans_eq hQ
  have hsum₁ : (∑ x∈NP,(cutNbrs G x∩NQ).card)≤NP.card*NQ.card := by
    calc
      _ ≤ ∑ _x∈NP,NQ.card := sum_le_sum (fun _ _=>card_le_card inter_subset_right)
      _ = _ := by simp
  have hsum₂a : (∑ x∈NM,(cutNbrs G x∩NQ).card)≤NM.card*2 := by
    calc
      _ ≤ ∑ _x∈NM,2 := sum_le_sum (fun x hx=>
        (card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans (hMQ x (mem_inter.mp hx).2))
      _ = _ := by simp
  have hsum₂b (h1 : NP.card=1) : (∑ x∈NM,(cutNbrs G x∩NQ).card)≤NM.card := by
    calc
      _ ≤ ∑ _x∈NM,1 := sum_le_sum (fun x hx=>
        (card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans (hStrong h1 x hx))
      _ = _ := by simp
  have hRole' : (NP.card=0 ∧ NM.card≤2) ∨ (NP.card≤1 ∧ NM.card≤1) := hRole
  have hsmall : (NP∪NM).card≤2 := by
    rw [card_union_of_disjoint hD2]
    rcases hRole' with h|h <;> omega
  have heSmall : (oddEdgePairs G (NP∪NM)).card≤1 :=
    (odd_edgePairs_card_le_choose G _).trans ((Nat.choose_le_choose 2 hsmall).trans_eq (by decide))
  by_cases hd : NP.card=1
  · have hsum₂ := hsum₂b hd
    have hm : NM.card≤1 := by rcases hRole' with h|h <;> omega
    rw [hd,Nat.one_mul] at hsum₁
    refine ⟨by omega,fun he=>?_⟩
    have hNE : 23≤(oddEdgePairs G Q).card+NQ.card := by omega
    refine ⟨hd,hNE,fun hLe=>?_⟩
    have hNM : NM.card=1 := by
      by_contra hne
      have hZero : NM.card=0 := by omega
      have hSl : (NP∪NM).card=1 := by rw [card_union_of_disjoint hD2,hd,hZero]
      have hE0 : (oddEdgePairs G (NP∪NM)).card ≤ 0 := by
        have h := odd_edgePairs_card_le_choose G (NP∪NM)
        rw [hSl] at h
        exact h
      omega
    exact hNM
  · have h0 : NP.card=0 := by rcases hRole' with h|h <;> omega
    have hm : NM.card≤2 := by rcases hRole' with h|h <;> omega
    rw [h0,Nat.zero_mul] at hsum₁
    refine ⟨by omega,fun he=>?_⟩
    omega

private theorem odd_three_terminal_pair_budget
    (G : SimpleGraph V) (P Q C K : Finset V) (t x y w : V)
    (hF : Fails G) (hTar : (P∪({x,y}:Finset V)).card+1=((countSet G).card+1)/2)
    (hw : w∈P) (hQ : Disjoint Q (P∪{x,y})) (hCQ : C⊆Q)
    (htA : t∉P∪({x,y}:Finset V)) (htQ : t∉Q)
    (hNum : (∑ v∈(P\({w}∪K)).filter (fun v=>((cutNbrs G v)\(P∪{x,y})).card=3),
      (((cutNbrs G v)\(P∪{x,y}))∩C).card.choose 2)+1<C.card.choose 2)
    (hProw : ∀ v∈P\K, 3≤((cutNbrs G v)\(P∪{x,y})).card)
    (hxQ : (cutNbrs G x∩Q).card=2) (hxt : G.Adj x t) (hyt : G.Adj y t) (hyKeep : ∃ u∈Q\C, G.Adj y u)
    (hNew : ∀ v∈C, G.Adj v w ∧ ∃ u∈Q\C, G.Adj v u)
    (hK : ∀ v∈K, ∃ a b, a∈Q\C ∧ b∈Q\C ∧ a≠b ∧ G.Adj v a ∧ G.Adj v b) :
    False := by
  classical
  let A := P∪({x,y}:Finset V)
  let R := P\({w}∪K)
  let L := cutNbrs G x∩Q
  let F : Finset (Finset V) := {L}
  apply odd_three_budget_pair_exchange G A C R w F (mem_union_left _ hw)
    (hQ.mono_left hCQ) hF hTar (by simpa only [A,R,F,card_singleton] using hNum)
    (fun v hv=>hProw v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
      fun h=>(mem_sdiff.mp hv).2 (mem_union_right _ h)⟩))
    (fun v hv=>by
      obtain ⟨ha,u,hu,hvu⟩ := hNew v hv
      exact ⟨ha,u,Finset.disjoint_left.mp hQ (mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2,hvu⟩)
  intro E heC he2 heF v hv
  have hNot (u : V) (huA : u∉A) (huE : u∉E) : u∉A.erase w∪E :=
    fun h=>(mem_union.mp h).elim (fun hh=>huA (mem_erase.mp hh).2) huE
  have hKeepQ (u : V) (hu : u∈Q) (huE : u∉E) : u∉A.erase w∪E :=
    hNot u (Finset.disjoint_left.mp hQ hu) huE
  have htOut := hNot t htA (fun he=>htQ (hCQ (heC he)))
  rcases mem_union.mp (mem_erase.mp (mem_sdiff.mp hv).1).2 with hvP|hvM
  · have hvK : v∈K := by
      by_contra hn
      apply (mem_sdiff.mp hv).2
      refine mem_sdiff.mpr ⟨hvP,?_⟩
      intro hh
      exact (mem_union.mp hh).elim
        (fun he=>(mem_erase.mp (mem_sdiff.mp hv).1).1 (mem_singleton.mp he)) hn
    obtain ⟨a,b,ha,hb,hab,hva,hvb⟩ := hK v hvK
    exact ⟨a,b,hKeepQ a (mem_sdiff.mp ha).1 (fun h=>(mem_sdiff.mp ha).2 (heC h)),
      hKeepQ b (mem_sdiff.mp hb).1 (fun h=>(mem_sdiff.mp hb).2 (heC h)),hab,hva,hvb⟩
  · rcases ((by simpa only [mem_insert,mem_singleton] using hvM) : v=x∨v=y) with h|h
    · subst v
      obtain ⟨q,hq,hqE⟩ : ∃ q∈L, q∉E := by
        by_contra! hn
        have he : L=E := eq_of_subset_of_card_le hn (by rw [he2]; exact hxQ.ge)
        exact heF (mem_singleton.mpr he.symm)
      obtain ⟨hqN,hqQ⟩ := mem_inter.mp hq
      exact ⟨t,q,htOut,hKeepQ q hqQ hqE,fun he=>htQ (he.symm ▸ hqQ),hxt,mem_cutNbrs.mp hqN⟩
    · subst v
      obtain ⟨u,hu,hyu⟩ := hyKeep
      exact ⟨t,u,htOut,hKeepQ u (mem_sdiff.mp hu).1 (fun he=>(mem_sdiff.mp hu).2 (heC he)),
        fun he=>htQ (he.symm ▸ (mem_sdiff.mp hu).1),hyt,hyu⟩


theorem odd_three_total_nonadjacent_projected_frame_impossible
    (G : SimpleGraph V) (P Q M XP XQ : Finset V) (t x y r a c z : V)
    (hP : P.card=13) (hQ : Q.card=13) (hPQ : Disjoint P Q)
    (hPM : Disjoint P M) (hQM : Disjoint Q M)
    (hXP : XP⊆P) (hXQ : XQ⊆Q) (hXPc : XP.card≤1) (hXQcase : XQ⊆{a,c} ∨ (XQ={a,c,z} ∧ a≠z ∧ c≠z))
    (hXPx : XP⊆cutNbrs G x∩P) (hzQ : z∈Q) (hyQc : cutNbrs G y∩Q={z})
    (hrP : r∈P) (haQ : a∈Q) (hcQ : c∈Q) (hac : a≠c)
    (hra : G.Adj r a) (hrc : G.Adj r c) (hrτ : triangleCount G r≤3)
    (htM : t∈M) (hxM : x∈M) (hyM : y∈M) (htx : t≠x) (hty : t≠y) (hxy : x≠y)
    (hxt : G.Adj x t) (hyt : G.Adj y t)
    (hmP : ∀ m∈M, (cutNbrs G m∩P).card≤2)
    (hmQ : ∀ m∈M, (cutNbrs G m∩Q).card≤2)
    (hxP : (cutNbrs G x∩P).card=1) (hyQ : (cutNbrs G y∩Q).card=1)
    (hxQ : (cutNbrs G x∩Q).card=2) (hyP : (cutNbrs G y∩P).card=2)
    (hmτ : ∀ m∈M, triangleCount G m≤5)
    (hRP : ∀ w∈P\XP,
      ((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩M).card≤2) ∨
      ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩M).card≤1))
    (hRQ : ∀ w∈Q\XQ,
      ((cutNbrs G w∩Q).card=0 ∧ (cutNbrs G w∩M).card≤2) ∨
      ((cutNbrs G w∩Q).card≤1 ∧ (cutNbrs G w∩M).card≤1))
    (hPS : ∀ w∈P\XP, (cutNbrs G w∩P).card=1 → cutNbrs G w∩M⊆{y})
    (hQS : ∀ w∈Q\XQ, (cutNbrs G w∩Q).card=1 → cutNbrs G w∩M⊆{x})
    (hH : highVertices G=(P∪Q)∪M) (hh : (highVertices G).card=29)
    (hRank6 : ∀ v∈highVertices G, v≠r → v∉M → 6≤triangleCount G v)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ w∈highVertices G, 2≤triangleCount G w)
    (hBudget : ∀ w∈highVertices G, ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1)
    (htCount : (countSet G).card=31) (hF : Fails G)
    (hRowP : ∀ v∈P\{r}, 3≤((cutNbrs G v)\(P∪{x,y})).card)
    (hRowQ : ∀ r∈Q, 3≤((cutNbrs G r)\(Q∪{x,y})).card) : False := by
  classical
  rcases hXQcase with hXQac|⟨hXQeq,haz,hcz⟩
  · exact odd_mixed_adjacent_projected_frame_impossible G P Q M XP XQ t x y r a c hP hQ hPQ
      hPM hQM hXP hXQ hXPc hXQac hrP haQ hcQ hac hra hrc hrτ htM hxM hyM htx hty hxy
      hxt hyt hmP hmQ hxP hyQ hxQ hyP hmτ hRP hRQ hPS hQS hH hh hInj hMin hBudget
      htCount hF hRowP hRowQ
  have hXQc : XQ.card=3 := by
    rw [hXQeq,card_insert_of_notMem (by simp [hac,haz]),card_pair hcz]
  have hDegP (w : V) (hw : w∈P\XP) : (cutNbrs G w∩P).card≤1 := by
    rcases hRP w hw with h|h <;> omega
  have hDegQ (w : V) (hw : w∈Q\XQ) : (cutNbrs G w∩Q).card≤1 := by
    rcases hRQ w hw with h|h <;> omega
  have hEP := odd_mixed_fixed_edge_cap_two G P XP hP hXP (by omega) hDegP
  have hEQ : (oddEdgePairs G Q).card≤13 := by
    have he := odd_edgePairs_charge_low_degree G Q XQ hXQ 1 hDegQ
    rw [hQ,hXQc] at he
    exact he
  have hPH (w : V) (hw : w∈P) : w∈highVertices G :=
    hH.symm ▸ mem_union_left _ (mem_union_left _ hw)
  have hQH (w : V) (hw : w∈Q) : w∈highVertices G :=
    hH.symm ▸ mem_union_left _ (mem_union_right _ hw)
  have hH' : highVertices G=(Q∪P)∪M := by rw [union_comm Q P]; exact hH
  have hCapP (w : V) (hw : w∈P\XP) := odd_three_rank26_saturation
    G P Q M w hQ hPQ hPM hQM hEQ hmQ hH (hBudget w (hPH _ (mem_sdiff.mp hw).1))
    (hRP w hw) (fun h m hm=>by rw [mem_singleton.mp (hPS w hw h hm)]; exact hyQ.le)
  have hCapQ (w : V) (hw : w∈Q\XQ) := odd_three_rank26_saturation
    G Q P M w hP hPQ.symm hQM hPM (hEP.trans (by decide)) hmP hH' (hBudget w (hQH _ (mem_sdiff.mp hw).1))
    (hRQ w hw) (fun h m hm=>by rw [mem_singleton.mp (hQS w hw h hm)]; exact hxP.le)
  have hSat : ∃ w∈(P\XP)∪(Q\XQ), 26≤triangleCount G w := by
    by_contra! hNo
    have hSub : (highVertices G).filter (fun w=>25<triangleCount G w) ⊆ XP∪XQ := by
      intro v hv
      obtain ⟨hvH,hτ⟩ := mem_filter.mp hv
      rw [hH] at hvH
      rcases mem_union.mp hvH with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · by_cases he : v∈XP
          · exact mem_union_left _ he
          · have h := hNo v (mem_union_left _ (mem_sdiff.mpr ⟨hp,he⟩))
            omega
        · by_cases he : v∈XQ
          · exact mem_union_right _ he
          · have h := hNo v (mem_union_right _ (mem_sdiff.mpr ⟨hq,he⟩))
            omega
      · have h := hmτ v hm
        omega
    have h := odd_distinct_high_heavy_card (highVertices G) (triangleCount G) 25 hInj hMin
    rw [hh] at h
    have hB := (card_le_card hSub).trans (card_union_le XP XQ)
    omega
  obtain ⟨w,hw,hτ⟩ := hSat
  have hMobile : ({x,y}:Finset V)⊆M := insert_subset_iff.mpr ⟨hxM,singleton_subset_iff.mpr hyM⟩
  have hTarget (S : Finset V) (hS : S.card=13) (hD : Disjoint S M) :
      (S∪({x,y}:Finset V)).card+1=((countSet G).card+1)/2 := by
    rw [card_union_of_disjoint (hD.mono_right hMobile),hS,card_pair hxy,htCount]
  have hTnot (S : Finset V) (hD : Disjoint S M) : t∉S∪({x,y}:Finset V) := by
    intro h
    exact (mem_union.mp h).elim
      (fun hs=>Finset.disjoint_left.mp hD hs htM)
      (fun hh=>((by simpa only [mem_insert,mem_singleton] using hh):t=x∨t=y).elim htx hty)
  rcases mem_union.mp hw with hwP|hwQ
  · obtain ⟨hD,hEN,hMob⟩ := (hCapP w hwP).2 hτ
    obtain ⟨C,hCQ,hCX,_,hEc,hInd,hC⟩ :=
      odd_three_center_candidates G Q XQ w hQ hXQ (Or.inr hXQc) hDegQ hEN
    have hCcard := hEc hXQc
    have hQN := (card_le_card (show cutNbrs G w∩Q⊆Q from inter_subset_right)).trans_eq hQ
    have hC4 : 4≤C.card := by omega
    have hwP' := (mem_sdiff.mp hwP).1
    have hzX : z∈XQ := by rw [hXQeq]; simp
    have haX : a∈XQ := by rw [hXQeq]; simp
    have hcX : c∈XQ := by rw [hXQeq]; simp
    have hzC : z∉C := fun h=>Finset.disjoint_left.mp hCX h hzX
    have haC : a∉C := fun h=>Finset.disjoint_left.mp hCX h haX
    have hcC : c∉C := fun h=>Finset.disjoint_left.mp hCX h hcX
    let A := P∪({y,x}:Finset V)
    let R := P\({w}∪({r}:Finset V))
    let D := R.filter (fun v=>((cutNbrs G v)\A).card=3)
    let Xx := cutNbrs G x∩P
    let Xy := cutNbrs G y∩P
    let J := (Xx∪Xy).erase w
    let B := XP.erase w
    have hKill : Disjoint (cutNbrs G y) C := Finset.disjoint_left.mpr (by
      intro u hu hC
      have h : u∈cutNbrs G y∩Q := mem_inter.mpr ⟨hu,hCQ hC⟩
      rw [hyQc] at h
      exact hzC (mem_singleton.mp h ▸ hC))
    have hB : B⊆J := fun v hv=>mem_erase.mpr ⟨(mem_erase.mp hv).1,
      mem_union_left _ (hXPx (mem_erase.mp hv).2)⟩
    have hBc : B.card≤1 := (card_le_card (erase_subset w XP)).trans hXPc
    have hJup : (Xx∪Xy).card≤3 := by
      have h := card_union_le Xx Xy
      change Xx.card=1 at hxP
      change Xy.card=2 at hyP
      omega
    have hJ3 : J.card≤3 := (card_le_card (erase_subset _ _)).trans hJup
    have hJ2 (he : (oddEdgePairs G Q).card≤11) : J.card≤2 := by
      obtain ⟨v,hv⟩ := card_pos.mp (by rw [hMob he]; decide : 0 < (cutNbrs G w∩M).card)
      have hyw : G.Adj w y :=
        mem_singleton.mp (hPS w hwP hD hv) ▸ mem_cutNbrs.mp (mem_inter.mp hv).1
      have hwY : w∈Xy := mem_inter.mpr ⟨mem_cutNbrs.mpr hyw.symm,hwP'⟩
      change ((Xx∪Xy).erase w).card≤2
      rw [card_erase_of_mem (mem_union_right _ hwY)]
      omega
    have hIndA : Disjoint P {y,x} := hPM.mono_right (by rw [pair_comm]; exact hMobile)
    have hCost : (∑ v∈D,(((cutNbrs G v)\A)∩C).card.choose 2)≤J.card+2*B.card := by
      apply odd_three_budget_sum D J B _ hB
      intro v hv
      obtain ⟨hvD,h3⟩ := mem_filter.mp hv
      obtain ⟨hvP,hvN⟩ := mem_sdiff.mp hvD
      have hvw : v≠w := fun he=>hvN (mem_union_left _ (mem_singleton.mpr he))
      have hvr : v≠r := fun he=>hvN (mem_union_right _ (mem_singleton.mpr he))
      have hv6 := hRank6 v (hPH _ hvP) hvr (Finset.disjoint_left.mp hPM hvP)
      have hI : (((cutNbrs G v)\A)∩C).card≤3 :=
        (card_le_card inter_subset_left).trans_eq h3
      by_cases heB : v∈B
      · rw [if_pos heB]
        exact (Nat.choose_le_choose 2 hI).trans_eq (by decide)
      have hvs : v∈P\XP := mem_sdiff.mpr ⟨hvP,fun he=>heB (mem_erase.mpr ⟨hvw,he⟩)⟩
      have hDeg := hDegP v hvs
      rw [if_neg heB]
      by_cases heJ : v∈J
      · rw [if_pos heJ]
        have hc2 : (((cutNbrs G v)\A)∩C).card≤2 := by
          by_contra h
          have hEq : ((cutNbrs G v)\A)∩C=(cutNbrs G v)\A :=
            eq_of_subset_of_card_le inter_subset_left (by omega)
          have hO : (cutNbrs G v)\A⊆C := fun u hu=>(mem_inter.mp (hEq.symm ▸ hu)).2
          have h4 := odd_three_full_candidate_row_rank G v y x P C hxy.symm hIndA hO h3 hInd hDeg
            (fun hh=> (inter_subset_inter Subset.rfl (by rw [pair_comm]; exact hMobile)).trans (hPS v hvs hh))
            hKill ((card_le_card (inter_subset_inter Subset.rfl hCQ)).trans_eq hxQ)
          omega
        exact (Nat.choose_le_choose 2 hc2).trans_eq (by decide)
      · rw [if_neg heJ]
        have hvx : ¬G.Adj v x := fun he=>heJ (mem_erase.mpr ⟨hvw,mem_union_left _
          (mem_inter.mpr ⟨mem_cutNbrs.mpr he.symm,hvP⟩)⟩)
        have hvy : ¬G.Adj v y := fun he=>heJ (mem_erase.mpr ⟨hvw,mem_union_right _
          (mem_inter.mpr ⟨mem_cutNbrs.mpr he.symm,hvP⟩)⟩)
        have hInside : cutNbrs G v∩A⊆cutNbrs G v∩P := by
          intro u hu
          obtain ⟨huN,huA⟩ := mem_inter.mp hu
          rcases mem_union.mp huA with hp|hm
          · exact mem_inter.mpr ⟨huN,hp⟩
          · exact (((by simpa only [mem_insert,mem_singleton] using hm):u=y∨u=x).elim
              (fun he=>hvy (he ▸ mem_cutNbrs.mp huN)) (fun he=>hvx (he ▸ mem_cutNbrs.mp huN))).elim
        have hc1 : (((cutNbrs G v)\A)∩C).card≤1 := by
          by_contra h
          have h5 := odd_three_no_mobile_block_rank G v A C h3
            ((card_le_card hInside).trans hDeg) (by omega) hInd
          omega
        exact (Nat.choose_le_choose 2 hc1).trans_eq (by decide)
    have hNum : (∑ v∈D,(((cutNbrs G v)\A)∩C).card.choose 2)+1<C.card.choose 2 := by
      by_cases he : (oddEdgePairs G Q).card≤11
      · have h := hJ2 he
        have h6 := Nat.choose_le_choose 2 hC4
        change 6≤C.card.choose 2 at h6
        omega
      · have hs : 6≤C.card := by omega
        have h15 := Nat.choose_le_choose 2 hs
        change 15≤C.card.choose 2 at h15
        omega
    have hQdis : Disjoint Q (P∪({x,y}:Finset V)) :=
      disjoint_union_right.mpr ⟨hPQ.symm,hQM.mono_right hMobile⟩
    exact odd_three_terminal_pair_budget G P Q C {r} t x y w hF (hTarget P hP hPM)
      hwP' hQdis hCQ (hTnot P hPM) (fun he=>Finset.disjoint_left.mp hQM he htM)
      (by simpa only [D,R,A,pair_comm y x] using hNum) hRowP hxQ hxt hyt
      ⟨z,mem_sdiff.mpr ⟨hzQ,hzC⟩,mem_cutNbrs.mp (mem_inter.mp (hyQc.symm ▸ mem_singleton_self z)).1⟩
      (fun v hv=>by
        obtain ⟨hvW,u,hu,hvu⟩ := hC v hv
        exact ⟨hvW,u,mem_sdiff.mpr ⟨hXQ hu,fun he=>Finset.disjoint_left.mp hCX he hu⟩,hvu⟩)
      (fun v hv=>by
        have hv' := mem_singleton.mp hv
        exact ⟨a,c,mem_sdiff.mpr ⟨haQ,haC⟩,mem_sdiff.mpr ⟨hcQ,hcC⟩,hac,hv'.symm ▸ hra,hv'.symm ▸ hrc⟩)
  · obtain ⟨_,hEN,_⟩ := (hCapQ w hwQ).2 hτ
    have hPN := (card_le_card (show cutNbrs G w∩P⊆P from inter_subset_right)).trans_eq hP
    have hE10 : 10≤(oddEdgePairs G P).card := by omega
    have hXP1 : XP.card=1 := by
      by_contra hNe
      have hZero : XP=∅ := card_eq_zero.mp (by omega)
      have h := odd_degree_one_edges_double_card_le G P (fun v hv=>
        hDegP v (mem_sdiff.mpr ⟨hv,fun he=> (notMem_empty _ (hZero ▸ he)).elim⟩))
      omega
    have hXPxEq : XP=cutNbrs G x∩P :=
      eq_of_subset_of_card_le hXPx (by rw [hXP1,hxP])
    obtain ⟨p,hpXP⟩ := card_pos.mp (by rw [hXP1]; decide : 0<XP.card)
    have hpN := hXPx hpXP
    obtain ⟨C,hCP,hCX,hEc,_,hInd,hC⟩ :=
      odd_three_center_candidates G P XP w hP hXP (Or.inl hXP1) hDegP hEN
    have hC8 : 8≤C.card := by have he := hEc hXP1; omega
    have hpC : p∉C := fun h=>Finset.disjoint_left.mp hCX h hpXP
    let A := Q∪({x,y}:Finset V)
    let R := Q\({w}∪(∅:Finset V))
    let D := R.filter (fun v=>((cutNbrs G v)\A).card=3)
    let B := R∩XQ
    have hB : B⊆R := inter_subset_left
    have hBc := (card_le_card (show B⊆XQ from inter_subset_right)).trans_eq hXQc
    have hwQ' := (mem_sdiff.mp hwQ).1
    have hR12 : R.card=12 := by change (Q\({w}∪(∅:Finset V))).card=_; rw [union_empty,
      card_sdiff_of_subset (singleton_subset_iff.mpr hwQ'),hQ,card_singleton]
    have hKill : Disjoint (cutNbrs G x) C := Finset.disjoint_left.mpr (by
      intro u hu h
      have hux : u∈XP := hXPxEq.symm ▸ mem_inter.mpr ⟨hu,hCP h⟩
      exact Finset.disjoint_left.mp hCX h hux)
    have hIndA : Disjoint Q {x,y} := hQM.mono_right hMobile
    have hCost : (∑ v∈D,(((cutNbrs G v)\A)∩C).card.choose 2)≤R.card+2*B.card := by
      apply odd_three_budget_sum D R B _ hB
      intro v hv
      obtain ⟨hvR,h3⟩ := mem_filter.mp hv
      have hvQ := (mem_sdiff.mp hvR).1
      have hI : (((cutNbrs G v)\A)∩C).card≤3 :=
        (card_le_card inter_subset_left).trans_eq h3
      by_cases heB : v∈B
      · rw [if_pos heB]
        exact (Nat.choose_le_choose 2 hI).trans_eq (by decide)
      rw [if_neg heB,if_pos hvR]
      have hvs : v∈Q\XQ := mem_sdiff.mpr ⟨hvQ,fun he=>heB (mem_inter.mpr ⟨hvR,he⟩)⟩
      have hv6 := hRank6 v (hQH _ hvQ) (fun he=>Finset.disjoint_left.mp hPQ hrP (he ▸ hvQ))
        (Finset.disjoint_left.mp hQM hvQ)
      have hc2 : (((cutNbrs G v)\A)∩C).card≤2 := by
        by_contra h
        have hEq : ((cutNbrs G v)\A)∩C=(cutNbrs G v)\A :=
          eq_of_subset_of_card_le inter_subset_left (by omega)
        have hO : (cutNbrs G v)\A⊆C := fun u hu=>(mem_inter.mp (hEq.symm ▸ hu)).2
        have h4 := odd_three_full_candidate_row_rank G v x y Q C hxy hIndA hO h3 hInd (hDegQ v hvs)
          (fun hh=> (inter_subset_inter Subset.rfl hMobile).trans (hQS v hvs hh))
          hKill ((card_le_card (inter_subset_inter Subset.rfl hCP)).trans_eq hyP)
        omega
      exact (Nat.choose_le_choose 2 hc2).trans_eq (by decide)
    have h28 := Nat.choose_le_choose 2 hC8
    change 28≤C.card.choose 2 at h28
    have hNum : (∑ v∈D,(((cutNbrs G v)\A)∩C).card.choose 2)+1<C.card.choose 2 := by omega
    have hPdis : Disjoint P (Q∪({y,x}:Finset V)) := by
      rw [pair_comm]
      exact disjoint_union_right.mpr ⟨hPQ,hPM.mono_right hMobile⟩
    exact odd_three_terminal_pair_budget G Q P C ∅ t y x w hF
      (by rw [pair_comm]; exact hTarget Q hQ hQM) hwQ' hPdis hCP
      (by rw [pair_comm]; exact hTnot Q hQM) (fun he=>Finset.disjoint_left.mp hPM he htM)
      (by simpa only [D,R,A,pair_comm y x] using hNum)
      (fun v hv=>by rw [pair_comm]; exact hRowQ _ (mem_sdiff.mp hv).1)
      hyP hyt hxt ⟨p,mem_sdiff.mpr ⟨(mem_inter.mp hpN).2,hpC⟩,mem_cutNbrs.mp (mem_inter.mp hpN).1⟩
      (fun v hv=>by
        obtain ⟨hvW,u,hu,hvu⟩ := hC v hv
        exact ⟨hvW,u,mem_sdiff.mpr ⟨hXP hu,fun he=>Finset.disjoint_left.mp hCX he hu⟩,hvu⟩)
      (fun v hv=>(notMem_empty _ hv).elim)

#print axioms odd_three_total_nonadjacent_projected_frame_impossible

end Wowii384b.Kernel
