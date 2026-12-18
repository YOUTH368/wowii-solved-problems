  intro h
  have h1 := mem_lowTwo.mp hv
  have h2 := mem_highVertices.mp h
  omega

theorem p_not_side (j : Bool) : f.p∉f.side j := fun h =>
  low_not_high f.lowP (f.side_high h)

theorem row_equality (j : Bool) {v : V} (hv : v∈f.side j) :
    (cutNbrs G v)\f.baseline j = (cutNbrs G v)\f.side j := by
  by_cases hj : j=f.large
  · simp [baseline,hj]
  · have hj' := Bool.eq_not_of_ne hj
    have hNo : ¬G.Adj v f.p := by
      intro h
      have he := mem_cutNbrs.mpr h.symm
      rw [f.nbrP,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact low_not_high f.lowQ (f.side_high hv)
      · exact Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA (hj' ▸ hv)
    rw [baseline,if_neg hj]
    ext z
    simp only [mem_sdiff,mem_insert,not_or]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,
      fun h=>⟨h.1,fun he=>hNo (he ▸ mem_cutNbrs.mp h.1),h.2⟩⟩

theorem baseline_card (j : Bool) : (f.baseline j).card=15 := by
  by_cases hj : j=f.large
  · subst j
    simpa [baseline,side] using f.sizeA
  · have he := Bool.eq_not_of_ne hj
    rw [baseline,if_neg hj,card_insert_of_notMem (f.p_not_side j),he,f.sideB_card]

theorem baseline_omit (j : Bool) : CanOmit G (f.baseline j) := by
  by_cases hj : j=f.large
  · simpa [baseline,hj,side] using highSide_omit G f.color f.maximum j
  · have he := Bool.eq_not_of_ne hj
    rw [baseline,if_neg hj,he]
    exact f.smallBaseline

theorem extra_is_p {j : Bool} {v : V} (hv : v∈f.baseline j) (hNot : v∉f.side j) :
    j≠f.large ∧ v=f.p := by
  by_cases hj : j=f.large
  · exact (hNot (by simpa [baseline,hj] using hv)).elim
  · have h : v=f.p ∨ v∈f.side j := by simpa [baseline,hj] using hv
    exact ⟨hj,h.resolve_right hNot⟩

theorem extra_has_row_two {j : Bool} (hj : j≠f.large) :
    ((cutNbrs G f.p)\f.baseline j).card=2 := by
  have hj' := Bool.eq_not_of_ne hj
  have hqp : f.q≠f.p := f.pq.ne.symm
  have hqs : f.q≠f.hs := fun e=>low_not_high f.lowQ (e ▸ f.side_high f.supportA)
  have hsp : f.hs≠f.p := fun e=>low_not_high f.lowP (e ▸ f.side_high f.supportA)
  have hqB : f.q∉f.side j := fun h=>low_not_high f.lowQ (f.side_high h)
  have hsB : f.hs∉f.side j :=
    fun h=>Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA (hj' ▸ h)
  have hEq : (cutNbrs G f.p)\f.baseline j = {f.q,f.hs} := by
    rw [f.nbrP,baseline,if_neg hj]
    ext v
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or]
    constructor
    · exact And.left
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,hqp,hqB⟩
      · exact ⟨Or.inr rfl,hsp,hsB⟩
  rw [hEq]
  simp [hqs]

theorem exceptional_sub (j : Bool) : f.exceptional j⊆f.side j := by
  apply union_subset
  · by_cases hj : j=f.large
    · rw [if_pos hj,hj]
      exact singleton_subset_iff.mpr f.supportA
    · rw [if_neg hj]
      exact empty_subset _
  · exact biUnion_subset.mpr (fun _ _ => inter_subset_right)

theorem fragile_spec {j : Bool} {v : V} (hv : v∈f.fragile j) :
    (cutNbrs G v).card=3 ∧ (triangleCount G v=2 ∨ triangleCount G v=3) ∧
      cutNbrs G v⊆highVertices G := by
  have H := (odd_order33_t31_h29_adjacent_low_fragile_budgets G f.conn f.shape f.n f.h f.t f.fail
    f.color f.maximum f.large f.sizeA f.lowP f.lowQ f.pq).2
  by_cases hj : j=f.large
  · exact H v (mem_union_left _ (hj ▸ hv))
  · have he := Bool.eq_not_of_ne hj
    exact H v (mem_union_right _ (he ▸ hv))

theorem fragile_card (j : Bool) : f.allFragile.card=(f.fragile j).card+(f.fragile (!j)).card := by
  have hDis : Disjoint (f.fragile f.large) (f.fragile (!f.large)) :=
    (f.side_disjoint f.large).mono (filter_subset _ _) (filter_subset _ _)
  change (f.fragile f.large ∪ f.fragile (!f.large)).card=_
  rw [card_union_of_disjoint hDis]
  by_cases hj : j=f.large
  · rw [hj]
  · rw [Bool.eq_not_of_ne hj,Bool.not_not,Nat.add_comm]

theorem fragile_budget : f.allFragile.card≤2 :=
  (odd_order33_t31_h29_adjacent_low_fragile_budgets G f.conn f.shape f.n f.h f.t f.fail
    f.color f.maximum f.large f.sizeA f.lowP f.lowQ f.pq).1

theorem fragile_cross_card {j : Bool} {v : V} (hv : v∈f.fragile j) :
    (cutNbrs G v∩f.side (!j)).card=2 := by
  have hEq : cutNbrs G v∩f.side (!j)=cutNbrs G v\f.side j := by
    ext w
    rw [mem_inter,mem_sdiff]
    exact ⟨fun ⟨hn,hB⟩=>⟨hn,fun hA=>Finset.disjoint_left.mp (f.side_disjoint j) hA hB⟩,
      fun ⟨hn,hA⟩ => ⟨hn,(mem_union.mp ((f.side_union j).symm ▸ (f.fragile_spec hv).2.2 hn)).resolve_left hA⟩⟩
  rw [hEq]
  exact (mem_filter.mp hv).2

theorem exceptional_card (j : Bool) :
    (f.exceptional j).card≤(if j=f.large then 1 else 0)+2*(f.fragile (!j)).card := by
  have hFirst : (if j=f.large then ({f.hs}:Finset V) else ∅).card=(if j=f.large then 1 else 0) := by
    split <;> simp
  have hSecond : ((f.fragile (!j)).biUnion (fun w=>cutNbrs G w∩f.side j)).card ≤ 2*(f.fragile (!j)).card := by
    apply card_biUnion_le.trans
    rw [sum_const_nat (m:=2) (fun w hw=>by simpa only [Bool.not_not] using f.fragile_cross_card hw)]
    omega
  have h := card_union_le (if j=f.large then ({f.hs}:Finset V) else ∅)
    ((f.fragile (!j)).biUnion (fun w=>cutNbrs G w∩f.side j))
  change (f.exceptional j).card≤_ at h
  omega

theorem no_opposite_fragile_neighbor {j : Bool} {v : V}
    (hv : v∈f.side j) (hReg : v∉f.exceptional j)
    {w : V} (hw : w∈f.fragile (!j)) : ¬G.Adj w v := by
  intro had
  exact hReg (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hv⟩⟩))

theorem regular_internal_le_one {j : Bool} {v : V}
    (hv : v∈f.side j) (hReg : v∉f.exceptional j) :
    (cutNbrs G v∩f.side j).card≤1 := by
  have hAs : (f.side f.large).card+1=((countSet G).card+1)/2 := by
    change (highSide G f.color f.large).card+1=_
    rw [f.sizeA,f.t]
  have hBs : (f.side (!f.large)).card+2=((countSet G).card+1)/2 := by
    rw [f.sideB_card,f.t]
  obtain ⟨hA,hB⟩ := odd_paired_two_baseline_regular_internal_le_one G f.color f.maximum f.large hAs hBs f.fail
    f.lowP f.lowQ f.supportA f.nbrP f.smallBaseline
  by_cases hj : j=f.large
  · subst j
    have hvs : v≠f.hs := by
      intro he
      subst v
      exact hReg (mem_union_left _ (by simp))
    exact hA v hv hvs (fun _ hw=>f.no_opposite_fragile_neighbor hv hReg hw)
  · have he := Bool.eq_not_of_ne hj
    have hv' : v∈f.side (!f.large) := he ▸ hv
    have hReg' : v∉f.exceptional (!f.large) := he ▸ hReg
    rw [he]
    exact hB v hv' (fun _ hw=>f.no_opposite_fragile_neighbor hv' hReg' (by
      change _ ∈ oddEffectiveFragile G f.color (!(!f.large))
      simpa only [Bool.not_not] using hw))

theorem linked_spec {j : Bool} {v w : V} (hw : w∈f.linked j v) :
    G.Adj v w ∧ w∈f.side j ∧ w∉f.exceptional j ∧ (cutNbrs G w∩f.side j).Nonempty := by
  obtain ⟨hN,hReg,hMate⟩ := mem_filter.mp hw
  exact ⟨mem_cutNbrs.mp (mem_inter.mp hN).1,(mem_inter.mp hN).2,hReg,hMate⟩

end OddPairedBranchFrame
end Wowii384b.Kernel


namespace Wowii384b.Kernel
namespace OddPairedBranchFrame
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : OddPairedBranchFrame G)

theorem opposite_disjoint_baseline (j : Bool) : Disjoint (f.baseline j) (f.side (!j)) := by
  by_cases hj : j=f.large
  · rw [baseline,if_pos hj]; exact f.side_disjoint j
  · rw [baseline,if_neg hj]
    apply Finset.disjoint_left.mpr
    intro v h hv
    rcases mem_insert.mp h with rfl|h
    · exact f.p_not_side (!j) hv
    · exact Finset.disjoint_left.mp (f.side_disjoint j) h hv

theorem linked_double_budget (j : Bool) {v : V} (hv : v∈f.side j) :
    2*(f.linked (!j) v).card.choose 2+3*f.allFragile.card ≤
      2*((f.linked (!j) v).card/2)+9+3*(f.exceptional j).card := by
  classical
  let A := f.baseline j
  let R := f.linked (!j) v
  let E := f.exceptional j
  let F := f.allFragile
  have hx : v∈A := by unfold A baseline; split <;> simp [hv]
  have hAR : Disjoint A R :=
    (f.opposite_disjoint_baseline j).mono_right (fun _ hr => (f.linked_spec hr).2.1)
  have hPar (r : V) (hr : r∈R) : ∃ p, p∉A ∧ G.Adj r p := by
    obtain ⟨w,hw⟩ := (f.linked_spec hr).2.2.2
    exact ⟨w,fun h=>Finset.disjoint_left.mp (f.opposite_disjoint_baseline j) h (mem_inter.mp hw).2,
      mem_cutNbrs.mp (mem_inter.mp hw).1⟩
  have hNoF (w : V) (hw : w∈A) (h2 : ((cutNbrs G w)\A).card=2)
      (r : V) (hr : r∈R) : ¬G.Adj w r := by
    by_cases hwS : w∈f.side j
    · rw [f.row_equality j hwS] at h2
      exact f.no_opposite_fragile_neighbor (f.linked_spec hr).2.1 (f.linked_spec hr).2.2.1
        (by
          change w∈oddEffectiveFragile G f.color (!(!j))
          rw [Bool.not_not]
          exact mem_filter.mpr ⟨hwS,h2⟩)
    · obtain ⟨hj,he⟩ := f.extra_is_p hw hwS
      subst w
      intro hadj
      have hd := mem_cutNbrs.mpr hadj
      rw [f.nbrP,mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact low_not_high f.lowQ (f.side_high (f.linked_spec hr).2.1)
      · have hOther : (!j)=f.large := by rw [Bool.eq_not_of_ne hj,Bool.not_not]
        exact (f.linked_spec hr).2.2.1 (mem_union_left _ (by simp [hOther]))
  have hRowSide (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) : w∈f.side j := by
    by_contra hn
    obtain ⟨hj,he⟩ := f.extra_is_p hw hn
    subst w
    have he' := f.extra_has_row_two hj
    change ((cutNbrs G f.p)\f.baseline j).card=3 at h3
    omega
  have hRowH (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) : w∈highVertices G :=
    f.side_high (hRowSide w hw h3)
  have hRowF (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) : w∉F := by
    intro hh
    have hSide := hRowSide w hw h3
    rw [f.row_equality j hSide] at h3
    have hEq : F=f.fragile j∪f.fragile (!j) := by
      by_cases he : j=f.large
      · rw [he]; rfl
      · rw [Bool.eq_not_of_ne he,Bool.not_not,union_comm]; rfl
    rw [hEq] at hh
    rcases mem_union.mp hh with h|h
    · have ht := (mem_filter.mp h).2
      change ((cutNbrs G w)\f.side j).card=2 at ht
      omega
    · exact Finset.disjoint_left.mp (f.side_disjoint j) hSide (mem_filter.mp h).1
  have hRowD (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) (hE : w∉E) :
      (cutNbrs G w).card≤4 := by
    have hSide := hRowSide w hw h3
    rw [f.row_equality j hSide] at h3
    have hD := f.regular_internal_le_one hSide hE
    have hB := card_sdiff_add_card_inter (cutNbrs G w) (f.side j)
    omega
  have hFH : F⊆highVertices G := fun _ hw =>
    (mem_union.mp hw).elim (fun h=>f.side_high (mem_filter.mp h).1) (fun h=>f.side_high (mem_filter.mp h).1)
  have hFT (w : V) (hw : w∈F) : triangleCount G w=2 ∨ triangleCount G w=3 :=
    (mem_union.mp hw).elim (fun h=>(f.fragile_spec h).2.1) (fun h=>(f.fragile_spec h).2.1)
  have hMatch (w : V) (hw : w∈R) : (cutNbrs G w∩R).card≤1 := by
    have h := f.regular_internal_le_one (f.linked_spec hw).2.1 (f.linked_spec hw).2.2.1
    exact (card_le_card (fun _ he=>mem_inter.mpr ⟨(mem_inter.mp he).1,(f.linked_spec (mem_inter.mp he).2).2.1⟩)).trans h
  have hN := f.n
  have hH := f.h
  have hT := f.t
  exact odd_linked_double_with_canonical_weight G f.shape (by omega) (by omega) A R E F
    (f.baseline_omit j) (by rw [f.baseline_card j,f.t]) f.fail v hx hAR hPar
    (fun _ hr => (f.linked_spec hr).1) hNoF hRowH hRowF hRowD hFH hFT hMatch

theorem linked_cap (j : Bool) {v : V} (hv : v∈f.side j)
    (n lim : ℕ) (hNum : ∀ r : Fin 16, 2*r.val.choose 2 ≤ 2*(r.val/2)+n → r.val≤lim)
    (hBud : 9+3*(f.exceptional j).card≤n+3*f.allFragile.card) :
    (f.linked (!j) v).card≤lim := by
  classical
  have hR := (card_le_card (show f.linked (!j) v⊆f.side (!j) from fun _ r => (f.linked_spec r).2.1)).trans
    (f.side_card_le_fifteen (!j))
  have hW := f.linked_double_budget j hv
  apply hNum ⟨(f.linked (!j) v).card,by omega⟩
  change 2*(f.linked (!j) v).card.choose 2≤2*((f.linked (!j) v).card/2)+n
  omega

end OddPairedBranchFrame

end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_paired_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem odd_paired_restricted_common (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  rw [inter_right_comm,odd_paired_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,odd_paired_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem odd_paired_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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

private theorem odd_paired_triangleFamily_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

namespace OddPairedBranchFrame
variable {G : SimpleGraph V} (f : OddPairedBranchFrame G)

theorem regular_low_cost (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) :
    (∑ z∈cutNbrs G v\highVertices G, ((cutNbrs G z).card-1))≤1 := by
  classical
  have hN := f.n
  have hH := f.h
  have hT := f.t
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hCard,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G = ({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq.ne,f.lp.symm,f.lq.symm]; omega)
  have hVS : v≠f.hs := by
    intro he
    by_cases hj : j=f.large
    · apply hReg
      exact mem_union_left _ (by simp [hj,he])
    · have he' := Bool.eq_not_of_ne hj
      exact Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA (he ▸ (he' ▸ hv))
  have hNoP : ¬ G.Adj v f.p := by
    intro h
    have he := mem_cutNbrs.mpr h.symm
    rw [f.nbrP,mem_insert,mem_singleton] at he
    exact he.elim (fun e=>low_not_high f.lowQ (e ▸ f.side_high hv)) hVS
  have hNoQ : ¬ G.Adj v f.q := by
    intro h
    have he := mem_cutNbrs.mpr h.symm
    rw [f.nbrQ,mem_insert,mem_singleton] at he
    exact he.elim (fun e=>low_not_high f.lowP (e ▸ f.side_high hv)) hVS
  let N := cutNbrs G v\highVertices G
  let P := N.filter (fun w => 0<(cutNbrs G w).card-1)
  have hP (u : V) (hu : u∈P) : u=f.l := by
    obtain ⟨huN,hp⟩ := mem_filter.mp hu
    obtain ⟨huAdj,huHigh⟩ := mem_sdiff.mp huN
    rcases hCover u with h|h|h
    · exact (huHigh h).elim
    · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
      rcases h with h|h|h
      · exact (hNoP (h ▸ mem_cutNbrs.mp huAdj)).elim
      · exact (hNoQ (h ▸ mem_cutNbrs.mp huAdj)).elim
      · exact h
    · rw [h,hZ,card_singleton] at hp
      omega
  have hPC : P.card≤1 := (card_le_card (show P⊆{f.l} from fun u hu=>mem_singleton.mpr (hP u hu))).trans_eq (card_singleton _)
  have hPE : (∑ u∈P,((cutNbrs G u).card-1)) ≤ P.card := by
    calc
      _ ≤ ∑ _u∈P,1 := sum_le_sum (fun u hu => by rw [hP u hu,mem_lowTwo.mp f.lowL])
      _ = _ := by rw [sum_const_nat (m:=1) (fun _ _ => rfl),mul_one]
  have hEq : (∑ u∈N,((cutNbrs G u).card-1)) = ∑ u∈P,((cutNbrs G u).card-1) := by
    rw [show P=N.filter (fun u=>0<(cutNbrs G u).card-1) from rfl,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : 0<(cutNbrs G u).card-1
    · rw [if_pos h]
    · rw [if_neg h]; omega
  change (∑ u∈N,((cutNbrs G u).card-1))≤1
  rw [hEq]
  exact hPE.trans hPC

theorem regular_triangle_cap (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (k : ℕ)
    (hCommon : ∀ a∈f.side j,G.Adj v a → ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤k) :
    triangleCount G v ≤ (adjacentPairFamily G (cutNbrs G v∩f.side (!j))).card+k+1 := by
  classical
  let H := highVertices G
  let J := highRestrictionGraph G H
  let A := f.side j
  let B := f.side (!j)
  have hAH : A⊆H := fun _ h=>f.side_high h
  have hBH : B⊆H := fun _ h=>f.side_high h
  have hvH := hAH hv
  have hLow := f.regular_low_cost j hv hReg
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hA := f.regular_internal_le_one hv hReg
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT=>by
      change T∈triangleFamily (highRestrictionGraph G H) v at hT
      rw [f.side_union j]
      exact (erase_subset _ _).trans (odd_paired_triangleFamily_subset G H hT))
    (by rw [odd_paired_restricted_cut_inter G H A v hvH hAH]; exact hA)
    (fun a ha had=>by
      rw [odd_paired_restricted_common G H B v a hvH (hAH ha) hBH]
      exact hCommon a ha had.1)
  change triangleCount J v≤(adjacentPairFamily J (cutNbrs J v∩B)).card+k at hGeom
  rw [odd_paired_restricted_cut_inter G H B v hvH hBH,
    odd_paired_adjacentPairs_restricted G H _ (fun _ hh=>hBH (mem_inter.mp hh).2)] at hGeom
  change triangleCount G v≤triangleCount J v+_ at hLoss
  exact hLoss.trans (Nat.add_le_add hGeom hLow)

theorem regular_triangle_linked_cap (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (k : ℕ)
    (hCommon : ∀ a∈f.side j,G.Adj v a → ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤k) :
    triangleCount G v≤(f.linked (!j) v).card+(f.exceptional (!j)).card.choose 2+k+1 := by
  classical
  let S := cutNbrs G v∩f.side (!j)
  let K := f.exceptional (!j)
  let R := f.linked (!j) v
  have h := f.regular_triangle_cap j hv hReg k hCommon
  have hCharge : (adjacentPairFamily G S).card≤R.card+K.card.choose 2 := by
    apply adjacentPairFamily_card_le_charge G S K R
    · intro r hr hR
      have hDeg := f.regular_internal_le_one (mem_inter.mp hr).2 hR
      exact (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp hu).1,
        (mem_inter.mp (mem_inter.mp hu).2).2⟩)).trans hDeg
    · intro r hr hR hN
      obtain ⟨u,hu⟩ := hN
      exact mem_filter.mpr ⟨hr,hR,⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,
        (mem_inter.mp (mem_inter.mp hu).2).2⟩⟩⟩
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right hCharge _) _)

include f in
theorem high_cap_outside_exception (E : Finset V) (k : ℕ) (hk : 1≤k)
    (hCap : ∀ v∈highVertices G, v∉E → triangleCount G v≤k) : 30≤k+E.card := by
  classical
  let R := (highVertices G).filter (fun v => triangleCount G v≤k)
  have hR : R.card≤k-1 := odd_canonical_high_cutoff_light_card G f.shape
    (by have hN:=f.n; have hH:=f.h; omega) (by have hH:=f.h; have hT:=f.t; omega) k
  have hSub : highVertices G⊆R∪E := by
    intro v hv
    by_cases he : v∈E
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,hCap v hv he⟩)
  have h2 := (card_le_card hSub).trans (card_union_le _ _)
  have hH:=f.h
  omega

end OddPairedBranchFrame
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddPairedBranchFrame
variable {G : SimpleGraph V} (f : OddPairedBranchFrame G)

def pairedRadius (n : ℕ) : ℕ :=
  if n≥16 then 5 else if n≥8 then 4 else if n≥4 then 3 else 2

theorem pairedRadius_valid :
    ∀ n : Fin 19, ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+n.val → r.val≤pairedRadius n.val := by
  decide +kernel

private theorem paired_default_numeric :
    ∀ x y : Fin 3, x.val+y.val≤2 → (x.val≠0 ∨ y.val≠2) →
      max (pairedRadius (12+3*y.val-3*x.val)+(2*x.val).choose 2+15)
        (pairedRadius (9+3*x.val-3*y.val)+(1+2*y.val).choose 2+16) +
        (1+2*y.val+2*x.val) < 30 := by
  decide +kernel

theorem linked_B_radius {v : V} (hv : v∈f.side f.large) :
    (f.linked (!f.large) v).card ≤
      pairedRadius (12+3*(f.fragile (!f.large)).card-3*(f.fragile f.large).card) := by
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let n := 12+3*y-3*x
  change (f.linked (!f.large) v).card≤pairedRadius n
  have hFB := f.fragile_budget
  rw [f.fragile_card f.large] at hFB
  change x+y≤2 at hFB
  have hn : n<19 := by dsimp [n]; omega
  have hE := f.exceptional_card f.large
  rw [if_pos rfl] at hE
  change (f.exceptional f.large).card≤1+2*y at hE
  apply f.linked_cap f.large hv n (pairedRadius n) (pairedRadius_valid ⟨n,hn⟩)
  rw [f.fragile_card f.large]
  change _≤n+3*(x+y)
  dsimp [n]
  omega

theorem linked_A_radius {v : V} (hv : v∈f.side (!f.large)) :
    (f.linked f.large v).card ≤
      pairedRadius (9+3*(f.fragile f.large).card-3*(f.fragile (!f.large)).card) := by
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let n := 9+3*x-3*y
  change (f.linked f.large v).card≤pairedRadius n
  have hFB := f.fragile_budget
  rw [f.fragile_card f.large] at hFB
  change x+y≤2 at hFB
  have hn : n<19 := by dsimp [n]; omega
  have hE := f.exceptional_card (!f.large)
  have hNe : (!f.large) ≠ f.large := by cases f.large <;> decide
  rw [if_neg hNe,Bool.not_not,zero_add] at hE
  change (f.exceptional (!f.large)).card≤2*x at hE
  have hNum := f.linked_cap (!f.large) hv n (pairedRadius n) (pairedRadius_valid ⟨n,hn⟩)
  rw [Bool.not_not] at hNum
  apply hNum
  rw [f.fragile_card f.large]
  change _≤n+3*(x+y)
  dsimp [n]
  omega

theorem high_common_le_other_side_size (j : Bool) (v a : V) :
    ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤(f.side (!j)).card :=
  card_le_card inter_subset_right

theorem default_impossible
    (hDefault : (f.fragile f.large).card≠0 ∨ (f.fragile (!f.large)).card≠2) : False := by
  classical
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let nA := 12+3*y-3*x
  let nB := 9+3*x-3*y
  let E := f.exceptional f.large ∪ f.exceptional (!f.large)
  let capA := pairedRadius nA+(2*x).choose 2+15
  let capB := pairedRadius nB+(1+2*y).choose 2+16
  let k := max capA capB
  have hFB := f.fragile_budget
  rw [f.fragile_card f.large] at hFB
  change x+y≤2 at hFB
  have hNe : (!f.large)≠f.large := by cases f.large <;> decide
  have hEA := f.exceptional_card f.large
  rw [if_pos rfl] at hEA
  have hEB := f.exceptional_card (!f.large)
  rw [if_neg hNe,Bool.not_not,zero_add] at hEB
  change (f.exceptional f.large).card≤1+2*y at hEA
  change (f.exceptional (!f.large)).card≤2*x at hEB
  have hE : E.card≤1+2*y+2*x := (card_union_le _ _).trans (by omega)
  have hR1 (v : V) (hv : v∈f.side f.large) (hReg : v∉f.exceptional f.large) : triangleCount G v≤capA := by
    have h := f.regular_triangle_linked_cap f.large hv hReg 14 (fun a _ _=>by
      rw [←f.sideB_card]; exact f.high_common_le_other_side_size f.large v a)
    have hR := f.linked_B_radius hv
    have hCE := Nat.choose_le_choose 2 hEB
    change (f.linked (!f.large) v).card≤pairedRadius nA at hR
    dsimp [capA]
    omega
  have hR2 (v : V) (hv : v∈f.side (!f.large)) (hReg : v∉f.exceptional (!f.large)) : triangleCount G v≤capB := by
    have h := f.regular_triangle_linked_cap (!f.large) hv hReg 15 (fun a _ _=>by
      have hC := f.high_common_le_other_side_size (!f.large) v a
      rw [Bool.not_not] at hC ⊢
      exact hC.trans_eq f.sizeA)
    rw [Bool.not_not] at h
    have hR := f.linked_A_radius hv
    have hCE := Nat.choose_le_choose 2 hEA
    change (f.linked f.large v).card≤pairedRadius nB at hR
    dsimp [capB]
    omega
  have hk : 1≤k := (show 1≤capA by dsimp [capA]; omega).trans (le_max_left _ _)
  have hPacking := f.high_cap_outside_exception E k hk (by
    intro v hv hNot
    rw [←f.side_union f.large] at hv
    rcases mem_union.mp hv with h|h
    · exact (hR1 v h (fun he=>hNot (mem_union_left _ he))).trans (le_max_left _ _)
    · exact (hR2 v h (fun he=>hNot (mem_union_right _ he))).trans (le_max_right _ _))
  have hNum := paired_default_numeric ⟨x,by omega⟩ ⟨y,by omega⟩
  change x+y≤2 → (x≠0 ∨ y≠2) → k+(1+2*y+2*x)<30 at hNum
  exact (Nat.not_lt_of_ge (hPacking.trans (Nat.add_le_add_left hE k))) (hNum hFB hDefault)

end OddPairedBranchFrame

end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddPairedBranchFrame
variable {G : SimpleGraph V} (f : OddPairedBranchFrame G)

theorem special_impossible (hx0 : (f.fragile f.large).card=0)
    (hy2 : (f.fragile (!f.large)).card=2) : False := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let FB := f.fragile (!f.large)
  let I := (A\EA).filter (fun v => (cutNbrs G v∩A).card=0)
  let L := (A\EA).filter (fun v => (cutNbrs G v∩A).Nonempty)
  have hEA : EA.card≤5 := by
    have h := f.exceptional_card f.large
    rw [if_pos rfl,hy2] at h
    exact h
  have hEB : EB=∅ := by
    have h := f.exceptional_card (!f.large)
    have hNe : (!f.large)≠f.large := by cases f.large <;> decide
    rw [if_neg hNe,Bool.not_not,hx0] at h
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hBc (v : V) (hv : v∈B) : (f.linked f.large v).card≤2 := by
    simpa [hx0,hy2,pairedRadius] using f.linked_A_radius hv
  have hAc (v : V) (hv : v∈A) : (f.linked (!f.large) v).card≤5 := by
    simpa [hx0,hy2,pairedRadius] using f.linked_B_radius hv
  have hFB2 : FB.card = 2 := hy2
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<FB.card)
  have hzB : z∈B := (mem_filter.mp hz).1
  have hRegB (v : V) (hv : v∈B) : (cutNbrs G v∩B).card≤1 :=
    f.regular_internal_le_one hv (by rw [show f.exceptional (!f.large)=∅ from hEB]; exact notMem_empty _)
  have hILight (v : V) (hv : v∈I) : triangleCount G v≤7 := by
    let Y := cutNbrs G v∩B
    obtain ⟨hvA,hvE⟩ := mem_sdiff.mp (mem_filter.mp hv).1
    have hNoZ := f.no_opposite_fragile_neighbor hvA hvE hz
    have hY : Y ⊆ B.erase z := by
      intro w hw
      obtain ⟨hN,hwB⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨fun e=>hNoZ (e ▸ (mem_cutNbrs.mp hN).symm),hwB⟩
    have hYC := card_le_card hY
    rw [card_erase_of_mem hzB,f.sideB_card] at hYC
    have hMatch (w : V) (hw : w∈Y) : (cutNbrs G w∩Y).card≤1 :=
      (card_le_card (show cutNbrs G w∩Y⊆cutNbrs G w∩B from
        fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (mem_inter.mp h).2).2⟩)).trans
        (hRegB w (mem_inter.mp hw).2)
    have hE := adjacent_pairs_card_le_half G Y hMatch
    have hInt : cutNbrs G v∩A=∅ := card_eq_zero.mp (mem_filter.mp hv).2
    have hT := f.regular_triangle_cap f.large hvA hvE 0 (by
      intro a ha hadj
      have h : a∈cutNbrs G v∩A := mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,ha⟩
      rw [hInt] at h
      exact (notMem_empty _ h).elim)
    change triangleCount G v≤(adjacentPairFamily G Y).card+0+1 at hT
    omega
  have hIC : I.card≤4 := by
    have hDis : Disjoint I FB := (f.side_disjoint f.large).mono
      ((filter_subset _ _).trans sdiff_subset) (filter_subset _ _)
    have hSub : I∪FB ⊆ (highVertices G).filter (fun v=>triangleCount G v≤7) := by
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact mem_filter.mpr ⟨f.side_high (mem_sdiff.mp (mem_filter.mp h).1).1,hILight v h⟩
      · have ht := (f.fragile_spec h).2.1
        exact mem_filter.mpr ⟨f.side_high (mem_filter.mp h).1,by omega⟩
    have hH := f.h
    have hN := f.n
    have hT := f.t
    have h := (card_le_card hSub).trans (odd_canonical_high_cutoff_light_card G f.shape
      (by omega) (by omega) 7)
    rw [card_union_of_disjoint hDis] at h
    change FB.card=2 at hy2
    omega
  have hAcover : A⊆ EA ∪ I ∪ L := by
    intro v hv
    by_cases hE : v∈EA
    · exact mem_union_left _ (mem_union_left _ hE)
    · have h : v∈A\EA := mem_sdiff.mpr ⟨hv,hE⟩
      by_cases hInt : (cutNbrs G v∩A).Nonempty
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hInt⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,by rw [card_eq_zero]; exact not_nonempty_iff_eq_empty.mp hInt⟩))
  have hCL : 6≤L.card := by
    have hC := (card_le_card hAcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have hA := f.sizeA
    change A.card=15 at hA
    omega
  have hMixed (v a : V) : ((cutNbrs G v∩cutNbrs G a)∩A).card+(L\cutNbrs G v).card≤15 := by
    have hDis : Disjoint ((cutNbrs G v∩cutNbrs G a)∩A) (L\cutNbrs G v) :=
      Finset.disjoint_left.mpr (fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp (mem_inter.mp h1).1).1)
    have hSub : ((cutNbrs G v∩cutNbrs G a)∩A)∪(L\cutNbrs G v)⊆A := by
      intro w hw
      rcases mem_union.mp hw with h|h
      · exact (mem_inter.mp h).2
      · exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
    have h := card_le_card hSub
    rw [card_union_of_disjoint hDis] at h
    exact h.trans_eq f.sizeA
  have hMixedBound (v : V) (hv : v∈B) (a : V) :
      ((cutNbrs G v∩cutNbrs G a)∩A).card≤11 := by
    have hEq : L∩cutNbrs G v=f.linked f.large v := by
      ext w
      simp only [L,linked,mem_inter,mem_filter,mem_sdiff,A,EA]
      tauto
    have hC := card_sdiff_add_card_inter L (cutNbrs G v)
    rw [hEq] at hC
    have h := hMixed v a
    have hBW := hBc v hv
    omega
  have hPcap := f.high_cap_outside_exception (EA∪EB) 24 (by decide) (by
    intro v hv hE
    rw [←f.side_union f.large] at hv
    rcases mem_union.mp hv with hv|hv
    · have h := f.regular_triangle_linked_cap f.large hv (fun h=>hE (mem_union_left _ h)) 14
        (fun a _ _=>by rw [←f.sideB_card]; exact f.high_common_le_other_side_size f.large v a)
      change triangleCount G v≤(f.linked (!f.large) v).card+EB.card.choose 2+14+1 at h
      rw [hEB,card_empty] at h
      have h0 : (0:ℕ).choose 2=0 := by decide
      rw [h0] at h
      have hn := hAc v hv
      omega
    · have h := f.regular_triangle_linked_cap (!f.large) hv (fun h=>hE (mem_union_right _ h)) 11
        (fun a _ _=>by simpa only [Bool.not_not] using hMixedBound v hv a)
      rw [Bool.not_not] at h
      change triangleCount G v≤(f.linked f.large v).card+EA.card.choose 2+11+1 at h
      have hn := hBc v hv
      have h10 := (Nat.choose_le_choose 2 hEA).trans_eq (by decide : (5:ℕ).choose 2=10)
      omega)
  rw [hEB,union_empty] at hPcap
  omega

include f in
theorem impossible : False := by
  by_cases hx : (f.fragile f.large).card=0
  · by_cases hy : (f.fragile (!f.large)).card=2
    · exact f.special_impossible hx hy
    · exact f.default_impossible (Or.inr hy)
  · exact f.default_impossible (Or.inl hx)

end OddPairedBranchFrame

theorem odd_order33_t31_h29_lowTwo_independent
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V=33) (hH : (highVertices G).card=29)
    (hT : (countSet G).card=31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15) :
    ∀ a∈lowTwo G, ∀ b∈lowTwo G, ¬G.Adj a b := by
  intro a ha b hb hab
  obtain ⟨s,w,x,y,hs,hw,hwa,hwb,hx,hy,hsx,haN,hbN,hwN,hBas⟩ :=
    odd_order33_t31_h29_adjacent_low_baseline G hc hShape hN hH hT hF c hMax q hA ha hb hab
  let f : OddPairedBranchFrame G :=
    ⟨hc,hShape,hN,hH,hT,hF,c,hMax,q,hA,a,b,s,w,x,y,ha,hb,hw,hab,hwa,hwb,
      hs,hx,hy,hsx,haN,hbN,hwN,hBas⟩
  exact f.impossible

#print axioms OddPairedBranchFrame.linked_double_budget
#print axioms OddPairedBranchFrame.default_impossible
#print axioms OddPairedBranchFrame.special_impossible
#print axioms odd_order33_t31_h29_lowTwo_independent
end Wowii384b.Kernel
