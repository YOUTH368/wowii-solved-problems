    (h3 : ((cutNbrs G w)\f.baseline j).card=3) : w∈f.side j := by
  by_contra hn
  obtain ⟨hj,hp⟩ := f.baseline_extra hw hn
  have h2 := f.extra_has_row_two hj hp
  omega

theorem original_row_le_three {j : Bool} {w : V} (hw : w∈f.baseline j)
    (h3 : ((cutNbrs G w)\f.baseline j).card=3) : ((cutNbrs G w)\f.side j).card≤3 :=
  (card_le_card (f.small_baseline_nbr_upper hw (f.baseline_row_three_high hw h3))).trans_eq h3

theorem baseline_row_three_tau_le15 {j : Bool} {w : V} (hw : w∈f.baseline j)
    (h3 : ((cutNbrs G w)\f.baseline j).card=3) : triangleCount G w≤15 := by
  have hwS := f.baseline_row_three_high hw h3
  have hRow := f.original_row_le_three hw h3
  have hSub : crossNbrs G f.color w⊆cutNbrs G w\f.side j := by
    intro v hv
    obtain ⟨had,hc⟩ := mem_crossNbrs.mp hv
    exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,fun he =>
      hc ((highSide_mem.mp hwS).2.trans (highSide_mem.mp he).2.symm)⟩
  have hC := (card_le_card hSub).trans hRow
  have hS := maximal_cut_stable G f.color f.maximum w
  have hDeg : (cutNbrs G w).card≤6 := by omega
  exact (triangleCount_le_choose_cutNbrs G w).trans ((Nat.choose_le_choose 2 hDeg).trans (by decide))

theorem linked_double_budget (j : Bool) {v : V} (hv : v∈f.side j)
    (E : Finset V)
    (hE : ∀ w∈f.baseline j, ((cutNbrs G w)\f.baseline j).card=3 →
      w∉E → w∉f.exceptional j) :
    2*(f.linked (!j) v).card.choose 2+3*f.allFragile.card ≤
      2*((f.linked (!j) v).card/2)+9+3*E.card := by
  classical
  let A := f.baseline j
  let R := f.linked (!j) v
  let F := f.allFragile
  -- Choose any retained witness on the baseline; the given high is absent only when it is the repeated support.
  by_cases hIn : v∈A
  · have hAR : Disjoint A R :=
      (f.opposite_disjoint_baseline j).mono_right (fun _ hr => (f.linked_spec hr).2.1)
    have hPar (r : V) (hr : r∈R) : ∃ p, p∉A ∧ G.Adj r p := by
      obtain ⟨w,hw⟩ := (f.linked_spec hr).2.2.2
      exact ⟨w,fun h=>Finset.disjoint_left.mp (f.opposite_disjoint_baseline j) h (mem_inter.mp hw).2,
        mem_cutNbrs.mp (mem_inter.mp hw).1⟩
    have hNoF (w : V) (hw : w∈A) (h2 : ((cutNbrs G w)\A).card=2)
        (r : V) (hr : r∈R) : ¬G.Adj w r := by
      by_cases hwS : w∈f.side j
      · have hLo := row_ge_two (f.side j) (highSide_omit G f.color f.maximum j) w hwS
        have hUp := card_le_card (f.small_baseline_nbr_upper hw hwS)
        change _≤((cutNbrs G w)\A).card at hUp
        have hEq : ((cutNbrs G w)\f.side j).card=2 := by omega
        have hwFrag : w∈f.fragile (!(!j)) := by
          change w∈oddEffectiveFragile G f.color (!(!j))
          rw [Bool.not_not]
          exact mem_filter.mpr ⟨hwS,hEq⟩
        exact f.no_opposite_fragile_neighbor (f.linked_spec hr).2.1 (f.linked_spec hr).2.2.1 hwFrag
      · obtain ⟨hj,he⟩ := f.baseline_extra hw hwS
        let hOpp : (!j)=f.large := by rw [Bool.eq_not_of_ne hj,Bool.not_not]
        have hrS := (f.linked_spec hr).2.1
        have hrReg := (f.linked_spec hr).2.2.1
        have hrA : r∈f.side f.large := hOpp ▸ hrS
        have hrE : r∉f.exceptional f.large := hOpp ▸ hrReg
        have hrX : r≠f.x := by intro e; subst r; exact hrE (mem_union_left _ (by simp))
        have hrU : r≠f.u := by intro e; subst r; exact hrE (mem_union_left _ (by simp))
        have hrY : r≠f.y := fun e=>Finset.disjoint_left.mp (f.side_disjoint f.large) hrA (e.symm ▸ f.yB)
        intro had
        have hN := mem_cutNbrs.mpr had
        rcases he with rfl|rfl
        · rw [f.nbrP,mem_insert,mem_singleton] at hN
          exact hN.elim hrX hrY
        · rw [f.nbrQ,mem_insert,mem_singleton] at hN
          exact hN.elim hrU hrY
    have hFsplit : F=f.fragile j∪f.fragile (!j) := by
      by_cases hj : j=f.large
      · rw [hj]; rfl
      · rw [Bool.eq_not_of_ne hj,Bool.not_not,union_comm]; rfl
    have hRowF (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3)
        (hTouch : ∃ r∈R,G.Adj w r) : w∉F := by
      have hwS := f.baseline_row_three_high hw h3
      rw [hFsplit]
      intro h
      rcases mem_union.mp h with hwF|hwF
      · obtain ⟨r,hr,had⟩ := hTouch
        have hwF' : w∈f.fragile (!(!j)) := by simpa only [Bool.not_not] using hwF
        exact f.no_opposite_fragile_neighbor (f.linked_spec hr).2.1 (f.linked_spec hr).2.2.1 hwF' had
      · exact Finset.disjoint_left.mp (f.side_disjoint j) hwS (mem_filter.mp hwF).1
    have hRowD (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3)
        (_ : ∃ r∈R,G.Adj w r) (hwE : w∉E) : (cutNbrs G w).card≤4 := by
      have hwS := f.baseline_row_three_high hw h3
      have hn := f.original_row_le_three hw h3
      have hD := f.regular_internal_le_one hwS (hE w hw h3 hwE)
      have hB := card_sdiff_add_card_inter (cutNbrs G w) (f.side j)
      omega
    have hMatch (w : V) (hw : w∈R) : (cutNbrs G w∩R).card≤1 := by
      have h := f.regular_internal_le_one (f.linked_spec hw).2.1 (f.linked_spec hw).2.2.1
      exact (card_le_card (fun _ he=>mem_inter.mpr ⟨(mem_inter.mp he).1,(f.linked_spec (mem_inter.mp he).2).2.1⟩)).trans h
    have hN:=f.n
    have hH:=f.h
    have hT:=f.t
    exact odd_active_linked_double_with_canonical_weight G f.shape (by omega) (by omega) A R E F
      (f.baseline_omit j) (by rw [f.baseline_card j,f.t]) f.fail v hIn hAR hPar
      (fun _ hr=>(f.linked_spec hr).1) hNoF (fun w hw h3 _=>f.side_high (f.baseline_row_three_high hw h3))
      hRowF hRowD f.allFragile_high f.allFragile_tau hMatch
  · have hj : j≠f.large := by
      intro e
      subst j
      apply hIn
      change v∈f.baseline f.large
      simpa [baseline] using hv
    have he : v=f.y := by
      by_contra hne
      apply hIn
      change v∈f.baseline j
      rw [baseline,if_neg hj]
      exact mem_union_left _ (mem_erase.mpr ⟨hne,hv⟩)
    subst v
    have hOpp : (!j)=f.large := by rw [Bool.eq_not_of_ne hj,Bool.not_not]
    have hR0 : R=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨had,hrS,hrReg,hrLink⟩ := f.linked_spec hr
      exact f.linked_A_regular_misses_shared (hOpp ▸ hrS) (hOpp ▸ hrReg)
        (hOpp ▸ hrLink) had.symm
    have hF2 := f.fragile_budget
    change F.card≤2 at hF2
    change 2*R.card.choose 2+3*F.card ≤ 2*(R.card/2)+9+3*E.card
    rw [hR0,card_empty]
    simp
    omega

theorem linked_cap (j : Bool) {v : V} (hv : v∈f.side j) (E : Finset V)
    (hE : ∀ w∈f.baseline j, ((cutNbrs G w)\f.baseline j).card=3 →
      w∉E → w∉f.exceptional j)
    (n lim : ℕ) (hNum : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+n → r.val≤lim)
    (hBud : 9+3*E.card≤n+3*f.allFragile.card) : (f.linked (!j) v).card≤lim := by
  have hR := (card_le_card (show f.linked (!j) v⊆f.side (!j) from fun _ r => (f.linked_spec r).2.1)).trans
    (f.side_card_le_fifteen (!j))
  have hW := f.linked_double_budget j hv E hE
  apply hNum ⟨(f.linked (!j) v).card,by omega⟩
  change 2*(f.linked (!j) v).card.choose 2≤2*((f.linked (!j) v).card/2)+n
  omega

end OddRepeatBranchFrame
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_repeat_tri_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem odd_repeat_tri_restricted_common (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  rw [inter_right_comm,odd_repeat_tri_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,odd_repeat_tri_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem odd_repeat_tri_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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

private theorem odd_repeat_tri_triangleFamily_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1


namespace OddRepeatBranchFrame
variable {G : SimpleGraph V} (f : OddRepeatBranchFrame G)

theorem regular_low_cost (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) :
    (∑ z∈cutNbrs G v\highVertices G, ((cutNbrs G z).card-1))≤1 := by
  classical
  have hN := f.n
  have hH := f.h
  have hT := f.t
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨zz,w,hZ,_,hCard,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G = ({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq,f.pl,f.ql]; omega)
  have hVy : v≠f.y := by
    intro he
    subst v
    by_cases hj : j=f.large
    · subst j
      exact Finset.disjoint_left.mp (f.side_disjoint f.large) hv f.yB
    · have he := Bool.eq_not_of_ne hj
      exact hReg (he.symm ▸ f.shared_exceptional)
  let N := cutNbrs G v\highVertices G
  let P := N.filter (fun w => 0<(cutNbrs G w).card-1)
  have hP (u : V) (hu : u∈P) : (u=f.p ∧ v=f.x) ∨ (u=f.q ∧ v=f.u) ∨ (u=f.l ∧ (v=f.v ∨ v=f.z)) := by
    obtain ⟨huN,hp⟩ := mem_filter.mp hu
    obtain ⟨huAdj,huHigh⟩ := mem_sdiff.mp huN
    have he := mem_cutNbrs.mpr (mem_cutNbrs.mp huAdj).symm
    rcases hCover u with h|h|h
    · exact (huHigh h).elim
    · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · rw [f.nbrP,mem_insert,mem_singleton] at he
        exact Or.inl ⟨rfl,he.resolve_right hVy⟩
      · rw [f.nbrQ,mem_insert,mem_singleton] at he
        exact Or.inr (Or.inl ⟨rfl,he.resolve_right hVy⟩)
      · rw [f.nbrL,mem_insert,mem_singleton] at he
        exact Or.inr (Or.inr ⟨rfl,he⟩)
    · rw [h,hZ,card_singleton] at hp
      omega
  have hxz : f.x≠f.z := fun e=>Finset.disjoint_left.mp (f.side_disjoint f.large) f.xA (e.symm ▸ f.zB)
  have huz : f.u≠f.z := fun e=>Finset.disjoint_left.mp (f.side_disjoint f.large) f.uA (e.symm ▸ f.zB)
  have hPC : P.card≤1 := by
    apply card_le_one.mpr
    intro u hu w hw
    rcases hP u hu with ⟨rfl,hvX⟩|⟨rfl,hvU⟩|⟨rfl,hvL⟩ <;>
      rcases hP w hw with ⟨rfl,hwX⟩|⟨rfl,hwU⟩|⟨rfl,hwL⟩
    · rfl
    · exact (f.xu (hvX.symm.trans hwU)).elim
    · exact (hwL.elim (fun e=>f.xv (hvX.symm.trans e)) (fun e=>hxz (hvX.symm.trans e))).elim
    · exact (f.xu (hwX.symm.trans hvU)).elim
    · rfl
    · exact (hwL.elim (fun e=>f.uv (hvU.symm.trans e)) (fun e=>huz (hvU.symm.trans e))).elim
    · exact (hvL.elim (fun e=>f.xv (hwX.symm.trans e)) (fun e=>hxz (hwX.symm.trans e))).elim
    · exact (hvL.elim (fun e=>f.uv (hwU.symm.trans e)) (fun e=>huz (hwU.symm.trans e))).elim
    · rfl
  have hPE : (∑ u∈P,((cutNbrs G u).card-1)) ≤ P.card := by
    calc
      _ ≤ ∑ _u∈P,1 := sum_le_sum (fun u hu => by
        rcases hP u hu with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
        · rw [mem_lowTwo.mp f.lowP]
        · rw [mem_lowTwo.mp f.lowQ]
        · rw [mem_lowTwo.mp f.lowL])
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
      exact (erase_subset _ _).trans (odd_repeat_tri_triangleFamily_subset G H hT))
    (by rw [odd_repeat_tri_restricted_cut_inter G H A v hvH hAH]; exact hA)
    (fun a ha had=>by
      rw [odd_repeat_tri_restricted_common G H B v a hvH (hAH ha) hBH]
      exact hCommon a ha had.1)
  change triangleCount J v≤(adjacentPairFamily J (cutNbrs J v∩B)).card+k at hGeom
  rw [odd_repeat_tri_restricted_cut_inter G H B v hvH hBH,
    odd_repeat_tri_adjacentPairs_restricted G H _ (fun _ hh=>hBH (mem_inter.mp hh).2)] at hGeom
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

end OddRepeatBranchFrame
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddRepeatBranchFrame
variable {G : SimpleGraph V} (f : OddRepeatBranchFrame G)

theorem linked_large_radius {v : V} (hv : v∈f.side f.large) :
    (f.linked (!f.large) v).card ≤ OddPairedBranchFrame.pairedRadius
      (15+3*(f.fragile (!f.large)).card-3*(f.fragile f.large).card) := by
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let n := 15+3*y-3*x
  change (f.linked (!f.large) v).card≤OddPairedBranchFrame.pairedRadius n
  have hFB := f.fragile_budget
  rw [f.fragile_card f.large] at hFB
  change x+y≤2 at hFB
  obtain ⟨u,hu,_⟩ := f.shared_neighbor_fragile
  have hx : 0<x := card_pos.mpr ⟨u,hu⟩
  have hn : n<19 := by dsimp [n]; omega
  have hE := f.exceptional_card f.large
  rw [if_pos rfl] at hE
  change (f.exceptional f.large).card≤2+2*y at hE
  apply f.linked_cap f.large hv (f.exceptional f.large) (fun _ _ _ h=>h) n _
    (OddPairedBranchFrame.pairedRadius_valid ⟨n,hn⟩)
  rw [f.fragile_card f.large]
  change _≤n+3*(x+y)
  dsimp [n]
  omega

theorem linked_small_radius {v : V} (hv : v∈f.side (!f.large)) :
    (f.linked f.large v).card ≤ OddPairedBranchFrame.pairedRadius
      (6+3*(f.fragile f.large).card-3*(f.fragile (!f.large)).card) := by
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let n := 6+3*x-3*y
  let E := (f.exceptional (!f.large)).erase f.y
  change (f.linked f.large v).card≤OddPairedBranchFrame.pairedRadius n
  have hFB := f.fragile_budget
  rw [f.fragile_card f.large] at hFB
  change x+y≤2 at hFB
  obtain ⟨u,hu,_⟩ := f.shared_neighbor_fragile
  have hx : 0<x := card_pos.mpr ⟨u,hu⟩
  have hn : n<19 := by dsimp [n]; omega
  have hE := f.exceptional_card (!f.large)
  have hNe : (!f.large)≠f.large := by cases f.large <;> decide
  rw [if_neg hNe,Bool.not_not,zero_add] at hE
  change (f.exceptional (!f.large)).card≤2*x at hE
  have hE' : E.card≤2*x-1 := by
    rw [show E=(f.exceptional (!f.large)).erase f.y from rfl,card_erase_of_mem f.shared_exceptional]
    omega
  have hyP : f.y∉f.baseline (!f.large) := by
    have hyp : f.y≠f.p := fun e=>f.p_not_side _ (e ▸ f.yB)
    have hyq : f.y≠f.q := fun e=>f.q_not_side _ (e ▸ f.yB)
    rw [baseline,if_neg hNe]
    simp [hyp,hyq]
  have hReg (w : V) (hw : w∈f.baseline (!f.large)) (_ : ((cutNbrs G w)\f.baseline (!f.large)).card=3)
      (hwE : w∉E) : w∉f.exceptional (!f.large) := by
    intro h
    exact hwE (mem_erase.mpr ⟨fun e=>hyP (e ▸ hw),h⟩)
  have hNum := f.linked_cap (!f.large) hv E hReg n _ (OddPairedBranchFrame.pairedRadius_valid ⟨n,hn⟩)
  rw [Bool.not_not] at hNum
  apply hNum
  rw [f.fragile_card f.large]
  change _≤n+3*(x+y)
  dsimp [n]
  omega

private theorem repeat_numeric_caps :
    ∀ x y : Fin 3, 0<x.val → x.val+y.val≤2 →
      OddPairedBranchFrame.pairedRadius (15+3*y.val-3*x.val)+(2*x.val).choose 2+14≤24 ∧
      OddPairedBranchFrame.pairedRadius (6+3*x.val-3*y.val)+(2+2*y.val).choose 2+(15-x.val)+1≤24 := by
  decide +kernel

theorem common_large_to_small (v : V) (hv : v∈f.side f.large)
    (hReg : v∉f.exceptional f.large) (a : V) (ha : a∈f.side f.large) (had : G.Adj v a) :
    ((cutNbrs G v∩cutNbrs G a)∩f.side (!f.large)).card≤13 := by
  have hl : (cutNbrs G v∩f.side f.large).Nonempty := ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr had,ha⟩⟩
  have hNo := f.linked_A_regular_misses_shared hv hReg hl
  have hSub : ((cutNbrs G v∩cutNbrs G a)∩f.side (!f.large))⊆(f.side (!f.large)).erase f.y := by
    intro w hw
    obtain ⟨hN,hB⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨fun e=>hNo (e ▸ mem_cutNbrs.mp (mem_inter.mp hN).1),hB⟩
  have hC := card_le_card hSub
  rw [card_erase_of_mem (show f.y∈f.side (!f.large) from f.yB),f.sideB_card] at hC
  exact hC

theorem common_small_to_large (v : V) (hv : v∈f.side (!f.large))
    (hReg : v∉f.exceptional (!f.large)) (a : V) :
    ((cutNbrs G v∩cutNbrs G a)∩f.side f.large).card≤15-(f.fragile f.large).card := by
  have hSub : ((cutNbrs G v∩cutNbrs G a)∩f.side f.large)⊆ f.side f.large\f.fragile f.large := by
    intro w hw
    obtain ⟨hN,hA⟩ := mem_inter.mp hw
    refine mem_sdiff.mpr ⟨hA,?_⟩
    intro he
    have he' : w∈f.fragile (!(!f.large)) := by simpa only [Bool.not_not] using he
    exact f.no_opposite_fragile_neighbor hv hReg he' (mem_cutNbrs.mp (mem_inter.mp hN).1).symm
  have hC := card_le_card hSub
  rw [card_sdiff_of_subset (show f.fragile f.large⊆f.side f.large from filter_subset _ _)] at hC
  exact hC.trans_eq (congrArg (fun n=>n-(f.fragile f.large).card) f.sizeA)

include f in
theorem no_ties_impossible : False := by
  classical
  let x := (f.fragile f.large).card
  let z := (f.fragile (!f.large)).card
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let E := EA∪EB
  have hFB := f.fragile_budget
  rw [f.fragile_card f.large] at hFB
  change x+z≤2 at hFB
  obtain ⟨u,hu,_⟩ := f.shared_neighbor_fragile
  have hx : 0<x := card_pos.mpr ⟨u,hu⟩
  have hAcard := f.exceptional_card f.large
  rw [if_pos rfl] at hAcard
  change EA.card≤2+2*z at hAcard
  have hBcard := f.exceptional_card (!f.large)
  have hNe : (!f.large)≠f.large := by cases f.large <;> decide
  rw [if_neg hNe,Bool.not_not,zero_add] at hBcard
  change EB.card≤2*x at hBcard
  have hEcard : E.card≤6 := (card_union_le _ _).trans (by omega)
  have hCases := repeat_numeric_caps ⟨x,by omega⟩ ⟨z,by omega⟩ hx hFB
  have hAreg (v : V) (hv : v∈f.side f.large) (hReg : v∉EA) : triangleCount G v≤24 := by
    have h := f.regular_triangle_linked_cap f.large hv hReg 13 (fun a ha had=>f.common_large_to_small v hv hReg a ha had)
    have hr := f.linked_large_radius hv
    have he := Nat.choose_le_choose 2 hBcard
    change triangleCount G v≤(f.linked (!f.large) v).card+EB.card.choose 2+13+1 at h
    change (f.linked (!f.large) v).card≤OddPairedBranchFrame.pairedRadius (15+3*z-3*x) at hr
    obtain ⟨hNum,_⟩ := hCases
    change OddPairedBranchFrame.pairedRadius (15+3*z-3*x)+(2*x).choose 2+14≤24 at hNum
    omega
  have hBreg (v : V) (hv : v∈f.side (!f.large)) (hReg : v∉EB) : triangleCount G v≤24 := by
    have h := f.regular_triangle_linked_cap (!f.large) hv hReg (15-x)
      (fun a _ _=>by simpa only [Bool.not_not] using f.common_small_to_large v hv hReg a)
    rw [Bool.not_not] at h
    have hr := f.linked_small_radius hv
    have he := Nat.choose_le_choose 2 hAcard
    change triangleCount G v≤(f.linked f.large v).card+EA.card.choose 2+(15-x)+1 at h
    change (f.linked f.large v).card≤OddPairedBranchFrame.pairedRadius (6+3*x-3*z) at hr
    obtain ⟨_,hNum⟩ := hCases
    change OddPairedBranchFrame.pairedRadius (6+3*x-3*z)+(2+2*z).choose 2+(15-x)+1≤24 at hNum
    omega
  let T := (highVertices G).filter (fun v=>24<triangleCount G v)
  have hSub : T⊆E := by
    intro v hv
    obtain ⟨hV,hH⟩ := mem_filter.mp hv
    rw [←f.side_union f.large,mem_union] at hV
    rcases hV with hV|hV
    · by_contra h
      exact (not_lt_of_ge (hAreg v hV (fun e=>h (mem_union_left _ e)))) hH
    · by_contra h
      exact (not_lt_of_ge (hBreg v hV (fun e=>h (mem_union_right _ e)))) hH
  have hN:=f.n
  have hH:=f.h
  have hT:=f.t
  have hLight := odd_canonical_high_cutoff_light_card G f.shape (by omega) (by omega) 24
  have hSplit := card_filter_add_card_filter_not (s:=highVertices G) (p:=fun v=>triangleCount G v≤24)
  have hSplit' : ((highVertices G).filter (fun v=>triangleCount G v≤24)).card+T.card=(highVertices G).card := by
    simpa only [T,not_le] using hSplit
  have hHeavy : 6≤T.card := by omega
  have hEHeav : T=E := eq_of_subset_of_card_le hSub (by omega)
  have hZ : x+z=2 := by
    have hUnion := card_union_le EA EB
    change E.card≤_ at hUnion
    rw [hEHeav] at hHeavy
    omega
  have hNoE (j : Bool) (w : V) (hw : w∈f.baseline j)
      (h3 : ((cutNbrs G w)\f.baseline j).card=3) (_ : w∉(∅:Finset V)) : w∉f.exceptional j := by
    intro he
    have hwE : w∈E := by
      by_cases hej : j=f.large
      · have hA : w∈f.exceptional f.large := hej ▸ he
        exact mem_union_left EB hA
      · have hB : w∈f.exceptional (!f.large) := (Bool.eq_not_of_ne hej) ▸ he
        exact mem_union_right EA hB
    have hwT : w∈T := hEHeav.symm ▸ hwE
    have htL := (mem_filter.mp hwT).2
    have htS := f.baseline_row_three_tau_le15 hw h3
    omega
  have hLink2 (j : Bool) (v : V) (hv : v∈f.side j) : (f.linked (!j) v).card≤2 := by
    apply f.linked_cap j hv ∅ (hNoE j) 3 2
      (OddPairedBranchFrame.pairedRadius_valid (3:Fin 19))
    rw [f.fragile_card f.large,card_empty]
    change 9+3*0≤3+3*(x+z)
    omega
  have hLast := f.high_cap_outside_exception E 23 (by decide) (by
    intro v hv hn
    rw [←f.side_union f.large,mem_union] at hv
    rcases hv with hv|hv
    · have hvReg : v∉EA := fun e=>hn (mem_union_left _ e)
      have h := f.regular_triangle_linked_cap f.large hv hvReg 13
        (fun a ha had=>f.common_large_to_small v hv hvReg a ha had)
      change triangleCount G v≤(f.linked (!f.large) v).card+EB.card.choose 2+13+1 at h
      have he := (Nat.choose_le_choose 2 hBcard).trans
        (Nat.choose_le_choose 2 (show 2*x≤4 from by omega))
      have h6 : (4:ℕ).choose 2=6 := by decide
      rw [h6] at he
      have hr := hLink2 f.large v hv
      omega
    · have hvReg : v∉EB := fun e=>hn (mem_union_right _ e)
      have h := f.regular_triangle_linked_cap (!f.large) hv hvReg (15-x)
        (fun a _ _=>by simpa only [Bool.not_not] using f.common_small_to_large v hv hvReg a)
      rw [Bool.not_not] at h
      change triangleCount G v≤(f.linked f.large v).card+EA.card.choose 2+(15-x)+1 at h
      have he := (Nat.choose_le_choose 2 hAcard).trans
        (Nat.choose_le_choose 2 (show 2+2*z≤4 from by omega))
      have h6 : (4:ℕ).choose 2=6 := by decide
      rw [h6] at he
      have hr := hLink2 (!f.large) v hv
      rw [Bool.not_not] at hr
      omega)
  omega

end OddRepeatBranchFrame
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_order33_t31_h29_repeated_B_reduces_to_Aonly
    (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (b : Bool) (hA : (highSide G c b).card=15)
    {p q l x u v y z : V} (hp : p∈lowTwo G) (hq : q∈lowTwo G) (hl : l∈lowTwo G)
    (hpq : p≠q) (hpl : p≠l) (hql : q≠l) (hAdj : ¬G.Adj p q)
    (hx : x∈highSide G c b) (hu : u∈highSide G c b) (hv : v∈highSide G c b)
    (hxu : x≠u) (hxv : x≠v) (huv : u≠v)
    (hy : y∈highSide G c (!b)) (hz : z∈highSide G c (!b)) (hyz : y≠z)
    (hNP : cutNbrs G p={x,y}) (hNQ : cutNbrs G q={u,y}) (hNL : cutNbrs G l={v,z}) :
    ∃ d : V → Bool, (∀ g, cutScore G g≤cutScore G d) ∧
      (highSide G d (!b)).card=15 ∧
      ∃ a∈lowTwo G, ∃ s t : V, s∈highSide G d (!b) ∧ t∈highSide G d (!b) ∧ cutNbrs G a={s,t} := by
  classical
  by_cases hTie : ∃ w∈highSide G c b, (cutNbrs G w).card=2*(crossNbrs G c w).card
  · obtain ⟨w,hw,hTie⟩ := hTie
    have hSum := highSide_card_add G c b
    have hB : (highSide G c (!b)).card+2=((countSet G).card+1)/2 := by omega
    obtain ⟨d,hd,hSize,hLow⟩ := odd_repeated_small_support_tie_creates_same_side_low
      G c hMax b hB hF hw hp hq hpq hAdj hx hu hy hNP hNQ hTie
    exact ⟨d,hd,by omega,hLow⟩
  · have hNo (w : V) (hw : w∈highSide G c b) :
        (cutNbrs G w).card≠2*(crossNbrs G c w).card := fun he=>hTie ⟨w,hw,he⟩
    let f : OddRepeatBranchFrame G :=
      ⟨hShape,hn,hh,ht,hF,c,hMax,b,hA,hNo,p,q,l,x,u,v,y,z,hp,hq,hl,hpq,hpl,hql,hAdj,
        hx,hu,hv,hxu,hxv,huv,hy,hz,hyz,hNP,hNQ,hNL⟩
    exact f.no_ties_impossible.elim

#print axioms OddRepeatBranchFrame.shared_neighbor_fragile
#print axioms OddRepeatBranchFrame.linked_double_budget
#print axioms OddRepeatBranchFrame.no_ties_impossible
#print axioms odd_order33_t31_h29_repeated_B_reduces_to_Aonly
end Wowii384b.Kernel
