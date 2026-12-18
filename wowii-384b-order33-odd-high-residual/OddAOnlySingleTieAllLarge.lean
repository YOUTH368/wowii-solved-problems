import OddAOnlySingleTie

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_atied_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem odd_atied_restricted_common (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  rw [inter_right_comm,odd_atied_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,odd_atied_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem odd_atied_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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

private theorem odd_atied_triangleFamily_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1


namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem regular_low_cost_zero (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (hQ : ¬G.Adj v f.q) (hL : ¬G.Adj v f.l) :
    (∑ z∈cutNbrs G v\highVertices G, ((cutNbrs G z).card-1))≤0 := by
  classical
  have hN := f.n
  have hH := f.h
  have hT := f.t
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hCard,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G = ({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq,f.lp.symm,f.lq.symm]; omega)
  apply le_of_eq
  apply sum_eq_zero
  intro a ha
  rcases hCover a with h|h|he
  · exact ((mem_sdiff.mp ha).2 h).elim
  · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (f.no_p_neighbor_of_regular hv hReg (mem_cutNbrs.mp (mem_sdiff.mp ha).1)).elim
    · exact (hQ (mem_cutNbrs.mp (mem_sdiff.mp ha).1)).elim
    · exact (hL (mem_cutNbrs.mp (mem_sdiff.mp ha).1)).elim
  · rw [he,hZ,card_singleton]
    decide

theorem splitSite_linked_le_one (j : Bool) {lo s r : V}
    (hl : lo∈lowTwo G) (hlo : lo≠f.p) (hs : s∈f.side j) (hr : r∈f.side (!j))
    (hPair : cutNbrs G lo={s,r}) :
    (f.linked (!j) s).card≤1 := by
  by_contra hn
  have hR : 1<(f.linked (!j) s).card := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hR
  obtain ⟨w,hw,hrw⟩ : ∃ w∈f.linked (!j) s, w≠r := by
    by_cases he : a=r
    · exact ⟨b,hb,fun h => hab (he.trans h.symm)⟩
    · exact ⟨a,ha,he⟩
  obtain ⟨had,hwS,hwR,hwL⟩ := f.linked_spec hw
  obtain ⟨t,ht⟩ := hwL
  have hD := f.opposite_disjoint_baseline j
  have hOut (z : V) (hz : z∈f.side (!j)) : z∉f.baseline j :=
    fun hh => Finset.disjoint_left.mp hD hh hz
  have hNot : lo∉highVertices G := by
    intro h
    have h1 := mem_lowTwo.mp hl
    have h2 := mem_highVertices.mp h
    omega
  have hLo : lo∉f.baseline j := by
    intro h
    have hnS : lo∉f.side j := fun hh => hNot (f.side_high hh)
    exact hlo (f.extra_is_p h hnS).2
  exact odd_single_split_retain_failure G (f.baseline j) (f.baseline_omit j) f.fail
    (by rw [f.baseline_card j,f.t])
    (f.baseline_high_mem hs) (hOut r hr) hLo (hOut w hwS) (hOut t (mem_inter.mp ht).2)
    hrw (fun he => hNot (he ▸ f.side_high hwS)) (fun he => hNot (he ▸ f.side_high hr))
    (mem_cutNbrs.mp (mem_inter.mp ht).1).ne.symm
    (fun he => hNot (he ▸ f.side_high (mem_inter.mp ht).2))
    hPair had.symm (mem_cutNbrs.mp (mem_inter.mp ht).1)
    (fun u hu had' => f.row_three_of_regular_adjacent hwS hwR hu had')

theorem regular_triangle_cap_with_cost (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (k C : ℕ)
    (hLow : (∑ z∈cutNbrs G v\highVertices G,((cutNbrs G z).card-1))≤C)
    (hCommon : ∀ a∈f.side j,G.Adj v a → ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤k) :
    triangleCount G v ≤ (adjacentPairFamily G (cutNbrs G v∩f.side (!j))).card+k+C := by
  classical
  let H := highVertices G
  let J := highRestrictionGraph G H
  let A := f.side j
  let B := f.side (!j)
  have hAH : A⊆H := fun _ h=>f.side_high h
  have hBH : B⊆H := fun _ h=>f.side_high h
  have hvH := hAH hv
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hA := f.regular_internal_le_one hv hReg
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT=>by
      change T∈triangleFamily (highRestrictionGraph G H) v at hT
      rw [f.side_union j]
      exact (erase_subset _ _).trans (odd_atied_triangleFamily_subset G H hT))
    (by rw [odd_atied_restricted_cut_inter G H A v hvH hAH]; exact hA)
    (fun a ha had=>by
      rw [odd_atied_restricted_common G H B v a hvH (hAH ha) hBH]
      exact hCommon a ha had.1)
  change triangleCount J v≤(adjacentPairFamily J (cutNbrs J v∩B)).card+k at hGeom
  rw [odd_atied_restricted_cut_inter G H B v hvH hBH,
    odd_atied_adjacentPairs_restricted G H _ (fun _ hh=>hBH (mem_inter.mp hh).2)] at hGeom
  change triangleCount G v≤triangleCount J v+_ at hLoss
  exact hLoss.trans (Nat.add_le_add hGeom hLow)

theorem regular_triangle_linked_cost_K (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (k C : ℕ) (K : Finset V)
    (hLow : (∑ z∈cutNbrs G v\highVertices G,((cutNbrs G z).card-1))≤C)
    (hK : (cutNbrs G v∩f.side (!j))∩f.exceptional (!j) ⊆ K)
    (hCommon : ∀ a∈f.side j,G.Adj v a → ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤k) :
    triangleCount G v≤(f.linked (!j) v).card + K.card.choose 2+k+C := by
  classical
  let S := cutNbrs G v∩f.side (!j)
  let R := f.linked (!j) v
  have h := f.regular_triangle_cap_with_cost j hv hReg k C hLow hCommon
  have hCharge : (adjacentPairFamily G S).card≤R.card+K.card.choose 2 := by
    apply adjacentPairFamily_card_le_charge G S K R
    · intro r hr hR
      have hNo : r∉f.exceptional (!j) := fun hh => hR (hK (mem_inter.mpr ⟨hr,hh⟩))
      have hDeg := f.regular_internal_le_one (mem_inter.mp hr).2 hNo
      exact (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp hu).1,
        (mem_inter.mp (mem_inter.mp hu).2).2⟩)).trans hDeg
    · intro r hr hR hN
      obtain ⟨u,hu⟩ := hN
      have hNo : r∉f.exceptional (!j) := fun hh => hR (hK (mem_inter.mpr ⟨hr,hh⟩))
      exact mem_filter.mpr ⟨hr,hNo,⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,
        (mem_inter.mp (mem_inter.mp hu).2).2⟩⟩⟩
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right hCharge _) _)


theorem adjacent_splitSite_linked_le_one (j : Bool) {lo s r w : V}
    (hl : lo∈lowTwo G) (hlo : lo≠f.p) (hs : s∈f.side j) (hr : r∈f.side (!j))
    (hPair : cutNbrs G lo={s,r}) (hw : w∈f.side j) (hAdj : G.Adj w lo) :
    (f.linked (!j) w).card≤1 := by
  have h := mem_cutNbrs.mpr hAdj.symm
  rw [hPair,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact f.splitSite_linked_le_one j hl hlo hs hr hPair
  · exact (Finset.disjoint_left.mp (f.side_disjoint j) hw hr).elim

theorem rB_le_one_of_split_neighbor {w : V} (hw : w∈f.side f.large)
    (h : G.Adj w f.q ∨ G.Adj w f.l) : (f.linked (!f.large) w).card≤1 :=
  h.elim (f.adjacent_splitSite_linked_le_one f.large f.lowQ f.pq.symm f.splitA f.splitB f.nbrQ hw)
    (f.adjacent_splitSite_linked_le_one f.large f.lowL f.lp f.splitA' f.splitB' f.nbrL hw)

theorem rA_le_one_of_split_neighbor {w : V} (hw : w∈f.side (!f.large))
    (h : G.Adj w f.q ∨ G.Adj w f.l) : (f.linked f.large w).card≤1 := by
  have h1 : f.x∈f.side (!(!f.large)) := by rw [Bool.not_not]; exact f.splitA
  have h2 : f.x'∈f.side (!(!f.large)) := by rw [Bool.not_not]; exact f.splitA'
  have hQ : cutNbrs G f.q={f.y,f.x} := by rw [f.nbrQ,pair_comm]
  have hL : cutNbrs G f.l={f.y',f.x'} := by rw [f.nbrL,pair_comm]
  have h' := h.elim
    (f.adjacent_splitSite_linked_le_one (!f.large) f.lowQ f.pq.symm f.splitB h1 hQ hw)
    (f.adjacent_splitSite_linked_le_one (!f.large) f.lowL f.lp f.splitB' h2 hL hw)
  simpa only [Bool.not_not] using h'

/-- The single degree-four fragile plus two ordinary fragiles cannot all occur on
the larger side of an A-only frame. -/
theorem single_degree_four_all_large_impossible {v : V}
    (hv : v∈f.fragile f.large) (hD : (cutNbrs G v).card=4)
    (hUnique : ∀ w∈f.allFragile, (cutNbrs G w).card=4 → w=v)
    (hx : (f.fragile f.large).card=3) (hy : (f.fragile (!f.large)).card=0) : False := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let E := EA∪EB
  let F := f.allFragile.erase v
  let K := EA.erase v
  let I := (B\EB).filter (fun w => (cutNbrs G w∩B).card=0)
  let L := (B\EB).filter (fun w => (cutNbrs G w∩B).Nonempty)
  have hvF : v∈f.allFragile := mem_union_left _ hv
  have hFC : f.allFragile.card=3 := by rw [f.fragile_card f.large,hx,hy,add_zero]
  have hF : F.card=2 := by rw [show F=f.allFragile.erase v from rfl,card_erase_of_mem hvF,hFC]
  have hOrd (w : V) (hw : w∈F) : triangleCount G w=2 ∨ triangleCount G w=3 :=
    f.ordinary_triangleCount (mem_erase.mp hw).2
      (fun hh => (mem_erase.mp hw).1 (hUnique w (mem_erase.mp hw).2 hh))
  have hvT := f.mark_degree_four_triangle_le_four hv hD
  have hMark := f.degree_four_in_mark_pair hvF hD
  have hvE : v∈EA := by
    unfold EA
    rw [exceptional,if_pos rfl]
    exact mem_union_left _ (by rw [mem_insert,mem_singleton]; exact hMark)
  have hEA : EA.card≤2 := by
    have h := f.exceptional_card f.large
    rw [if_pos rfl,hy,mul_zero,add_zero] at h
    exact h
  have hEB : EB.card≤5 := by
    have h := f.one_mark_fragile_exception_bound hv hMark
    rw [hx] at h
    exact h
  have hEK : K.card≤1 := by rw [show K=EA.erase v from rfl,card_erase_of_mem hvE]; omega
  have hK0 : K.card.choose 2=0 :=
    Nat.eq_zero_of_le_zero ((Nat.choose_le_choose 2 hEK).trans_eq (by decide))
  have hE : E.card≤7 := (card_union_le _ _).trans (by omega)
  have hNum4 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+9 → r.val≤4 := by decide +kernel
  have hNum5 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+18 → r.val≤5 := by decide +kernel
  have hR4 (w : V) (hw : w∈A) : (f.linked (!f.large) w).card≤4 :=
    f.linked_cap_counting F (erase_subset _ _) hOrd f.large hw 9 4 hNum4 (by
      change 9+3*EA.card≤9+3*F.card
      omega)
  have hR5 (w : V) (hw : w∈B) : (f.linked f.large w).card≤5 := by
    simpa only [Bool.not_not] using f.linked_cap_counting F (erase_subset _ _) hOrd
      (!f.large) hw 18 5 hNum5 (by change 9+3*EB.card≤18+3*F.card; omega)
  have hK (w : V) (hw : w∈B) (hReg : w∉EB) :
      (cutNbrs G w∩f.side (!(!f.large)))∩f.exceptional (!(!f.large))⊆K := by
    rw [Bool.not_not]
    intro a ha
    obtain ⟨hN,hE⟩ := mem_inter.mp ha
    have hNo := f.no_opposite_fragile_neighbor hw hReg (by simpa only [Bool.not_not] using hv)
    exact mem_erase.mpr ⟨fun he => hNo (he ▸ (mem_cutNbrs.mp (mem_inter.mp hN).1).symm),hE⟩
  have hIsoCap (w : V) (hw : w∈I) : triangleCount G w≤5 := by
    obtain ⟨hwS,hwR⟩ := mem_sdiff.mp (mem_filter.mp hw).1
    have hZero (a : V) (ha : a∈B) (hadj : G.Adj w a) : False := by
      have hempty : cutNbrs G w∩B=∅ := card_eq_zero.mp (mem_filter.mp hw).2
      have hh : a∈cutNbrs G w∩B := mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,ha⟩
      rw [hempty] at hh
      exact (notMem_empty _ hh).elim
    by_cases hh : G.Adj w f.q ∨ G.Adj w f.l
    · have hL := f.regular_low_cost (!f.large) hwS hwR
      have h := f.regular_triangle_linked_cost_K (!f.large) hwS hwR 0 1 K hL (hK w hwS hwR)
        (fun a ha h => (hZero a ha h).elim)
      rw [Bool.not_not,hK0] at h
      have hR := f.rA_le_one_of_split_neighbor hwS hh
      omega
    · have hL := f.regular_low_cost_zero (!f.large) hwS hwR
        (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
      have h := f.regular_triangle_linked_cost_K (!f.large) hwS hwR 0 0 K hL (hK w hwS hwR)
        (fun a ha h => (hZero a ha h).elim)
      rw [Bool.not_not,hK0] at h
      have hR := hR5 w hwS
      omega
  have hIC : I.card≤1 := by
    have hFA : f.allFragile=f.fragile f.large := by
      unfold allFragile
      rw [card_eq_zero.mp hy,union_empty]
    have hDis : Disjoint I f.allFragile := by
      rw [hFA]
      exact (f.side_disjoint f.large).symm.mono
        ((filter_subset _ _).trans sdiff_subset) (filter_subset _ _)
    have hSub : I∪f.allFragile ⊆ (highVertices G).filter (fun w=>triangleCount G w≤5) := by
      intro w hw
      rcases mem_union.mp hw with hw|hw
      · exact mem_filter.mpr ⟨f.side_high (mem_sdiff.mp (mem_filter.mp hw).1).1,hIsoCap w hw⟩
      · have hwA : w∈f.fragile f.large := hFA ▸ hw
        refine mem_filter.mpr ⟨f.side_high (mem_filter.mp hwA).1,?_⟩
        by_cases he : w=v
        · exact (he ▸ hvT).trans (by decide)
        · have hh := hOrd w (mem_erase.mpr ⟨he,hw⟩)
          omega
    have hH := f.h
    have hN := f.n
    have hT := f.t
    have h := (card_le_card hSub).trans (odd_canonical_high_cutoff_light_card G f.shape
      (by omega) (by omega) 5)
    rw [card_union_of_disjoint hDis,hFC] at h
    omega
  have hBcover : B⊆ EB∪I∪L := by
    intro w hw
    by_cases hE : w∈EB
    · exact mem_union_left _ (mem_union_left _ hE)
    · have hh : w∈B\EB := mem_sdiff.mpr ⟨hw,hE⟩
      by_cases hInt : (cutNbrs G w∩B).Nonempty
      · exact mem_union_right _ (mem_filter.mpr ⟨hh,hInt⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨hh,card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hInt)⟩))
  have hLC : 8≤L.card := by
    have hC := (card_le_card hBcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    change B.card≤EB.card+I.card+L.card at hC
    have hB : B.card=14 := f.sideB_card
    omega
  have hCommonA (w a : V) :
      ((cutNbrs G w∩cutNbrs G a)∩B).card≤6+(f.linked (!f.large) w).card := by
    have hDis : Disjoint ((cutNbrs G w∩cutNbrs G a)∩B) (L\cutNbrs G w) :=
      Finset.disjoint_left.mpr (fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp (mem_inter.mp h1).1).1)
    have hSub : ((cutNbrs G w∩cutNbrs G a)∩B)∪(L\cutNbrs G w)⊆B := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact (mem_inter.mp h).2
      · exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
    have h := card_le_card hSub
    rw [card_union_of_disjoint hDis,show B.card=14 from f.sideB_card] at h
    have hEq : L∩cutNbrs G w=f.linked (!f.large) w := by
      ext z
      simp only [L,linked,mem_inter,mem_filter,mem_sdiff,B,EB]
      tauto
    have hC := card_sdiff_add_card_inter L (cutNbrs G w)
    rw [hEq] at hC
    omega
  have hCapB (w : V) (hw : w∈B) (hReg : w∉EB) : triangleCount G w≤21 := by
    have hL := f.regular_low_cost (!f.large) hw hReg
    have h := f.regular_triangle_linked_cost_K (!f.large) hw hReg 15 1 K hL (hK w hw hReg)
      (fun a _ _ => by
        have hh := f.high_common_le_other_side_size (!f.large) w a
        rw [Bool.not_not,show A.card=15 from f.sizeA] at hh
        simpa only [Bool.not_not] using hh)
    rw [Bool.not_not,hK0] at h
    have hR := hR5 w hw
    omega
  have hCapA (r : ℕ) (w : V) (hw : w∈A) (hReg : w∉EA)
      (hRadius : (f.linked (!f.large) w).card≤r) : triangleCount G w≤2*r+16 ∨ triangleCount G w≤19 := by
    have hCh := (Nat.choose_le_choose 2 hEB).trans_eq (by decide : Nat.choose 5 2=10)
    by_cases hh : G.Adj w f.q ∨ G.Adj w f.l
    · right
      have h1 := f.rB_le_one_of_split_neighbor hw hh
      have h := f.regular_triangle_linked_cap f.large hw hReg 7
        (fun a _ _ => (hCommonA w a).trans (by omega))
      change triangleCount G w≤(f.linked (!f.large) w).card+EB.card.choose 2+7+1 at h
      omega
    · left
      have hL := f.regular_low_cost_zero f.large hw hReg
        (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
      have h := f.regular_triangle_linked_cost_K f.large hw hReg (6+r) 0 EB
        hL inter_subset_right (fun a _ _ => (hCommonA w a).trans (by omega))
      change triangleCount G w≤(f.linked (!f.large) w).card+EB.card.choose 2+(6+r)+0 at h
      omega
  have hCap (r k : ℕ) (hRadius : ∀ w∈A,(f.linked (!f.large) w).card≤r)
      (hk : 21≤k) (hK : 2*r+16≤k) :
      ∀ w∈highVertices G, w∉E → triangleCount G w≤k := by
    intro w hw hNot
    rw [← f.side_union f.large] at hw
    rcases mem_union.mp hw with ha|hb
    · rcases hCapA r w ha (fun he=>hNot (mem_union_left _ he)) (hRadius w ha) with h|h
      · exact h.trans hK
      · exact h.trans (by omega)
    · exact (hCapB w hb (fun he=>hNot (mem_union_right _ he))).trans hk
  have h24 := hCap 4 24 hR4 (by decide) (by decide)
  have hLight := f.lightException_total_bound (k:=24) (by decide) h24 f.large
  change 30+(f.lightException f.large).card≤24+E.card at hLight
  have hNum3 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+6 → r.val≤3 := by decide +kernel
  have hR3 (w : V) (hw : w∈A) : (f.linked (!f.large) w).card≤3 :=
    f.linked_cap_light_counting F (erase_subset _ _) hOrd f.large hw 6 3 hNum3 (by omega)
  have h22 := hCap 3 22 hR3 (by decide) (by decide)
  have h := f.high_cap_outside_exception E 22 (by decide) h22
  omega

#print axioms splitSite_linked_le_one
#print axioms regular_triangle_linked_cost_K
#print axioms single_degree_four_all_large_impossible

end OddAOnlyFrame
end Wowii384b.Kernel
