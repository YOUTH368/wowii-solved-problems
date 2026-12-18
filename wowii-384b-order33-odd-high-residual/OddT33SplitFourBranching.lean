import OddT33SplitThreeBranching
import OddTripleCanonicalExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33four_tri_restricted_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

private theorem t33four_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem t33four_restricted_common_inter (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  classical
  rw [inter_right_comm,t33four_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,t33four_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem t33four_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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


private theorem t33four_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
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

private theorem t33four_triangle_exact_opposite (G : SimpleGraph V) (A B : Finset V)
    (v : V) (hv : v ∈ A) (k : ℕ)
    (hDeg : (cutNbrs G v ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj v a → ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G v ≤ (adjacentPairFamily G (cutNbrs G v ∩ B)).card + k +
      ∑ z ∈ (cutNbrs G v \ (A ∪ B)), ((cutNbrs G z).card - 1) := by
  classical
  let H := A ∪ B
  let J := highRestrictionGraph G H
  have hvH : v ∈ H := mem_union_left _ hv
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT => (erase_subset _ _).trans (t33four_tri_restricted_subset G H hT))
    (by rw [t33four_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33four_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33four_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right),
    t33four_restricted_cut_inter G H B v hvH subset_union_right] at hGeom
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right hGeom _)

theorem t33lo_split_clean_large_branching_support_has_four_internal_branching
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hClean : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    {l x y : V} (hLow : lowTwo G = {l}) (hx : x ∈ highSide G c q)
    (hy : y ∈ highSide G c (!q)) (hL : cutNbrs G l = {x,y})
    (hxBranch : 2≤(cutNbrs G x∩highSide G c q).card) :
    ∃ E : Finset V, E ⊆ highSide G c q ∧ E.card = 4 ∧
      ∀ a ∈ E, 2 ≤ (cutNbrs G a ∩ highSide G c q).card := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun v=>2≤(cutNbrs G v∩A).card)
  suffices hLarge : 4≤E.card by
    obtain ⟨D,hDE,hDc⟩ := exists_subset_card_eq hLarge
    exact ⟨D,hDE.trans (filter_subset _ _),hDc,fun v hv=>(mem_filter.mp (hDE hv)).2⟩
  by_contra! hSmall
  have hAB : A∪B=H := highSides_union G c q
  have hBA : B∪A=H := by rw [union_comm,hAB]
  have hCardA : A.card=16 := hBig
  have hCardB : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    omega
  have hES : E⊆A := filter_subset _ _
  have hxE : x∈E := mem_filter.mpr ⟨hx,hxBranch⟩
  obtain ⟨D,hDE,hDc,hDB⟩ := t33lo_split_clean_large_has_three_internal_branching
    G hF hShape hn ht hh c hMax q hBig hClean hLow hx hy hL
  have hDsub : D⊆E := fun v hv=>mem_filter.mpr ⟨hDE hv,hDB v hv⟩
  have hEc : E.card=3 := by have hle := card_le_card hDsub; omega
  have hSmallVert (v : V) (hv : v∈A) (hvE : v∉E) : (cutNbrs G v ∩ A).card ≤ 1 := by
    by_contra! h
    exact hvE (mem_filter.mpr ⟨hv,h⟩)
  have hEA : (adjacentPairFamily G A).card ≤ 16 := by
    have hBound := adjacentPairFamily_card_le_charged_edges G A E (A\E) hSmallVert
      (fun _ hA hNot _=>mem_sdiff.mpr ⟨hA,hNot⟩)
    have hM : (A\E).card = 13 := by rw [card_sdiff_of_subset hES,hCardA,hEc]
    have hEedge : (adjacentPairFamily G E).card ≤ 3 := by
      have hLe := card_le_card (filter_subset _ _ : adjacentPairFamily G E ⊆ E.powersetCard 2)
      rw [card_powersetCard,hEc] at hLe
      exact hLe
    omega
  have hBMatch (b : V) (hb : b∈B) : (cutNbrs G b∩B).card ≤ 1 :=
    t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hClean hb
  have hEB : (adjacentPairFamily G B).card≤7 := by
    have hBound := adjacent_pairs_card_le_half G B hBMatch
    omega
  have hl : l∈lowTwo G := by simp [hLow]
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,_,hCover⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hCover' (v : V) : v∈H ∨ v=l ∨ v=z := by simpa [hLow] using hCover v
  have hMono {S T : Finset V} (hST : S⊆T) :
      adjacentPairFamily G S ⊆ adjacentPairFamily G T := by
    intro P hP
    obtain ⟨hPair,hC⟩ := mem_filter.mp hP
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hPair
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans hST,hCard⟩,hC⟩
  let k := (cutNbrs G x∩A).card
  have hk2 : 2≤k := hxBranch
  have hEA' : (adjacentPairFamily G (A.erase x)).card + k ≤ (adjacentPairFamily G A).card := by
    let P := (cutNbrs G x∩A).image (fun a=>({x,a} : Finset V))
    have hPCard : P.card=k := by
      apply card_image_of_injOn
      intro a ha b hb he
      have hane := (mem_cutNbrs.mp (mem_inter.mp ha).1).ne
      have he' : ({x,a} : Finset V) = {x,b} := he
      have hh : a∈({x,b} : Finset V) := by rw [←he']; simp
      exact mem_singleton.mp ((mem_insert.mp hh).resolve_left (Ne.symm hane))
    have hPS : P⊆adjacentPairFamily G A := by
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      obtain ⟨hxAdj,haA⟩ := mem_inter.mp ha
      have hAdj := mem_cutNbrs.mp hxAdj
      change ({x,a} : Finset V)∈oddEdgePairs G A
      exact (odd_mem_edgePairs G A _).mpr ⟨x,a,hx,haA,hAdj,rfl⟩
    have hPD : Disjoint (adjacentPairFamily G (A.erase x)) P := disjoint_left.mpr (by
      intro e he heP
      obtain ⟨a,_,rfl⟩ := mem_image.mp heP
      have h' := (mem_powersetCard.mp (mem_filter.mp he).1).1 (mem_insert_self x {a})
      exact (mem_erase.mp h').1 rfl)
    have hSub : adjacentPairFamily G (A.erase x)∪P⊆adjacentPairFamily G A :=
      union_subset (hMono (erase_subset x A)) hPS
    have hLe := card_le_card hSub
    rwa [card_union_of_disjoint hPD,hPCard] at hLe
  have hNoX (b d : V) (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) : ¬G.Adj b x :=
    fun e => t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
      hb hd e hbd (fun a ha _=>hClean a ha)
  have hRegA (v : V) (hv : v∈A) (hvE : v∉E) :
      triangleCount G v ≤ (adjacentPairFamily G B).card+16 := by
    have hBound := t33four_triangle_exact_opposite G A B v hv 15 (hSmallVert v hv hvE)
      (fun a _ _=>by
        have hLe := card_le_card (inter_subset_right : ((cutNbrs G v∩cutNbrs G a)∩B)⊆B)
        omega)
    rw [hAB] at hBound
    have hE0 := card_le_card (hMono (inter_subset_right : (cutNbrs G v∩B)⊆B))
    have hL0 := t33four_triangle_low_sum_bound G H hl hZ hCover' v 1 (fun _=>le_rfl)
    omega
  have hIsol (b : V) (hb : b∈B) (hM : ¬(cutNbrs G b∩B).Nonempty) :
      triangleCount G b ≤ 17 := by
    have hCommon (a : V) (ha : a∈B) (hba : G.Adj b a) :
          ((cutNbrs G b ∩ cutNbrs G a)∩A).card ≤ 0 :=
        (hM ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr hba,ha⟩⟩).elim
    have hBound := t33four_triangle_exact_opposite G B A b hb 0 (hBMatch b hb) hCommon
    rw [hBA] at hBound
    have hE0 := card_le_card (hMono (inter_subset_right : (cutNbrs G b∩A)⊆A))
    have hL0 := t33four_triangle_low_sum_bound G H hl hZ hCover' b 1 (fun _=>le_rfl)
    omega
  have hLink (b : V) (hb : b∈B) (hM : (cutNbrs G b∩B).Nonempty) :
      triangleCount G b+k ≤ 31 := by
    obtain ⟨d,hd⟩ := hM
    obtain ⟨hbd,hdb⟩ := mem_inter.mp hd
    have hSub : cutNbrs G b∩A ⊆ A.erase x := by
      intro v hv
      obtain ⟨hvN,hvA⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun e=>hNoX b d hb hdb (mem_cutNbrs.mp hbd) (e ▸ mem_cutNbrs.mp hvN),hvA⟩
    have hE0 := card_le_card (hMono hSub)
    have hCommon (a : V) (_ : a∈B) (_ : G.Adj b a) :
          ((cutNbrs G b ∩ cutNbrs G a)∩A).card ≤ 15 := by
      have hSub' : (cutNbrs G b∩cutNbrs G a)∩A ⊆ A.erase x := by
        intro v hv
        obtain ⟨hNN,hA⟩ := mem_inter.mp hv
        exact hSub (mem_inter.mpr ⟨(mem_inter.mp hNN).1,hA⟩)
      exact (card_le_card hSub').trans_eq (by rw [card_erase_of_mem hx,hCardA])
    have hBound := t33four_triangle_exact_opposite G B A b hb 15 (hBMatch b hb) hCommon
    rw [hBA] at hBound
    have hNoL := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hClean
      hb hdb (mem_cutNbrs.mp hbd) hl
    have hL0 := t33four_triangle_low_sum_bound G H hl hZ hCover' b 0
      (fun h=>(hNoL (mem_cutNbrs.mp h)).elim)
    omega
  have hBudget (S : Finset V) (hSH : S⊆H) (m : ℕ)
      (hCap : ∀ v∈S, triangleCount G v≤m) : S.card ≤ (Icc 2 m : Finset ℕ).card := by
    have hSub : S.image (triangleCount G) ⊆ Icc 2 m := by
      intro n hn'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hn'
      exact mem_Icc.mpr ⟨hMin v (hSH hv),hCap v hv⟩
    have hC := card_le_card hSub
    rwa [card_image_of_injOn (hInj.mono (fun _ h=>hSH h))] at hC
  have hEH : E⊆H := hES.trans (hAB ▸ subset_union_left)
  have hOut (m : ℕ) (hm : 17≤m)
      (hA : (adjacentPairFamily G B).card+16≤m) (hB : 31≤m+k) :
      ∀ v∈H\E, triangleCount G v≤m := by
    intro v hv
    obtain ⟨hvH,hvE⟩ := mem_sdiff.mp hv
    have hvSides : v∈A∪B := hAB.symm ▸ hvH
    rcases mem_union.mp hvSides with h|h
    · exact (hRegA v h hvE).trans hA
    · by_cases hvB : (cutNbrs G v∩B).Nonempty
      · have := hLink v h hvB
        omega
      · exact (hIsol v h hvB).trans hm
  have hH : H.card=31 := hh
  have hk : k=2 := by
    by_contra h
    have hB : 31≤28+k := by omega
    have hC := hBudget (H\E) sdiff_subset 28 (hOut 28 (by decide) (by omega) hB)
    rw [card_sdiff_of_subset hEH,hH,hEc,show (Icc 2 28 : Finset ℕ).card=27 by decide] at hC
    omega
  have hxHeavy : 30≤triangleCount G x := by
    by_contra! h
    let R := E.erase x
    have hRC : R.card=2 := by rw [show R=E.erase x from rfl, card_erase_of_mem hxE,hEc]
    have hRH : R⊆H := (erase_subset x E).trans hEH
    have hC := hBudget (H\R) sdiff_subset 29 (by
      intro v hv
      by_cases hvE : v∈E
      · have hEq : v=x := by
          by_contra hne
          exact (mem_sdiff.mp hv).2 (mem_erase.mpr ⟨hne,hvE⟩)
        simpa [hEq] using (Nat.le_of_lt_succ h)
      · exact hOut 29 (by decide) (by omega) (by omega) v
          (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,hvE⟩))
    rw [card_sdiff_of_subset hRH,hH,hRC,show (Icc 2 29 : Finset ℕ).card=28 by decide] at hC
    omega
  let X := cutNbrs G x ∩ A
  let Y := cutNbrs G x ∩ B
  let L := cutNbrs G x \ H
  have hX : X.card=2 := hk
  have hY : 14≤Y.card := by
    have hDis : Disjoint X Y := disjoint_left.mpr (fun _ hv hu=>
      disjoint_left.mp (highSides_disjoint G c q) (mem_inter.mp hv).2 (mem_inter.mp hu).2)
    have hCoverN : cutNbrs G x ⊆ (X∪Y)∪L := by
      intro v hv
      by_cases hH' : v∈H
      · have hBoth : v∈A∪B := hAB.symm ▸ hH'
        rcases mem_union.mp hBoth with h|h
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,h⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv,h⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hH'⟩)
    have hL0 : (∑ a∈L,((cutNbrs G a).card-1)) ≤ 1 :=
      t33four_triangle_low_sum_bound G H hl hZ hCover' x 1 (fun _=>le_rfl)
    have hTau := odd_triangle_count_high_partition_cap G x X Y L hDis hCoverN hL0
    have hXE := odd_edgePairs_card_le_choose G X
    rw [hX] at hXE
    have hYE : oddEdgePairs G Y=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨b,d,hb,hd,hbd,_⟩ := (odd_mem_edgePairs G Y e).mp he
      exact hNoX b d (mem_inter.mp hb).2 (mem_inter.mp hd).2 hbd
        (mem_cutNbrs.mp (mem_inter.mp hb).1).symm
    have hS : (∑ a∈X,(cutNbrs G a∩Y).card) ≤ X.card*Y.card := by
      calc
        _ ≤ ∑ _a∈X,Y.card := sum_le_sum (fun _ _=>card_le_card inter_subset_right)
        _ = _ := by simp
    rw [hX] at hS
    rw [hYE,card_empty] at hTau
    have hXE : (oddEdgePairs G X).card≤1 := hXE
    omega
  have hBempty : adjacentPairFamily G B=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    change e ∈ oddEdgePairs G B at he
    obtain ⟨b,d,hb,hd,hbd,_⟩ := (odd_mem_edgePairs G B e).mp he
    have hPair : ({b,d} : Finset V)⊆B := insert_subset hb (singleton_subset_iff.mpr hd)
    have hYsub : Y⊆ B\{b,d} := by
      intro u hu
      obtain ⟨huN,huB⟩ := mem_inter.mp hu
      have hxu := (mem_cutNbrs.mp huN).symm
      refine mem_sdiff.mpr ⟨huB,?_⟩
      intro hus
      simp only [mem_insert,mem_singleton] at hus
      rcases hus with rfl|rfl
      · exact hNoX _ _ hb hd hbd hxu
      · exact hNoX _ _ hd hb hbd.symm hxu
    have hLe := card_le_card hYsub
    rw [card_sdiff_of_subset hPair,hCardB,card_pair hbd.ne] at hLe
    omega
  have hC := hBudget (H\E) sdiff_subset 17 (by
    intro v hv
    obtain ⟨hvH,hvE⟩ := mem_sdiff.mp hv
    have hSides : v∈A∪B := hAB.symm ▸ hvH
    rcases mem_union.mp hSides with h|h
    · have hBound := hRegA v h hvE
      rw [hBempty,card_empty] at hBound
      omega
    · apply hIsol v h
      intro hN
      obtain ⟨d,hd⟩ := hN
      have hPair : ({v,d} : Finset V)∈oddEdgePairs G B := (odd_mem_edgePairs G B _).mpr
        ⟨v,d,h,(mem_inter.mp hd).2,mem_cutNbrs.mp (mem_inter.mp hd).1,rfl⟩
      change ({v,d} : Finset V)∈adjacentPairFamily G B at hPair
      rw [hBempty] at hPair
      exact notMem_empty _ hPair)
  rw [card_sdiff_of_subset hEH,hH,hEc,show (Icc 2 17 : Finset ℕ).card=16 by decide] at hC
  omega

#print axioms t33lo_split_clean_large_branching_support_has_four_internal_branching
theorem t33lo_both_clean_has_four_large_internal_branching
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    ∃ E : Finset V, E ⊆ highSide G c q ∧ E.card = 4 ∧
      ∀ a ∈ E, 2 ≤ (cutNbrs G a ∩ highSide G c q).card := by
  obtain ⟨l,x,y,hLow,hx,hy,_,hL,hxBranch⟩ :=
    t33lo_both_clean_split_support_is_internal_branching G hF hc hShape hn ht hh
      c hMax q hBig hCleanA hCleanB
  exact t33lo_split_clean_large_branching_support_has_four_internal_branching G hF hShape
    hn ht hh c hMax q hBig hCleanA hLow hx hy hL hxBranch

#print axioms t33lo_both_clean_has_four_large_internal_branching

end Wowii384b.Kernel
