import OddTripleCanonicalExclusion
import OddT33BothClean

namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33triple_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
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

private theorem t33triple_cross_pairs_le_size_product (G : SimpleGraph V) (X Y : Finset V) :
    (∑ x∈X,(cutNbrs G x ∩ Y).card) ≤ X.card*Y.card := by
  calc
    _ ≤ ∑ _x∈X, Y.card := sum_le_sum (fun _ _ => card_le_card inter_subset_right)
    _ = _ := by rw [sum_const_nat (m:=Y.card) (fun _ _ => rfl)]

theorem t33triple_nonbranching_neighborhood_triangle_cap
    (G : SimpleGraph V) (v : V) (X Y K L : Finset V)
    (hXY : Disjoint X Y) (hX : X.card≤1)
    (hCover : cutNbrs G v ⊆ (X∪Y)∪L) (hK : K⊆Y)
    (hKC : K.card≤2) (hRC : Y.card-K.card≤11)
    (hDeg : ∀ u ∈ Y\K, (cutNbrs G u ∩ Y).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v ≤26 := by
  have hCap := odd_triangle_count_high_partition_cap G v X Y L hXY hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hYA := odd_edgePairs_charge_low_degree G Y K hK 1 hDeg
  have hCross := t33triple_cross_pairs_le_size_product G X Y
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hK1 : K.card.choose 2 ≤ 1 := by
    have h := Nat.choose_le_choose 2 hKC
    exact h.trans (by decide)
  have hY12 : Y.card≤13 := by
    have h := card_le_card hK
    omega
  have hMul : X.card*Y.card≤13 := (Nat.mul_le_mul hX hY12).trans_eq (by decide)
  omega

theorem t33triple_regular_small_side_triangle_cap
    (G : SimpleGraph V) (v : V) (X U H L : Finset V)
    (hXY : Disjoint X U) (hX : X.card≤1)
    (hCover : cutNbrs G v ⊆ (X∪U)∪L) (hH : H⊆U)
    (hUC : U.card=13) (hHC : H.card≤2)
    (hDeg : ∀ u ∈ U\H, (cutNbrs G u ∩ U).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v ≤26 := by
  have hCap := odd_triangle_count_high_partition_cap G v X U L hXY hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hUA := odd_edgePairs_charge_low_degree G U H hH 1 hDeg
  have hCross := t33triple_cross_pairs_le_size_product G X U
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hMul : X.card*U.card≤13 := (Nat.mul_le_mul hX hUC.le).trans_eq (by decide)
  have hUE : (oddEdgePairs G U).card ≤ 12 := by
    by_cases hH0 : H.card=0
    · have hHE : H=∅ := card_eq_zero.mp hH0
      have hAll (u : V) (hu : u ∈ U) : (cutNbrs G u ∩ U).card ≤ 1 :=
        hDeg u (by simpa [hHE] using hu)
      have hMatch := odd_degree_one_edges_double_card_le G U hAll
      omega
    · have hH1 : H.card=1 ∨ H.card=2 := by omega
      rcases hH1 with h|h
      · rw [h,hUC] at hUA
        exact hUA.trans (by decide)
      · rw [h,hUC] at hUA
        exact hUA.trans (by decide)
  omega

private theorem t33triple_omit_row_card_at_least_two (G : SimpleGraph V) (A : Finset V)
    (hA : CanOmit G A) {v : V} (hv : v∈A) : 2 ≤ ((cutNbrs G v)\A).card := by
  obtain ⟨u,w,hu,hw,huv,hvu,hvw⟩ := hA v hv
  exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvu,hu⟩,
    w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvw,hw⟩,huv⟩

theorem t33triple_regular_small_side_triangle_cap_le27
    (G : SimpleGraph V) (v : V) (X U H L : Finset V)
    (hXY : Disjoint X U) (hX : X.card≤1)
    (hCover : cutNbrs G v ⊆ (X∪U)∪L) (hH : H⊆U)
    (hUC : U.card=13) (hHC : H.card=3)
    (hDeg : ∀ u ∈ U\H, (cutNbrs G u ∩ U).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v ≤27 := by
  have hCap := odd_triangle_count_high_partition_cap G v X U L hXY hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hUA := odd_edgePairs_charge_low_degree G U H hH 1 hDeg
  rw [hHC,hUC] at hUA
  have hUA' := hUA.trans (by decide : (3:ℕ).choose 2+1*(13-3) ≤ 13)
  have hCross := t33triple_cross_pairs_le_size_product G X U
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hMul : X.card*U.card≤13 := (Nat.mul_le_mul hX hUC.le).trans_eq (by decide)
  omega

theorem t33triple_nonbranching_without_K_triangle_cap
    (G : SimpleGraph V) (v : V) (X R L : Finset V)
    (hXR : Disjoint X R) (hX : X.card≤1) (hRC : R.card=11)
    (hCover : cutNbrs G v ⊆ (X∪R)∪L)
    (hDeg : ∀ u∈R, (cutNbrs G u∩R).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) :
    triangleCount G v≤17 := by
  have hCap := odd_triangle_count_high_partition_cap G v X R L hXR hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hRA := odd_degree_one_edges_double_card_le G R hDeg
  have hCross := t33triple_cross_pairs_le_size_product G X R
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hMul : X.card*R.card≤11 := (Nat.mul_le_mul hX hRC.le).trans_eq (by decide)
  omega

theorem t33triple_no_internal_mate_triangle_cap (G : SimpleGraph V) (v : V) (B K L : Finset V)
    (hK : K⊆B) (hKC : K.card=4) (hBC : B.card=15)
    (hCover : cutNbrs G v ⊆ B∪L)
    (hDeg : ∀ u ∈ B\K, (cutNbrs G u∩B).card≤1)
    (hBudget : ∑ l ∈ L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v≤18 := by
  have hC := odd_triangle_count_high_partition_cap G v ∅ B L (by simp) (by simpa using hCover) hBudget
  have hE := odd_edgePairs_charge_low_degree G B K hK 1 hDeg
  rw [hKC,hBC] at hE
  have hE' := hE.trans (by decide : (4:ℕ).choose 2 + 1*(15-4) ≤17)
  have hEmpty : (oddEdgePairs G (∅ : Finset V)).card=0 := by
    apply Nat.eq_zero_of_le_zero
    exact (odd_edgePairs_card_le_choose G (∅ : Finset V)).trans (by simp)
  rw [hEmpty] at hC
  simp only [sum_empty,zero_add,add_zero] at hC
  omega

omit [Fintype V] in
private theorem t33triple_path_external_pair_filter (B : Finset V) {x y a b : V}
    (hx : x∉B) (hy : y∉B) (ha : a∈B) (hb : b∈B) :
    ({x,y,a,b} : Finset V)∩B = {a,b} := by
  ext v
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨(rfl|rfl|rfl|rfl),h⟩
    · exact (hx h).elim
    · exact (hy h).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),ha⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)),hb⟩

set_option maxHeartbeats 3500000 in
theorem t33triple_split_degree_four_fragiles_le_two
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hLarge : (highSide G c q).card = 16)
    {x y l : V} (hl : l ∈ lowTwo G)
    (hxSide : x ∈ highSide G c q) (hySide : y ∈ highSide G c (!q))
    (hL : cutNbrs G l = {x,y}) :
    ((oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)).card≤2 := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
  have hAB := highSides_disjoint G c q
  have hABu := highSides_union G c q
  have hA : A.card=16 := hLarge
  have hSum := highSide_card_add G c q
  have hB : B.card=15 := by
    change A.card+B.card=(highVertices G).card at hSum
    omega
  have hAs : A.card+1 = ((countSet G).card+1)/2 := by omega
  have hBs : B.card+2 = ((countSet G).card+1)/2 := by omega
  have hDcap := (odd_large_degree_four_fragiles_clique_and_cap G c hMax q hBs hF).2
  change D.card≤3 at hDcap
  by_contra hFail
  change ¬D.card≤2 at hFail
  have hDC : D.card=3 := by omega
  obtain ⟨hZero,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,zz,hZ,_,hCard,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hLowEq : lowTwo G = {l} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hl)
    rw [card_singleton]
    omega
  have hCover1 (v : V) : v ∈ highVertices G ∨ v=l ∨ v=z := by
    simpa only [hLowEq,mem_singleton] using hCover0 v
  have hCov (v : V) : v ∈ highVertices G ∨ (∃ _i : Fin 3, v=l) ∨ v=z := by
    rcases hCover1 v with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨0,h⟩)
    · exact Or.inr (Or.inr h)
  have hLow (v : V) (_ : v ∈ highVertices G) :
      (∑ a ∈ (cutNbrs G v \ highVertices G), ((cutNbrs G a).card - 1)) ≤ 1 :=
    t33triple_triangle_low_sum_bound G _ hl hZ hCover1 v 1 (fun _=>le_rfl)
  obtain ⟨p,t,r,a,b,d,e,hTe,hKsub,hab,had,hae,hbd,hbe,hde,hNP,hNT,hNR,hpT,htT,hrT,_,_,_⟩ :=
    odd_tied_triple_path_from_cover G c hMax q hBs hF
      (fun _=>x) (fun _=>y) (fun _=>l) (fun _=>hxSide) (fun _=>hySide) (fun _=>hL) z zz hZ hCov
      hCount hInj hDC
  let T : Finset V := {p,t,r}
  let site : Fin 4 → V := ![a,b,d,e]
  let K : Finset V := univ.image site
  let U := A\T
  let R := B\K
  let H := U.filter (fun v => 2≤(cutNbrs G v∩U).card)
  let W := (U\H).filter (fun v => 26<triangleCount G v)
  let J := univ.filter (fun j => ((cutNbrs G (site j))\B).card=3)
  let S (v : V) : Finset (Fin 4) := univ.filter (fun j => G.Adj v (site j))
  have hSite : Function.Injective site := by
    intro i j hej
    fin_cases i <;> fin_cases j <;> simp_all [site]
  have hKE : K = {a,b,d,e} := by
    ext v
    change v∈univ.image site ↔ _
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [site]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  have hK : K⊆B := hKE.symm ▸ hKsub
  have hKC : K.card=4 := by rw [show K=univ.image site from rfl,card_image_of_injective _ hSite,card_univ]; decide
  have hRC : R.card=11 := by
    change (B\K).card=11
    rw [card_sdiff_of_subset hK,hB,hKC]
  have hTe' : T=D := hTe
  have hTsub : T⊆A := by
    intro v hv
    have hvD : v∈D := hTe' ▸ hv
    exact (mem_filter.mp (mem_filter.mp hvD).1).1
  have hUC : U.card=13 := by
    change (A\T).card=13
    rw [card_sdiff_of_subset hTsub,hA,hTe',hDC]
  have hHU : H⊆U := filter_subset _ _
  have hWU : W⊆U := (filter_subset _ _).trans sdiff_subset
  have hHW : Disjoint H W := Finset.disjoint_left.mpr (fun _ hH hW => (mem_sdiff.mp (mem_filter.mp hW).1).2 hH)
  have hT_B : Disjoint B T := hAB.symm.mono_right hTsub
  have hU_B : Disjoint B U := hAB.symm.mono_right sdiff_subset
  have hpA : p∈A := hTsub (by simp [T])
  have htA : t∈A := hTsub (by simp [T])
  have hrA : r∈A := hTsub (by simp [T])
  have hpB : p∉B := fun he => Finset.disjoint_left.mp hAB hpA he
  have htB : t∉B := fun he => Finset.disjoint_left.mp hAB htA he
  have hrB : r∉B := fun he => Finset.disjoint_left.mp hAB hrA he
  have haB : a∈B := hK (hKE.symm ▸ (by simp : a∈({a,b,d,e}:Finset V)))
  have hbB : b∈B := hK (hKE.symm ▸ (by simp : b∈({a,b,d,e}:Finset V)))
  have hdB : d∈B := hK (hKE.symm ▸ (by simp : d∈({a,b,d,e}:Finset V)))
  have heB : e∈B := hK (hKE.symm ▸ (by simp : e∈({a,b,d,e}:Finset V)))
  have hpU : p∉U := fun he => (mem_sdiff.mp he).2 (by simp [T])
  have htU : t∉U := fun he => (mem_sdiff.mp he).2 (by simp [T])
  have hrU : r∉U := fun he => (mem_sdiff.mp he).2 (by simp [T])
  have hpt : p≠t := fun he => by subst t; omega
  have hpr : p≠r := fun he => by subst r; omega
  have htr : t≠r := fun he => by subst r; omega
  have hNpBK : cutNbrs G p∩B = {a,b} := by rw [hNP,t33triple_path_external_pair_filter B htB hrB haB hbB]
  have hNtBK : cutNbrs G t∩B = {b,d} := by rw [hNT,t33triple_path_external_pair_filter B hpB hrB hbB hdB]
  have hNrBK : cutNbrs G r∩B = {d,e} := by rw [hNR,t33triple_path_external_pair_filter B hpB htB hdB heB]
  have hTK (v : V) (hv : v∈T) : cutNbrs G v∩B ⊆ K := by
    rw [hKE]
    rcases (by simpa [T] using hv : v=p ∨ v=t ∨ v=r) with rfl|rfl|rfl
    · rw [hNpBK]
      exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
    · rw [hNtBK]
      exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
    · rw [hNrBK]
      exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
  obtain ⟨hAF,hBF,hRDeg⟩ := odd_triple_tied_only_fragile_and_R_matching G c hMax q hAs hF
    hCount hInj p t r hTe hpT hrT K hTK
  have hBRow (v : V) (hv : v∈B) : 3≤((cutNbrs G v)\B).card := by
    have hTwo := t33triple_omit_row_card_at_least_two G B (highSide_omit G c hMax (!q)) hv
    have hne : ((cutNbrs G v)\B).card≠2 := by
      intro he
      have he' : v∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hv,he⟩
      rw [hBF] at he'
      exact notMem_empty _ he'
    omega
  have hNoTU (v w : V) (hv : v∈T) (hw : w∈U) : ¬G.Adj v w := by
    intro hadj
    have hT' : cutNbrs G v⊆T∪K := by
      rcases (by simpa [T] using hv : v=p ∨ v=t ∨ v=r) with rfl|rfl|rfl
      · rw [hNP,hKE]; simp only [T,insert_subset_iff, singleton_subset_iff,mem_union,mem_insert,mem_singleton]; tauto
      · rw [hNT,hKE]; simp only [T,insert_subset_iff, singleton_subset_iff,mem_union,mem_insert,mem_singleton]; tauto
      · rw [hNR,hKE]; simp only [T,insert_subset_iff, singleton_subset_iff,mem_union,mem_insert,mem_singleton]; tauto
    rcases mem_union.mp (hT' (mem_cutNbrs.mpr hadj)) with he|he
    · exact (mem_sdiff.mp hw).2 he
    · exact Finset.disjoint_left.mp hAB (mem_sdiff.mp hw).1 (hK he)
  have hSMap (v : V) : (S v).image site = cutNbrs G v∩K := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_filter.mp hj).2,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
    · intro hw
      obtain ⟨hN,hK'⟩ := mem_inter.mp hw
      obtain ⟨j,_,rfl⟩ := mem_image.mp hK'
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,mem_cutNbrs.mp hN⟩,rfl⟩
  have hSCard (v : V) : (S v).card=(cutNbrs G v∩K).card := by
    rw [←hSMap,card_image_of_injective _ hSite]
  have hJRow (j : Fin 4) : j∈J ↔ ((cutNbrs G (site j))\B).card=3 := by simp [J]
  have hLeftSlot (v : V) (hv : v∈U)
      (h : 2≤(cutNbrs G v∩U).card ∨ (0<(cutNbrs G v∩U).card ∧ G.Adj v b)) :
       0<((J∩oddTripleLeft)∩S v).card := by
    have hpB' : G.Adj p b := mem_cutNbrs.mp (by rw [hNP]; simp)
    have hpR' : G.Adj p r := mem_cutNbrs.mp (by rw [hNP]; simp)
    have htB' : G.Adj t b := mem_cutNbrs.mp (by rw [hNT]; simp)
    have htR' : G.Adj t r := mem_cutNbrs.mp (by rw [hNT]; simp)
    obtain ⟨s,hs,h3,hsv⟩ := odd_tied_pair_swap_slot G B U hU_B hF hBs hBRow
      hpB htB hrB hpU htU hrU hv hbB hpt hpr htr had hpB' hpR' htB' htR'
      (by simpa only [pair_comm] using hNpBK) hNtBK h
    apply card_pos.mpr
    rcases (by simpa only [mem_insert,mem_singleton] using hs : s=a ∨ s=d) with rfl|rfl
    · refine ⟨0,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 0).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
    · refine ⟨2,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 2).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
  have hRightSlot (v : V) (hv : v∈U)
      (h : 2≤(cutNbrs G v∩U).card ∨ (0<(cutNbrs G v∩U).card ∧ G.Adj v d)) :
       0<((J∩oddTripleRight)∩S v).card := by
    have hrB' : G.Adj r d := mem_cutNbrs.mp (by rw [hNR]; simp)
    have hrP' : G.Adj r p := mem_cutNbrs.mp (by rw [hNR]; simp)
    have htB' : G.Adj t d := mem_cutNbrs.mp (by rw [hNT]; simp)
    have htP' : G.Adj t p := mem_cutNbrs.mp (by rw [hNT]; simp)
    obtain ⟨s,hs,h3,hsv⟩ := odd_tied_pair_swap_slot G B U hU_B hF hBs hBRow
      hrB htB hpB hrU htU hpU hv hdB htr.symm hpr.symm hpt.symm hbe.symm hrB' hrP' htB' htP'
      hNrBK (by simpa only [pair_comm] using hNtBK) h
    apply card_pos.mpr
    rcases (by simpa only [mem_insert,mem_singleton] using hs : s=e ∨ s=b) with rfl|rfl
    · refine ⟨3,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 3).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
    · refine ⟨1,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 1).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
  have hLeft (v : V) (hv : v∈H) : 0<((J∩oddTripleLeft)∩S v).card :=
    hLeftSlot v (mem_filter.mp hv).1 (Or.inl (mem_filter.mp hv).2)
  have hRight (v : V) (hv : v∈H) : 0<((J∩oddTripleRight)∩S v).card :=
    hRightSlot v (mem_filter.mp hv).1 (Or.inl (mem_filter.mp hv).2)
  have hCap (j : Fin 4) (hj : j∈J) : (U.filter (fun v => j∈S v)).card≤oddTripleSiteCap j := by
    have he : U.filter (fun v => j∈S v) = cutNbrs G (site j)∩U := by
      ext v
      simp only [mem_filter,S,mem_univ,true_and,mem_inter,mem_cutNbrs]
      exact ⟨fun ⟨hv,h⟩ => ⟨h.symm,hv⟩,fun ⟨h,hv⟩ => ⟨hv,h.symm⟩⟩
    rw [he]
    have hC := odd_row_three_U_capacity G B U T hU_B hT_B
      (Finset.disjoint_left.mpr (fun _ hu hv => (mem_sdiff.mp hu).2 hv)) ((hJRow j).mp hj)
    have hAP : p ∈ cutNbrs G a∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNP]; simp : a∈cutNbrs G p)).symm),by simp [T]⟩
    have hBP : p ∈ cutNbrs G b∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNP]; simp : b∈cutNbrs G p)).symm),by simp [T]⟩
    have hBT : t ∈ cutNbrs G b∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNT]; simp : b∈cutNbrs G t)).symm),by simp [T]⟩
    have hDT : t ∈ cutNbrs G d∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNT]; simp : d∈cutNbrs G t)).symm),by simp [T]⟩
    have hDR : r ∈ cutNbrs G d∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNR]; simp : d∈cutNbrs G r)).symm),by simp [T]⟩
    have hER : r ∈ cutNbrs G e∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNR]; simp : e∈cutNbrs G r)).symm),by simp [T]⟩
    have hAL := card_pos.mpr ⟨p,hAP⟩
    have hBL := one_lt_card.mpr ⟨p,hBP,t,hBT,hpt⟩
    have hDL := one_lt_card.mpr ⟨t,hDT,r,hDR,htr⟩
    have hEL := card_pos.mpr ⟨r,hER⟩
    fin_cases j <;> simp [site,oddTripleSiteCap] at hC ⊢ <;> omega

  have hHighPart : A∪B=highVertices G := hABu
  have hTlight (v : V) (hv : v∈T) : triangleCount G v≤26 := by
    rcases (by simpa [T] using hv : v=p ∨ v=t ∨ v=r) with rfl|rfl|rfl <;> omega
  have hUdeg (v : V) (hv : v∈U\H) : (cutNbrs G v∩U).card≤1 := by
    have hnot : ¬2≤(cutNbrs G v∩U).card := fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
    omega
  have hPartU (v : V) (hv : v∈U) : cutNbrs G v⊆
      ((cutNbrs G v∩U)∪(cutNbrs G v∩B))∪(cutNbrs G v\highVertices G) := by
    intro w hw
    by_cases hwH : w∈highVertices G
    · rw [←hHighPart,mem_union] at hwH
      apply mem_union_left
      rcases hwH with hwA|hwB
      · apply mem_union_left
        exact mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨hwA,fun hwT => hNoTU w v hwT hv (mem_cutNbrs.mp hw).symm⟩⟩
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,hwB⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hwH⟩)
  have hPartR (v : V) (hv : v∈R) : cutNbrs G v⊆
      ((cutNbrs G v∩B)∪U)∪(cutNbrs G v\highVertices G) := by
    intro w hw
    by_cases hwH : w∈highVertices G
    · rw [←hHighPart,mem_union] at hwH
      apply mem_union_left
      rcases hwH with hwA|hwB
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hwA,fun hwT =>
          (mem_sdiff.mp hv).2 (hTK w hwT (mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm,
            (mem_sdiff.mp hv).1⟩))⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hw,hwB⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hwH⟩)
  have hUH (v : V) (hv : v∈U) : v∈highVertices G :=
    (highSide_mem.mp (mem_sdiff.mp hv).1).1
  have hRH (v : V) (hv : v∈R) : v∈highVertices G :=
    (highSide_mem.mp (mem_sdiff.mp hv).1).1
  have hKRowLight (v : V) (hv : v∈K) (hv3 : ((cutNbrs G v)\B).card=3) :
      triangleCount G v≤15 := odd_row_three_effective_triangle_cap G c hMax (!q) (hK hv) hv3
  have hRU (v : V) (hv : v∈R) : (cutNbrs G v∩R).card≤1 :=
    (card_le_card (show cutNbrs G v∩R ⊆ cutNbrs G v∩B from
      fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,(mem_sdiff.mp (mem_inter.mp hw).2).1⟩)).trans (hRDeg v hv)
  have hRUD (v : V) : Disjoint (cutNbrs G v∩B) U := hU_B.mono_left inter_subset_right
  have hURD (v : V) : Disjoint (cutNbrs G v∩U) R :=
    hU_B.symm.mono inter_subset_right sdiff_subset


  have hPacking (k : ℕ) (M : Finset V)
      (hM : ∀ v∈highVertices G, k<triangleCount G v → v∈M) :
      31-(k-1)≤M.card := by
    have h := odd_distinct_high_heavy_card (highVertices G) (triangleCount G) k hInj hCount
    rw [hh] at h
    exact h.trans (card_le_card (fun _ hv => hM _ (mem_filter.mp hv).1 (mem_filter.mp hv).2))
  have hH3 : H.card≤3 := oddTriple_branch_card_le_three H U J S hHU hLeft hCap
  have hH2 : H.card≤2 := by
    by_contra hh2
    have h3 : H.card=3 := by omega
    obtain ⟨hJall,hSzero⟩ := oddTriple_three_branches_saturate H U J S hHU h3 hLeft hRight hCap
    have hKL (v : V) (hv : v∈K) : triangleCount G v≤15 := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact hKRowLight _ hv ((hJRow j).mp (by rw [hJall]; exact mem_univ _))
    have hUL (v : V) (hv : v∈U\H) : triangleCount G v≤17 := by
      have hvU := (mem_sdiff.mp hv).1
      have hNo : cutNbrs G v∩K=∅ := by
        rw [←hSMap,hSzero v hvU (mem_sdiff.mp hv).2,image_empty]
      have hCover : cutNbrs G v⊆
          ((cutNbrs G v∩U)∪R)∪(cutNbrs G v\highVertices G) := by
        intro w hw
        rcases mem_union.mp (hPartU v hvU hw) with h|h
        · apply mem_union_left
          rcases mem_union.mp h with h|h
          · exact mem_union_left _ h
          · apply mem_union_right
            exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun hK' =>
              notMem_empty w (hNo ▸ mem_inter.mpr ⟨hw,hK'⟩)⟩
        · exact mem_union_right _ h
      exact t33triple_nonbranching_without_K_triangle_cap G v (cutNbrs G v∩U) R
        (cutNbrs G v\highVertices G) (hURD v) (hUdeg v hv) hRC hCover hRU (hLow v (hUH v hvU))
    have hRL (v : V) (hv : v∈R) : triangleCount G v≤27 :=
      t33triple_regular_small_side_triangle_cap_le27 G v (cutNbrs G v∩B) U H
        (cutNbrs G v\highVertices G) (hRUD v) (hRDeg v hv) (hPartR v hv) hHU hUC h3 hUdeg
        (hLow v (hRH v hv))
    have hN := hPacking 27 H (by
      intro v hv hVal
      rw [←hHighPart,mem_union] at hv
      rcases hv with hvA|hvB
      · by_cases hT' : v∈T
        · have h := hTlight v hT'
          omega
        · by_contra hnot
          have h := hUL v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA,hT'⟩,hnot⟩)
          omega
      · by_cases hK' : v∈K
        · have h := hKL v hK'
          omega
        · have h := hRL v (mem_sdiff.mpr ⟨hvB,hK'⟩)
          omega)
    omega
  have hRL (v : V) (hv : v∈R) : triangleCount G v≤26 :=
    t33triple_regular_small_side_triangle_cap G v (cutNbrs G v∩B) U H
      (cutNbrs G v\highVertices G) (hRUD v) (hRDeg v hv) (hPartR v hv) hHU hUC hH2 hUdeg
      (hLow v (hRH v hv))
  have hW (v : V) (hv : v∈W) : 3≤(S v).card := by
    by_contra hnS
    obtain ⟨hvUH,hHeavy⟩ := mem_filter.mp hv
    have hvU := (mem_sdiff.mp hvUH).1
    let Y := cutNbrs G v∩B
    let K' := Y∩K
    have hK'N : K'=cutNbrs G v∩K := by
      ext w
      simp only [K',Y,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hK h.2⟩,h.2⟩⟩
    have hKC' : K'.card≤2 := by rw [hK'N,←hSCard]; omega
    have hB' : Y\K'⊆R := by
      intro w hw
      obtain ⟨hwY,hwK'⟩ := mem_sdiff.mp hw
      exact mem_sdiff.mpr ⟨(mem_inter.mp hwY).2,fun h => hwK' (mem_inter.mpr ⟨hwY,h⟩)⟩
    have hRS := card_le_card hB'
    rw [card_sdiff_of_subset (show K'⊆Y from inter_subset_left),hRC] at hRS
    have hDE (u : V) (hu : u∈Y\K') : (cutNbrs G u∩Y).card≤1 :=
      (card_le_card (show cutNbrs G u∩Y ⊆ cutNbrs G u∩B from
        fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (mem_inter.mp h).2).2⟩)).trans
          (hRDeg u (hB' hu))
    have hDis : Disjoint (cutNbrs G v∩U) Y := hU_B.symm.mono inter_subset_right inter_subset_right
    have hCap' := t33triple_nonbranching_neighborhood_triangle_cap G v (cutNbrs G v∩U) Y K'
      (cutNbrs G v\highVertices G) hDis (hUdeg v hvUH) (hPartU v hvU)
      inter_subset_left hKC' hRS hDE (hLow v (hUH v hvU))
    omega
  have hWMate (v : V) (hv : v∈W) : 0<(cutNbrs G v∩U).card := by
    by_contra hnMate
    obtain ⟨hvUH,hHeavy⟩ := mem_filter.mp hv
    have hvU := (mem_sdiff.mp hvUH).1
    have hEmpty : cutNbrs G v∩U=∅ := card_eq_zero.mp (by omega)
    have hCover : cutNbrs G v ⊆ B∪(cutNbrs G v\highVertices G) := by
      have h' := hPartU v hvU
      rw [hEmpty,empty_union] at h'
      exact h'.trans (union_subset_union inter_subset_right (subset_refl _))
    have hCap' := t33triple_no_internal_mate_triangle_cap G v B K (cutNbrs G v\highVertices G) hK
      hKC hB hCover hRDeg (hLow v (hUH v hvU))
    omega
  have hJsub : J.image site ⊆ K := image_subset_image (filter_subset _ _)
  let M := (H∪W)∪(K\J.image site)
  have hM (v : V) (hv : v∈highVertices G) (hHeavy : 26<triangleCount G v) : v∈M := by
    rw [←hHighPart,mem_union] at hv
    rcases hv with hvA|hvB
    · have hvT : v∉T := fun h => (not_lt_of_ge (hTlight v h)) hHeavy
      have hvU : v∈U := mem_sdiff.mpr ⟨hvA,hvT⟩
      by_cases hvH : v∈H
      · exact mem_union_left _ (mem_union_left _ hvH)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvU,hvH⟩,hHeavy⟩))
    · have hvK : v∈K := by
        by_contra hnot
        have h := hRL v (mem_sdiff.mpr ⟨hvB,hnot⟩)
        omega
      have hvJ : v∉J.image site := by
        intro he
        obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        have h := hKRowLight _ hvK ((hJRow j).mp hj)
        omega
      exact mem_union_right _ (mem_sdiff.mpr ⟨hvK,hvJ⟩)
  have hPacking24 := hPacking 26 M hM
  have hHeavy : 6≤H.card+W.card+(4-J.card) := by
    have hC : M.card≤H.card+W.card+(K\J.image site).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    rw [card_sdiff_of_subset hJsub,hKC,card_image_of_injective _ hSite] at hC
    omega
  have hCenterLeft (_ : H.card=0) (v : V) (hv : v∈W) (hs : (1 : Fin 4)∈S v) :
       0<((J∩oddTripleLeft)∩S v).card :=
    hLeftSlot v (hWU hv) (Or.inr ⟨hWMate v hv,(mem_filter.mp hs).2⟩)
  have hCenterRight (_ : H.card=0) (v : V) (hv : v∈W) (hs : (2 : Fin 4)∈S v) :
       0<((J∩oddTripleRight)∩S v).card :=
    hRightSlot v (hWU hv) (Or.inr ⟨hWMate v hv,(mem_filter.mp hs).2⟩)
  exact oddTriple_at_most_two_branch_contradiction H W U J S hHU hWU hHW hH2 hHeavy
    hLeft hRight hW hCenterLeft hCenterRight hCap

#print axioms t33triple_split_degree_four_fragiles_le_two

private theorem t33triple_flip_tie_is_maximum
    (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (v : V)
    (heq : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    ∀ f, cutScore G f ≤ cutScore G (Function.update c v (!c v)) := by
  let d := Function.update c v (!c v)
  have hsum := flip_row_sum G c v
  have hr : rowCost G c v = rowCost G d v := by
    rw [←rowCost_eq_card] at heq
    change rowCost G c v + rowCost G d v = _ at hsum
    omega
  have hs : cutScore G c = cutScore G d := by
    rw [cutScore_split G c v, cutScore_split G d v, maxCut_flip_sub G c v, hr]
  intro f
  exact (hMax f).trans_eq hs

theorem t33triple_together_degree_four_fragiles_le_two
    (G : SimpleGraph V) (hF : Fails G)
    (ht : (countSet G).card = 33) (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    {x y l : V} (hl : l ∈ lowTwo G) (hx : x ∈ highSide G c q)
    (hy : y ∈ highSide G c q) (hL : cutNbrs G l = {x,y}) :
    ((oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)).card ≤ 2 := by
  classical
  let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
  let B := highSide G c (!q)
  have hB : B.card=15 := by
    have h := highSide_card_add G c q
    change (highSide G c q).card + B.card = (highVertices G).card at h
    omega
  have hlH : l ∉ highVertices G := by
    intro h
    have h1 := mem_highVertices.mp h
    have h2 := mem_lowTwo.mp hl
    omega
  have hxy : x ≠ y := by
    intro e
    subst y
    have h1 := mem_lowTwo.mp hl
    rw [hL] at h1
    simp at h1
  have hSub : D ⊆ ({x,y}:Finset V) := by
    intro v hv
    by_contra hn
    have hVx : x ≠ v := fun e=>hn (e ▸ mem_insert_self x {y})
    have hVy : y ≠ v := fun e=>hn (e ▸ mem_insert_of_mem (mem_singleton_self y))
    have hvF := (mem_filter.mp hv).1
    have hvDeg := (mem_filter.mp hv).2
    have ⟨hvSide,hvRow⟩ := mem_filter.mp hvF
    have hvHigh := (highSide_mem.mp hvSide).1
    have hvC := (highSide_mem.mp hvSide).2
    have hSubset : crossNbrs G c v ⊆ (cutNbrs G v \ highSide G c q) := by
      intro w hw
      obtain ⟨ha,hd⟩ := mem_crossNbrs.mp hw
      exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr ha,fun h=>hd (hvC.trans (highSide_mem.mp h).2.symm)⟩
    have hCC := (card_le_card hSubset).trans_eq hvRow
    have hStable := maximal_cut_stable G c hMax v
    have hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card := by omega
    let d := Function.update c v (!c v)
    have hdMax : ∀ f, cutScore G f ≤ cutScore G d :=
      t33triple_flip_tie_is_maximum G c hMax v hTie
    have hNew : highSide G d (!q) = insert v B := by
      ext w
      rw [highSide_mem,mem_insert]
      by_cases he : w=v
      · subst w
        simp [d,hvHigh,hvC]
      · simp [d,he,B,highSide_mem]
    have hvB : v ∉ B := fun h=>Finset.disjoint_left.mp (highSides_disjoint G c q) hvSide h
    have hNewCard : (highSide G d (!q)).card = 16 := by rw [hNew,card_insert_of_notMem hvB,hB]
    obtain ⟨w,hw,had⟩ := t33lo_large_omission_must_meet_support G (highSide G d (!q))
      (highSide_omit G d hdMax (!q)) (by omega) hF
      (fun h=>hlH (highSide_mem.mp h).1)
      ⟨x,y,hxy,mem_cutNbrs.mp (by simp [hL]),mem_cutNbrs.mp (by simp [hL])⟩
    have hW := mem_cutNbrs.mpr had.symm
    rw [hL,mem_insert,mem_singleton] at hW
    have hNot (a : V) (ha : a ∈ highSide G c q) (hne : a ≠ v) :
        a ∉ highSide G d (!q) := by
      rw [hNew,mem_insert]
      exact fun h=>h.elim hne (Finset.disjoint_left.mp (highSides_disjoint G c q) ha)
    exact hW.elim (fun e=>hNot x hx hVx (e ▸ hw)) (fun e=>hNot y hy hVy (e ▸ hw))
  exact (card_le_card hSub).trans_eq (by simp [hxy])

theorem t33triple_degree_four_fragiles_le_two_actual
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16) :
    ((oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)).card ≤ 2 := by
  obtain ⟨_,_,l,x,y,_,_,hl,hx,hy,_,_,hL⟩ :=
    t33lo_exact_low_shape G hc hShape hn ht hh c hMax hF q hBig
  have hl' : l ∈ lowTwo G := by simp [hl]
  have hyS : y ∈ highSide G c q ∪ highSide G c (!q) := highSides_union G c q ▸ hy
  rcases mem_union.mp hyS with hy | hy
  · exact t33triple_together_degree_four_fragiles_le_two G hF ht hh c hMax q hBig hl' hx hy hL
  · exact t33triple_split_degree_four_fragiles_le_two G hF hShape hn ht hh c hMax q hBig hl' hx hy hL

#print axioms t33triple_together_degree_four_fragiles_le_two
#print axioms t33triple_degree_four_fragiles_le_two_actual


theorem t33triple_total_effective_fragiles_le_four
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16) :
    (oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)).card ≤ 4 := by
  classical
  let F := oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)
  let O := F.filter (fun v => (cutNbrs G v).card = 3)
  let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card = 4)
  have hD : D.card ≤ 2 := t33triple_degree_four_fragiles_le_two_actual G hF hc hShape hn ht hh c hMax q hBig
  have hSize : (highSide G c q).card+1 = ((countSet G).card+1)/2 := by omega
  have hH : F ⊆ highVertices G := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact (highSide_mem.mp (mem_filter.mp h).1).1
    · exact (highSide_mem.mp (mem_filter.mp h).1).1
  have hSub : F ⊆ O ∪ D := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · have hThree := mem_highVertices.mp (hH hv)
      have hFour := odd_fragile_degree_at_most_four G c hMax q h
      have hAlt : (cutNbrs G v).card = 3 ∨ (cutNbrs G v).card = 4 := by omega
      exact hAlt.elim (fun he=>mem_union_left _ (mem_filter.mpr ⟨hv,he⟩))
        (fun he=>mem_union_right _ (mem_filter.mpr ⟨h,he⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,
        odd_small_fragile_degree_three G c hMax q hSize hF h⟩)
  obtain ⟨_,hLower,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hOimg : O.image (triangleCount G) ⊆ Finset.Icc 2 3 := by
    intro n hn'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn'
    obtain ⟨hvF,hv3⟩ := mem_filter.mp hv
    have hUp := triangleCount_le_choose_cutNbrs G v
    change (cutNbrs G v).card = 3 at hv3
    rw [hv3] at hUp
    exact mem_Icc.mpr ⟨hLower v (hH hvF),hUp.trans (by decide)⟩
  have hO := card_le_card hOimg
  rw [card_image_of_injOn (hInj.mono (fun _ h=>hH (mem_filter.mp h).1))] at hO
  have hOc : O.card ≤ 2 := hO.trans_eq (by decide)
  change F.card ≤ 4
  exact ((card_le_card hSub).trans (card_union_le O D)).trans (Nat.add_le_add hOc hD)

#print axioms t33triple_total_effective_fragiles_le_four

end Wowii384b.Kernel
