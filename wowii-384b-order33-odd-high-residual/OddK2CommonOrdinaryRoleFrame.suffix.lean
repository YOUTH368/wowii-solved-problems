/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_k2_no_mobile_fixed_cap
    (G : SimpleGraph V) (P Q M : Finset V) (w : V)
    (hH : highVertices G=(P∪Q)∪M) (hPQ : Disjoint P Q)
    (hQpos : 0<Q.card) (hEQ : (oddEdgePairs G Q).card≤12)
    (hNM : (cutNbrs G w∩M).card=0) (hNP : (cutNbrs G w∩P).card≤1)
    (hBudget : ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1) :
    triangleCount G w≤13+Q.card ∧
      (triangleCount G w=13+Q.card → ∃ u∈P, u≠w ∧ Q⊆cutNbrs G w ∧ Q⊆cutNbrs G u) := by
  classical
  let I := cutNbrs G w∩P
  let J := cutNbrs G w∩Q
  let L := cutNbrs G w\highVertices G
  have hD : Disjoint I J := hPQ.mono inter_subset_right inter_subset_right
  have hNM0 := card_eq_zero.mp hNM
  have hCover : cutNbrs G w⊆(I∪J)∪L := by
    intro v hv
    by_cases hh : v∈highVertices G
    · rw [hH] at hh
      rcases mem_union.mp hh with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,hp⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv,hq⟩))
      · exact (notMem_empty _ (hNM0 ▸ mem_inter.mpr ⟨hv,hm⟩)).elim
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hh⟩)
  have hCap := odd_triangle_count_high_partition_cap G w I J L hD hCover hBudget
  have hEsub : oddEdgePairs G J⊆oddEdgePairs G Q := by
    intro e he
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := (odd_mem_edgePairs G _ _).mp he
    exact (odd_mem_edgePairs G _ _).mpr ⟨a,b,(mem_inter.mp ha).2,(mem_inter.mp hb).2,hab,rfl⟩
  have hEJ := (card_le_card hEsub).trans hEQ
  have hEI : (oddEdgePairs G I).card≤0 :=
    (odd_edgePairs_card_le_choose G I).trans
      ((Nat.choose_le_choose 2 hNP).trans_eq (by decide))
  have hJ : J.card≤Q.card := card_le_card inter_subset_right
  have hSum : (∑ u∈I,(cutNbrs G u∩J).card)≤I.card*J.card := by
    calc
      _ ≤ ∑ _u∈I,J.card := sum_le_sum (fun _ _=>card_le_card inter_subset_right)
      _ = _ := by simp
  have hIc : I.card≤1 := hNP
  by_cases h1 : I.card=1
  · rw [h1,Nat.one_mul] at hSum
    refine ⟨by omega,fun hτ=>?_⟩
    have hJC : J.card=Q.card := by omega
    have hJe : J=Q := eq_of_subset_of_card_le (show J⊆Q from inter_subset_right) hJC.ge
    obtain ⟨u,hu⟩ := card_eq_one.mp h1
    have huI : u∈I := hu.symm ▸ mem_singleton_self _
    obtain ⟨huN,huP⟩ := mem_inter.mp huI
    have hHit : (cutNbrs G u∩J).card≥Q.card := by
      rw [hu,sum_singleton] at hCap
      rw [hu] at hEI
      omega
    have hEq : cutNbrs G u∩Q=Q := by
      rw [hJe] at hHit
      exact eq_of_subset_of_card_le inter_subset_right hHit
    exact ⟨u,huP,(mem_cutNbrs.mp huN).ne.symm,fun v hv=>(mem_inter.mp (hJe.symm ▸ hv)).1,
      fun v hv=>(mem_inter.mp (hEq.symm ▸ hv)).1⟩
  · have h0 : I.card=0 := by omega
    rw [h0,Nat.zero_mul] at hSum
    refine ⟨by omega,fun hτ=>?_⟩
    omega

private theorem odd_k2_no_internal_at_most_one_mobile_cap
    (G : SimpleGraph V) (P Q M : Finset V) (w : V)
    (hH : highVertices G=(P∪Q)∪M) (hQM : Disjoint Q M)
    (hEQ : (oddEdgePairs G Q).card≤12)
    (hNP : (cutNbrs G w∩P).card=0) (hNM : (cutNbrs G w∩M).card≤1)
    (hMQ : ∀ m∈M, (cutNbrs G m∩Q).card≤2)
    (hBudget : ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1) :
    triangleCount G w≤15 := by
  classical
  let I := cutNbrs G w∩M
  let L := cutNbrs G w\highVertices G
  have hD : Disjoint I Q := hQM.symm.mono_left inter_subset_right
  have hNP' := card_eq_zero.mp hNP
  have hCover : cutNbrs G w⊆(I∪Q)∪L := by
    intro v hv
    by_cases hh : v∈highVertices G
    · rw [hH] at hh
      rcases mem_union.mp hh with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact (notMem_empty _ (hNP' ▸ mem_inter.mpr ⟨hv,hp⟩)).elim
        · exact mem_union_left _ (mem_union_right _ hq)
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,hm⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hh⟩)
  have hCap := odd_triangle_count_high_partition_cap G w I Q L hD hCover hBudget
  have hEI : (oddEdgePairs G I).card≤0 :=
    (odd_edgePairs_card_le_choose G I).trans
      ((Nat.choose_le_choose 2 hNM).trans_eq (by decide))
  have hSum : (∑ u∈I,(cutNbrs G u∩Q).card)≤2 := by
    calc
      _ ≤ ∑ _u∈I,2 := sum_le_sum (fun u hu => hMQ u (mem_inter.mp hu).2)
      _ ≤ 2 := by
        have h : I.card≤1 := hNM
        simp
        omega
  omega
/-- Exclude the common ordinary supporter frame for the genuine
two-mobile component once its three cut roles are available. -/
theorem odd_k2_common_ordinary_role_frame_impossible
    (G : SimpleGraph V) (P Q M XP XQ : Finset V) (r : V)
    (hP : P.card=13) (hQ : Q.card=14) (hPQ : Disjoint P Q)
    (hQM : Disjoint Q M)
    (hXP : XP⊆P) (hXQ : XQ⊆Q) (hXPc : XP.card≤1) (hXQc : XQ.card≤3)
    (hrX : r∈XQ) (hrQ : (cutNbrs G r∩Q).card=0)
    (hrP : (cutNbrs G r∩P).card=1) (hrτ : triangleCount G r≤3)
    (hmQ : ∀ m∈M, (cutNbrs G m∩Q).card≤2)
    (hmτ : ∀ m∈M, triangleCount G m≤5)
    (hRP : ∀ w∈P\XP,
      ((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩M).card≤1) ∨
      ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩M).card=0))
    (hRQ : ∀ w∈Q\XQ, (cutNbrs G w∩Q).card≤1 ∧ (cutNbrs G w∩M).card=0)
    (hH : highVertices G=(P∪Q)∪M) (hh : (highVertices G).card=29)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ w∈highVertices G, 2≤triangleCount G w)
    (hBudget : ∀ w∈highVertices G, ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1) :
    False := by
  classical
  have hEP := odd_mixed_fixed_edge_cap_two G P XP hP hXP (by omega) (by
    intro v hv
    rcases hRP v hv with h|h <;> omega)
  let Q' := Q.erase r
  let XQ' := XQ.erase r
  have hrMQ := hXQ hrX
  have hQ' : Q'.card=13 := by change (Q.erase r).card=13; rw [card_erase_of_mem hrMQ,hQ]
  have hXQc' : XQ'.card≤2 := by change (XQ.erase r).card≤2; rw [card_erase_of_mem hrX]; omega
  have hR0 := card_eq_zero.mp hrQ
  have hNo (v : V) (hv : v∈Q) : ¬G.Adj r v := by
    intro he
    exact notMem_empty v (hR0 ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr he,hv⟩)
  have hEE : oddEdgePairs G Q⊆oddEdgePairs G Q' := by
    intro e he
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := (odd_mem_edgePairs G _ _).mp he
    have har : a≠r := fun h=>hNo b hb (h ▸ hab)
    have hbr : b≠r := fun h=>hNo a ha (h ▸ hab.symm)
    exact (odd_mem_edgePairs G _ _).mpr ⟨a,b,mem_erase.mpr ⟨har,ha⟩,mem_erase.mpr ⟨hbr,hb⟩,hab,rfl⟩
  have hEQ' := odd_mixed_fixed_edge_cap_two G Q' XQ' hQ' (erase_subset_erase _ hXQ) hXQc' (by
    intro v hv
    obtain ⟨hvQ,hvX⟩ := mem_sdiff.mp hv
    obtain ⟨hvr,hvQ0⟩ := mem_erase.mp hvQ
    have hN : v∈Q\XQ := mem_sdiff.mpr ⟨hvQ0,fun he=>hvX (mem_erase.mpr ⟨hvr,he⟩)⟩
    exact (card_le_card (inter_subset_inter Subset.rfl (erase_subset r Q))).trans (hRQ v hN).1)
  have hEQ := (card_le_card hEE).trans hEQ'
  have hPH (w : V) (hw : w∈P) : w∈highVertices G :=
    hH.symm ▸ mem_union_left _ (mem_union_left _ hw)
  have hQH (w : V) (hw : w∈Q) : w∈highVertices G :=
    hH.symm ▸ mem_union_left _ (mem_union_right _ hw)
  have hH' : highVertices G=(Q∪P)∪M := by rw [union_comm Q P]; exact hH
  have hQC (w : V) (hw : w∈Q\XQ) : triangleCount G w≤26 := by
    have he := (odd_k2_no_mobile_fixed_cap G Q P M w hH' hPQ.symm
      (by rw [hP]; decide) hEP (hRQ w hw).2 (hRQ w hw).1 (hBudget w (hQH _ (mem_sdiff.mp hw).1))).1
    omega
  have hSat : ∃ w∈P\XP, 27≤triangleCount G w := by
    by_contra! hNo
    have hSub : (highVertices G).filter (fun w=>26<triangleCount G w)⊆XP∪XQ' := by
      intro v hv
      obtain ⟨hvH,hτ⟩ := mem_filter.mp hv
      rw [hH] at hvH
      rcases mem_union.mp hvH with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · by_cases he : v∈XP
          · exact mem_union_left _ he
          · have h := hNo v (mem_sdiff.mpr ⟨hp,he⟩)
            omega
        · by_cases he : v∈XQ
          · have hrne : v≠r := fun he=>by rw [he] at hτ; omega
            exact mem_union_right _ (mem_erase.mpr ⟨hrne,he⟩)
          · have h := hQC v (mem_sdiff.mpr ⟨hq,he⟩)
            omega
      · have h := hmτ v hm
        omega
    have hLo := odd_distinct_high_heavy_card (highVertices G) (triangleCount G) 26 hInj hMin
    rw [hh] at hLo
    have hu := (card_le_card hSub).trans (card_union_le XP XQ')
    omega
  obtain ⟨w,hw,hτ⟩ := hSat
  rcases hRP w hw with ⟨h0,h1⟩|⟨h1,h0⟩
  · have h := odd_k2_no_internal_at_most_one_mobile_cap G P Q M w hH hQM hEQ h0 h1 hmQ
      (hBudget w (hPH _ (mem_sdiff.mp hw).1))
    omega
  · have h := odd_k2_no_mobile_fixed_cap G P Q M w hH hPQ (by rw [hQ]; decide)
      hEQ h0 h1 (hBudget w (hPH _ (mem_sdiff.mp hw).1))
    have hh' : triangleCount G w=13+Q.card := by have he := h.1; omega
    obtain ⟨u,huP,huW,hwQ,huQ⟩ := h.2 hh'
    have h2 : 2≤(cutNbrs G r∩P).card :=
      one_lt_card.mpr ⟨u,mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (huQ hrMQ)).symm,huP⟩,
        w,mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (hwQ hrMQ)).symm,(mem_sdiff.mp hw).1⟩,huW⟩
    omega

#print axioms odd_k2_common_ordinary_role_frame_impossible

end Wowii384b.Kernel
