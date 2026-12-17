
import Near36Dual
import Near36Profile
import AlwaysLow36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 140000 in
set_option maxRecDepth 9000 in
/-- Exact double-center residual, isolated from the finite selection of its
two centers. The prices allow a negative contribution for the genuinely
unusable marked neighbor; each slot lower bound is checked independently. -/
theorem near36_double_actual (G : SimpleGraph V)
    (hh : (highVertices G).card=33) (e : Fin 33 ≃ (highVertices G : Set V))
    (hRank : ∀ i : Fin 33, near36DualDegree i.val ≤ (cutNbrs G (e i).val).card)
    (h3 : (cutNbrs G (e 1).val).card=3)
    (h3c : G.IsClique (↑(insert (e 1).val (cutNbrs G (e 1).val)) : Set V))
    (h6 : (cutNbrs G (e 12).val).card=6)
    (h6c : (cutNbrs G (e 12).val).card.choose 2 ≤ triangleCount G (e 12).val+1)
    (hc : G.Connected) (hshape : CanonicalShape G) (hn36 : Fintype.card V=36) :
    ∃ T : Finset V, CanOmit G T ∧ 18 ≤ T.card := by
  classical
  let H := highVertices G
  let N := cutNbrs G
  let u := (e 1).val
  let v := (e 12).val
  let C : Finset V := {u,v}
  let P := H\C
  obtain ⟨L1,L2,h12,hHL,hInd,hLow,hL1,hL2,hCover⟩ :=
    exists_low_cover_of_canonical G hc (by omega) hshape
  let L := L1∪L2
  have huH : u∈H := (e 1).prop
  have hvH : v∈H := (e 12).prop
  have huv : u≠v := fun h => (by decide : (1 : Fin 33) ≠ 12) (e.injective (Subtype.ext h))
  have hCH : C ⊆ H := insert_subset huH (singleton_subset_iff.mpr hvH)
  have hC : C.card=2 := by simp [C,huv]
  have hP : P.card=31 := by
    change (H\C).card=31
    rw [card_sdiff_of_subset hCH,hC,hh]
  have hPC : Disjoint P C := Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hPL : Disjoint (P∪C) L := Finset.disjoint_left.mpr (by
    intro w hw hwL
    exact (Finset.disjoint_left.mp hHL)
      ((mem_union.mp hw).elim (fun h => (mem_sdiff.mp h).1) (fun h => hCH h)) hwL)
  have hNP (w : V) (h : w∈P) : w∈H := (mem_sdiff.mp h).1
  have huN3 : (N u).card=3 := h3
  have hvN6 : (N v).card=6 := h6
  obtain ⟨B,hBN,hBc,hBad⟩ := nearCap_bad_set G v h6c
  let J := N v\B
  let I := N u
  have hGood (w : V) (hw : w∈J) : 6 ≤ (N w).card := by
    have h := nearCap_good_degree G v w B (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 hBad
    rwa [hvN6] at h
  have hBadD (w : V) (hw : w∈B) : 5 ≤ (N w).card := by
    have h2 : B.card=2 := hBc.resolve_left (fun h => (Nat.ne_of_gt (card_pos.mpr ⟨w,hw⟩)) h)
    have h := nearCap_bad_degree G v w B (hBN hw) hw hBN h2 hBad
    rw [hvN6] at h
    exact h
  have hvN (w : V) (hw : w∈N v) : 5 ≤ (N w).card := by
    by_cases h : w∈B
    · exact hBadD w h
    · exact (show 5≤6 by decide).trans (hGood w (mem_sdiff.mpr ⟨hw,h⟩))
  have huvc : ¬ G.Adj v u := by
    intro h
    have hh := hvN u (mem_cutNbrs.mpr h)
    omega
  have hIP : I ⊆ P := by
    intro w hw
    have h3c' : G.IsClique (↑(insert u (N u)) : Set V) := h3c
    have ht := clique_triangle_lower G (insert u (N u)) w (mem_insert_of_mem hw) h3c'
    have he : (insert u (N u)).card = 4 :=
      by rw [card_insert_of_notMem (fun uN => G.irrefl (mem_cutNbrs.mp uN)),huN3]
    rw [he] at ht
    refine mem_sdiff.mpr ⟨two_triangle_count_is_high G w ((show 2≤(4-1 : ℕ).choose 2 by decide).trans ht),?_⟩
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact G.irrefl (mem_cutNbrs.mp hw)
    · obtain rfl := mem_singleton.mp h
      exact huvc (mem_cutNbrs.mp hw).symm
  have hVP : N v ⊆ P := by
    intro w hw
    refine mem_sdiff.mpr ⟨mem_highVertices.mpr ((show 3 ≤ 5 by decide).trans (hvN w hw)),?_⟩
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact huvc (mem_cutNbrs.mp hw)
    · obtain rfl := mem_singleton.mp h
      exact G.irrefl (mem_cutNbrs.mp hw)
  have hJP : J ⊆ P := sdiff_subset.trans hVP
  have hBP : B ⊆ P := hBN.trans hVP
  have hI3 : I.card=3 := h3
  have hJc : J.card=6-B.card := by
    change (N v\B).card=_
    rw [card_sdiff_of_subset hBN,hvN6]
  have hXNo (x : V) (hx : x∈L) : Disjoint (N x) C := Finset.disjoint_left.mpr (by
    intro b hbc hc
    have hxb : x∈N b := mem_cutNbrs.mpr (mem_cutNbrs.mp hbc).symm
    rcases mem_insert.mp hc with rfl | rc
    · exact (Finset.disjoint_left.mp hHL) (hNP _ (hIP hxb)) hx
    · obtain rfl := mem_singleton.mp rc
      exact (Finset.disjoint_left.mp hHL) (hNP _ (hVP hxb)) hx)
  let D (w : V) := if w∈B then (N w).erase v else N w
  let status (w : V) : Fin 3 := if w∈B then 2 else if w∈J then 1 else 0
  let small (w : V) : Bool := decide (w∈I)
  let idx (w : V) : Fin 33 := if hw : w∈H then e.symm ⟨w,hw⟩ else 0
  let SVal (w : V) := near36DualRole (idx w).val (status w) (small w)
  have hSub (w : V) : D w ⊆ N w := by
    unfold D; split
    · exact erase_subset _ _
    · exact Subset.rfl
  have hLink (w c : V) (hc : c∈C) (hw : c∈D w) : N c ⊆ insert w (N w) := by
    rcases mem_insert.mp hc with rfl | hc
    · exact cutNbrs_sub_insert_of_simplicial G u w h3c (mem_cutNbrs.mpr (mem_cutNbrs.mp (hSub w hw)).symm)
    · obtain rfl := mem_singleton.mp hc
      have hwN : w∈N v := mem_cutNbrs.mpr (mem_cutNbrs.mp (hSub w hw)).symm
      have hwB : w∉B := by
        intro hh
        have hd : v ∈ (N w).erase v := by simpa only [D,hh,if_true] using hw
        exact notMem_erase _ _ hd
      exact nearCap_good_link G v w B hwN hwB hBad
  have hStatus1 (w : V) : status w=1 ↔ w∈J := by
    by_cases hB : w∈B
    · have hJ : w∉J := fun h => (mem_sdiff.mp h).2 hB
      simp [status,hB,hJ]
    · by_cases hJ : w∈J <;> simp [status,hB,hJ]
  have hStatus2 (w : V) : status w=2 ↔ w∈B := by
    by_cases hB : w∈B
    · simp [status,hB]
    · by_cases hJ : w∈J <;> simp [status,hB,hJ]
  have hDCard (w : V) :
      (D w).card = (N w).card - if w∈B then 1 else 0 := by
    by_cases hb : w∈B
    · have hvw : v∈N w := mem_cutNbrs.mpr (mem_cutNbrs.mp (hBN hb)).symm
      simp [D,hb,card_erase_of_mem hvw]
    · simp [D,hb]
  have hNom (w : V) (hw : w∈P) : near36DualDegree (idx w).val ≤ (N w).card := by
    have h := hRank (e.symm ⟨w,hNP w hw⟩)
    simpa only [idx,dif_pos (hNP w hw),Equiv.apply_symm_apply,N] using h
  have hRole (w : V) (hw : w∈P) : near36DualEff (idx w).val (status w) ≤ (D w).card := by
    have h := hNom w hw
    rw [hDCard]
    unfold near36DualEff
    by_cases hb : w∈B
    · have hg := hBadD w hb
      have he : status w = 2 := (hStatus2 w).mpr hb
      simp only [he,if_pos hb,show (2:Fin 3)≠1 by decide,if_false,if_true]
      exact Nat.sub_le_sub_right (max_le h hg) _
    · by_cases hj : w∈J
      · have hg := hGood w hj
        have he : status w = 1 := (hStatus1 w).mpr hj
        simp only [he,if_neg hb,show (1:Fin 3)≠2 by decide,if_false,if_true,Nat.sub_zero]
        exact max_le h hg
      · have he : status w = 0 := by simp [status,hb,hj]
        simp only [he,if_neg hb,show (0:Fin 3)≠2 by decide,show (0:Fin 3)≠1 by decide,if_false,max_eq_left (Nat.zero_le _),Nat.sub_zero]
        exact h
  have hMargP (w : V) (hw : w∈P) : SVal w ≤
      ((P.powersetCard 19).filter (fun K => w ∈ alwaysOmit N L C K)).card := by
    have hn : w∉D w := fun h => G.irrefl (mem_cutNbrs.mp (hSub w h))
    have hOffV : v∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
    have hOffU : u∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hD : 1≤near36DualEff (idx w).val (status w) ∧ near36DualEff (idx w).val (status w)≤10 := by
      have h_all : ∀ (i : Fin 33) (s : Fin 3),
          1≤near36DualEff i.val s ∧ near36DualEff i.val s≤10 := by decide +kernel
      exact h_all (idx w) (status w)
    have hC1 : decide (status w=1)=true → v∈D w ∧ v∉P := by
      intro h
      have hwJ : w∈J := (hStatus1 w).mp (of_decide_eq_true h)
      obtain ⟨hwN,hwB⟩ := mem_sdiff.mp hwJ
      exact ⟨by simpa only [D,if_neg hwB] using mem_cutNbrs.mpr (mem_cutNbrs.mp hwN).symm,hOffV⟩
    have hC2 : small w=true → u∈D w ∧ u∉P := by
      intro h
      have hwI : w∈I := of_decide_eq_true h
      have huN : u∈N w := mem_cutNbrs.mpr (mem_cutNbrs.mp hwI).symm
      refine ⟨?_,hOffU⟩
      unfold D
      split
      · exact mem_erase.mpr ⟨huv,huN⟩
      · exact huN
    have hCap : near36DualEff (idx w).val (status w)≤P.card-1 := by omega
    have hM := one_center_local_roles P C L N D w v u 19
      (near36DualEff (idx w).val (status w)) (decide (status w=1)) (small w) hw hPC hSub hLink hn
      hD.1 (hRole w hw) hCap hC1 hC2 huv.symm
    rw [hP] at hM
    by_cases h1 : status w=1 <;> by_cases h2 : small w=true <;>
      simpa [SVal,near36DualRole,h1,h2] using hM
  let BVal (w : V) := if w∈P then SVal w else
    if w∈C then alwaysCenterNumerator 31 (N w).card 19 else (31-(if w∈L1 then 2 else 1)).choose 19
  have hMarg (w : V) (hw : w∈P∪C∪L) : BVal w ≤
      ((P.powersetCard 19).filter (fun K => w ∈ alwaysOmit N L C K)).card := by
    rcases mem_union.mp hw with hwPC | hwL
    · rcases mem_union.mp hwPC with hwP | hwC
      · rw [show BVal w=SVal w from if_pos hwP]
        exact hMargP w hwP
      · have hwP : w∉P := fun h => (Finset.disjoint_left.mp hPC) h hwC
        have hNw : N w ⊆ P := by
          rcases mem_insert.mp hwC with rfl | hh
          · exact hIP
          · obtain rfl := mem_singleton.mp hh
            exact hVP
        rw [show BVal w=alwaysCenterNumerator 31 (N w).card 19 by simp only [BVal,hwP,hwC,if_false,if_true]]
        have hg := alwaysCenter_lower P L C N w 19 hwC hNw hPC
        rwa [hP] at hg
    · have hwP : w∉P := fun h => (Finset.disjoint_left.mp hPL) (mem_union_left _ h) hwL
      have hwC : w∉C := fun h => (Finset.disjoint_left.mp hPL) (mem_union_right _ h) hwL
      rw [show BVal w=(31-(if w∈L1 then 2 else 1)).choose 19 by simp only [BVal,hwP,hwC,if_false]]
      have hN : (P∩N w).card≤(if w∈L1 then 2 else 1) := by
        have hLe : (P∩N w).card≤(H∩N w).card :=
          card_le_card (fun _ h => mem_inter.mpr ⟨hNP _ (mem_inter.mp h).1,(mem_inter.mp h).2⟩)
        by_cases h : w∈L1
        · rw [if_pos h]; exact hLe.trans (hL1 w h)
        · rw [if_neg h]; exact hLe.trans (hL2 w ((mem_union.mp hwL).resolve_left h))
      have hh := alwaysLow_marginal P C L N 19 _ w hwL hwP (hXNo w hwL) (hLow w hwL) hN
      rwa [hP] at hh

  have hFloor : (∑ w ∈ P, near36DualFloor (idx w).val) = near36DualSum := by
    unfold near36DualSum
    let F (w : V) : ℤ := if w∈C then 0 else near36DualFloor (idx w).val
    have hPF : P=H.filter (fun w => w∉C) := by ext w; simp [P]
    rw [hPF,sum_filter]
    have he : (∑ w ∈ H, if w∉C then near36DualFloor (idx w).val else 0) = ∑ w ∈ H,F w := by
      apply sum_congr rfl
      intro w _
      by_cases h : w∈C <;> simp [F,h]
    rw [he,← Finset.sum_coe_sort]
    apply Fintype.sum_equiv e.symm
    intro w
    have hw : (e (e.symm w)).val=w.val := congrArg Subtype.val (e.apply_symm_apply w)
    have hu : w.val=u ↔ (e.symm w).val=1 := by
      constructor
      · intro h
        have eq : e.symm w = 1 := e.injective (Subtype.ext (hw.trans h))
        exact congrArg Fin.val eq
      · intro h
        have he : e.symm w = (1 : Fin 33) := Fin.ext h
        exact hw.symm.trans (congrArg (fun i => (e i).val) he)
    have hv : w.val=v ↔ (e.symm w).val=12 := by
      constructor
      · intro h
        have eq : e.symm w = 12 := e.injective (Subtype.ext (hw.trans h))
        exact congrArg Fin.val eq
      · intro h
        have he : e.symm w = (12 : Fin 33) := Fin.ext h
        exact hw.symm.trans (congrArg (fun i => (e i).val) he)
    have hIdx : idx w.val = e.symm w := by
      dsimp only [idx]
      rw [dif_pos (show w.val ∈ H from w.prop)]
    have hMem : w.val ∈ C ↔ (e.symm w).val=1 ∨ (e.symm w).val=12 := by
      simp only [C,mem_insert,mem_singleton,hu,hv]
    change (if w.val∈C then 0 else near36DualFloor (idx w.val).val) =
      (if (e.symm w).val=1 ∨ (e.symm w).val=12 then 0 else near36DualFloor (e.symm w).val)
    rw [hIdx]
    by_cases hp : w.val∈C
    · rw [if_pos hp,if_pos (hMem.mp hp)]
    · rw [if_neg hp,if_neg (fun h => hp (hMem.mpr h))]
  have hPrice :
      (∑ w ∈ P, near36Price (status w) (small w)) =
        (J.card : ℤ)*near36GoodPrice+(B.card : ℤ)*near36BadPrice+(I.card : ℤ)*near36SmallPrice := by
    have hE (w : V) : near36Price (status w) (small w) =
        ((if w∈J then near36GoodPrice else 0) + (if w∈B then near36BadPrice else 0)) +
          (if w∈I then near36SmallPrice else 0) := by
      by_cases hb : w∈B
      · have hj : w∉J := fun h => (mem_sdiff.mp h).2 hb
        by_cases hi : w∈I <;> simp [near36Price,status,small,hb,hj,hi]
      · by_cases hj : w∈J <;> by_cases hi : w∈I <;> simp [near36Price,status,small,hb,hj,hi]
    simp only [hE,Finset.sum_add_distrib]
    have hJ : (∑ w ∈ P, if w∈J then near36GoodPrice else 0) = (J.card : ℤ)*near36GoodPrice := by
      rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hJP]
      simp
    have hB : (∑ w ∈ P, if w∈B then near36BadPrice else 0) = (B.card : ℤ)*near36BadPrice := by
      rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hBP]
      simp
    have hI : (∑ w ∈ P, if w∈I then near36SmallPrice else 0) = (I.card : ℤ)*near36SmallPrice := by
      rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hIP]
      simp
    rw [hJ,hB,hI]
  have hDual : near36DualSum+(J.card : ℤ)*near36GoodPrice+
      (B.card : ℤ)*near36BadPrice+(I.card : ℤ)*near36SmallPrice ≤
        (↑(∑ w ∈ P,SVal w) : ℤ) := by
    have h : (∑ w ∈ P, (near36DualFloor (idx w).val+near36Price (status w) (small w))) ≤
        ∑ w ∈ P, (SVal w : ℤ) := sum_le_sum (fun w _ => near36_role_floor (idx w).val (status w) (small w))
    rw [sum_add_distrib,hFloor,hPrice] at h
    have hCast : (↑(∑ w ∈ P,SVal w) : ℤ) = ∑ w ∈ P,(SVal w : ℤ) := by push_cast; rfl
    rw [hCast]
    simpa only [add_assoc] using h
  have hPos : (31 : ℕ).choose 19*17 <
      (∑ w ∈ P,SVal w)+alwaysCenterNumerator 31 3 19+alwaysCenterNumerator 31 6 19+(2*(29 : ℕ).choose 19) := by
    let A := (31 : ℕ).choose 19
    let U := alwaysCenterNumerator 31 3 19
    let W := alwaysCenterNumerator 31 6 19
    let Z := (2*(29 : ℕ).choose 19)
    let S := ∑ w ∈ P,SVal w
    have hcombine (d : ℤ) (hd : d ≤ (S : ℤ))
        (hn : (A : ℤ)*17 < d+(U : ℤ)+(W : ℤ)+(Z : ℤ)) :
        A*17 < S+U+W+Z := by
      have hv : (A : ℤ)*17 < (S : ℤ)+(U : ℤ)+(W : ℤ)+(Z : ℤ) := by
        exact hn.trans_le (add_le_add_left (add_le_add_left (add_le_add_left hd _) _) _)
      exact_mod_cast hv
    rcases hBc with hB0 | hB2
    · have hJ : J.card=6 := by simp [hJc,hB0]
      rw [hB0,hJ,hI3] at hDual
      refine hcombine (near36DualSum+6*near36GoodPrice+0*near36BadPrice+3*near36SmallPrice) ?_ ?_
      · simpa only [Nat.cast_ofNat,Nat.cast_zero] using hDual
      · simpa only [Bool.false_eq_true,if_false,fastChoose_eq,fastAlwaysCenter_eq,Nat.cast_mul,Nat.cast_ofNat,A,U,W,Z] using near36_dual_scores false
    · have hJ : J.card=4 := by rw [hJc,hB2]
      rw [hB2,hJ,hI3] at hDual
      refine hcombine (near36DualSum+4*near36GoodPrice+2*near36BadPrice+3*near36SmallPrice) ?_ ?_
      · simpa only [Nat.cast_ofNat] using hDual
      · simpa only [if_true,fastChoose_eq,fastAlwaysCenter_eq,Nat.cast_mul,Nat.cast_ofNat,A,U,W,Z] using near36_dual_scores true
  let Low := L1.card*(29 : ℕ).choose 19 + L2.card*(30 : ℕ).choose 19
  have hLowBudget : 2*(29 : ℕ).choose 19≤Low := by
    have hL : 2≤L1.card+2*L2.card := by
      rw [hn36,hh] at hCover
      exact hCover
    have hPair := pair_bonus_dominates 31 19 (by decide) (by decide)
    calc
      _ ≤ (L1.card+2*L2.card)*(29 : ℕ).choose 19 := Nat.mul_le_mul_right _ hL
      _ = L1.card*(29 : ℕ).choose 19 + L2.card*(2*(29 : ℕ).choose 19) := by
        rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
      _ ≤ Low := Nat.add_le_add_left (Nat.mul_le_mul_left _ hPair) _
  have hSum : (∑ w ∈ P∪C∪L,BVal w) =
      (∑ w ∈ P,SVal w)+alwaysCenterNumerator 31 3 19+alwaysCenterNumerator 31 6 19+Low := by
    rw [sum_union hPL,sum_union hPC]
    have h1 : (∑ w ∈ P,BVal w) = ∑ w ∈ P,SVal w :=
      sum_congr rfl fun w hw => if_pos hw
    have huP : u∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hvP : v∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
    have h2 : (∑ w ∈ C,BVal w) = alwaysCenterNumerator 31 3 19+alwaysCenterNumerator 31 6 19 := by
      have hf : v ∈ C := mem_insert_of_mem (mem_singleton_self _)
      have hg : u ∈ C := mem_insert_self _ _
      change (∑ w ∈ insert u {v}, BVal w) = _
      rw [sum_insert (fun h => huv (mem_singleton.mp h)),sum_singleton]
      simp only [BVal,huP,hvP,hg,hf,if_false,if_true,huN3,hvN6]
    have h3 : (∑ w ∈ L,BVal w)=Low := by
      have hNP (w : V) (hw : w∈L) : w∉P := fun h => (Finset.disjoint_left.mp hPL) (mem_union_left _ h) hw
      have hNC (w : V) (hw : w∈L) : w∉C := fun h => (Finset.disjoint_left.mp hPL) (mem_union_right _ h) hw
      have hl := alwaysLow_sum_formula P L1 L2 19 BVal h12
        (fun w hw => by
          have h : w∈L := mem_union_left _ hw
          simp only [BVal,hNP w h,hNC w h,hw,if_false,if_true,hP])
        (fun w hw => by
          have h : w∈L := mem_union_right _ hw
          have hn : w∉L1 := fun he => (Finset.disjoint_left.mp h12) he hw
          simp only [BVal,hNP w h,hNC w h,hn,if_false,hP])
      rw [hP] at hl
      exact hl
    rw [h1,h2,h3]
    simp only [add_assoc]
  have hScore : P.card.choose 19*17 < ∑ w ∈ P∪C∪L,BVal w := by
    rw [hP,hSum]
    exact hPos.trans_le (Nat.add_le_add_left hLowBudget _)
  obtain ⟨T,ht,hs⟩ := mixed_always_apply_marginals G P C L 19 17 BVal hInd hMarg hScore
  exact ⟨T,ht,hs⟩

theorem canonical_near36_double_branch (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=36) (hh : (highVertices G).card=33)
    (r : Near36Profile G false) (hu : r.upper=false) (hm : nearCode r.near=112) :
    ∃ T : Finset V, CanOmit G T ∧ 18≤T.card := by
  classical
  have hD (i : Fin 33) : near36DualDegree i.val≤(cutNbrs G (r.e i).val).card := by
    have h := r.degree i
    rw [hu,near36_dual_exception_rank r.near hm i] at h
    exact h
  have hj : r.near (3 : Fin 7)=false := (near37Code112_bits r.near hm).2.2.2.1
  obtain ⟨i,hi,hD6,hN⟩ := r.nearCenters 3 hj
  have he : i=(12 : Fin 33) := Fin.ext (hi.trans (by decide))
  subst i
  exact near36_double_actual G hh r.e hD (r.cap hu).1 (r.cap hu).2 hD6 hN hc hshape hn

#print axioms near36_double_actual
#print axioms canonical_near36_double_branch
end Wowii384b.Kernel
