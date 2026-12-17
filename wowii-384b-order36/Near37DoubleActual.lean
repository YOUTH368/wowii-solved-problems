
import Near37MixedApply

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 140000 in
set_option maxRecDepth 9000 in
/-- Exact double-center residual, isolated from the finite selection of its
two centers. The prices allow a negative contribution for the genuinely
unusable marked neighbor; each slot lower bound is checked independently. -/
theorem near37_double_actual (G : SimpleGraph V)
    (hh : (highVertices G).card=35) (e : Fin 35 ≃ (highVertices G : Set V))
    (hRank : ∀ i : Fin 35, near37Degree i.val ≤ (cutNbrs G (e i).val).card)
    (h3 : (cutNbrs G (e 1).val).card=3)
    (h3c : G.IsClique (↑(insert (e 1).val (cutNbrs G (e 1).val)) : Set V))
    (h6 : (cutNbrs G (e 12).val).card=6)
    (h6c : (cutNbrs G (e 12).val).card.choose 2 ≤ triangleCount G (e 12).val+1)
    (x : V) (hx : x ∉ highVertices G) (hx2 : (cutNbrs G x).card=2) :
    ∃ T : Finset V, CanOmit G T ∧ 19 ≤ T.card := by
  classical
  let H := highVertices G
  let N := cutNbrs G
  let u := (e 1).val
  let v := (e 12).val
  let C : Finset V := {u,v}
  let P := H\C
  let L : Finset V := {x}
  have huH : u∈H := (e 1).prop
  have hvH : v∈H := (e 12).prop
  have huv : u≠v := fun h => (by decide : (1 : Fin 35) ≠ 12) (e.injective (Subtype.ext h))
  have hCH : C ⊆ H := insert_subset huH (singleton_subset_iff.mpr hvH)
  have hC : C.card=2 := by simp [C,huv]
  have hP : P.card=33 := by
    change (H\C).card=33
    rw [card_sdiff_of_subset hCH,hC,hh]
  have hPC : Disjoint P C := Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hPL : Disjoint (P∪C) L := Finset.disjoint_left.mpr (by
    intro w hw hwL
    obtain rfl := mem_singleton.mp hwL
    exact hx ((mem_union.mp hw).elim (fun h => (mem_sdiff.mp h).1) (fun h => hCH h)))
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
  have hXNo : Disjoint (N x) C := Finset.disjoint_left.mpr (by
    intro b hbc hc
    have hxb : x∈N b := mem_cutNbrs.mpr (mem_cutNbrs.mp hbc).symm
    rcases mem_insert.mp hc with rfl | rc
    · exact hx (hNP _ (hIP hxb))
    · obtain rfl := mem_singleton.mp rc
      exact hx (hNP _ (hVP hxb)))
  let D (w : V) := if w∈B then (N w).erase v else N w
  let status (w : V) : Fin 3 := if w∈B then 2 else if w∈J then 1 else 0
  let small (w : V) : Bool := decide (w∈I)
  let idx (w : V) : Fin 35 := if hw : w∈H then e.symm ⟨w,hw⟩ else 0
  let SVal (w : V) := role37Score (idx w).val (status w) (small w)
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
  have hNom (w : V) (hw : w∈P) : near37Degree (idx w).val ≤ (N w).card := by
    have h := hRank (e.symm ⟨w,hNP w hw⟩)
    simpa only [idx,dif_pos (hNP w hw),Equiv.apply_symm_apply,N] using h
  have hRole (w : V) (hw : w∈P) : roleEffectiveDegree (idx w).val (status w) ≤ (D w).card := by
    have h := hNom w hw
    rw [hDCard]
    unfold roleEffectiveDegree
    by_cases hb : w∈B
    · have hg := hBadD w hb
      have he : status w = 2 := (hStatus2 w).mpr hb
      simp only [he,if_pos hb,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false,if_true]
      exact Nat.sub_le_sub_right (max_le h hg) _
    · by_cases hj : w∈J
      · have hg := hGood w hj
        have he : status w = 1 := (hStatus1 w).mpr hj
        simp only [he,if_neg hb,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,if_false,if_true,Nat.sub_zero]
        exact max_le h hg
      · have he : status w = 0 := by simp [status,hb,hj]
        simp only [he,if_neg hb,show (0:Fin 3)≠2 by decide,if_false,if_true,max_eq_left (Nat.zero_le _),Nat.sub_zero]
        exact h
  have hMargP (w : V) (hw : w∈P) : SVal w ≤
      ((P.powersetCard 20).filter (fun K => w ∈ alwaysOmit N L C K)).card := by
    have hn : w∉D w := fun h => G.irrefl (mem_cutNbrs.mp (hSub w h))
    have hOffV : v∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
    have hOffU : u∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    apply mixed_always_local_role P C L N D w hP hw hPC hSub hLink hn (idx w) (status w) (small w) (hRole w hw) v u huv.symm
    · intro h
      have hwJ : w∈J := (hStatus1 w).mp h
      obtain ⟨hwN,hwB⟩ := mem_sdiff.mp hwJ
      exact ⟨by simpa only [D,if_neg hwB] using mem_cutNbrs.mpr (mem_cutNbrs.mp hwN).symm,hOffV⟩
    · intro h
      have hwI : w∈I := of_decide_eq_true h
      have huN : u∈N w := mem_cutNbrs.mpr (mem_cutNbrs.mp hwI).symm
      refine ⟨?_,hOffU⟩
      unfold D
      split
      · exact mem_erase.mpr ⟨huv,huN⟩
      · exact huN
  let BVal (w : V) := if w∈P then SVal w else
    if w∈C then alwaysCenterNumerator 33 (N w).card 20 else (31 : ℕ).choose 20
  have hMarg (w : V) (hw : w∈P∪C∪L) : BVal w ≤
      ((P.powersetCard 20).filter (fun K => w ∈ alwaysOmit N L C K)).card := by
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
        rw [show BVal w=alwaysCenterNumerator 33 (N w).card 20 by simp only [BVal,hwP,hwC,if_false,if_true]]
        have hg := alwaysCenter_lower P L C N w 20 hwC hNw hPC
        rwa [hP] at hg
    · have hwx : w=x := mem_singleton.mp hwL
      subst w
      have hxP : x∉P := fun hp => hx (hNP x hp)
      have hxC : x∉C := fun h => hx (hCH h)
      have hN : (P∩N x).card≤2 := (card_le_card inter_subset_right).trans hx2.le
      have hl := low_nominal_lower P L N x 20 2 (mem_singleton_self _) hx2.ge hN
      rw [hP] at hl
      have hTransfer : ((P.powersetCard 20).filter (fun K => x∈augmentOmit N L K)).card ≤
          ((P.powersetCard 20).filter (fun K => x∈alwaysOmit N L C K)).card := by
        apply Finset.card_le_card
        intro K hK
        obtain ⟨hK,hxO⟩ := mem_filter.mp hK
        have hNotK : x ∉ K := fun h => hxP ((mem_powersetCard.mp hK).1 h)
        have hxLow : x∈omitLow N L K := (mem_union.mp hxO).resolve_left (fun h => hNotK (omitMarked_subset _ _ h))
        obtain ⟨hxL,hd,hD2⟩ := mem_filter.mp hxLow
        have hlow' : x ∈ omitLow N L (K∪C) :=
          mem_filter.mpr ⟨hxL,Finset.disjoint_union_right.mpr ⟨hd,hXNo⟩,hD2⟩
        exact mem_filter.mpr ⟨hK,augment_subset_withCapOmissions N L C (K∪C) (mem_union_right _ hlow')⟩
      rw [show BVal x=(31 : ℕ).choose 20 by simp only [BVal,hxP,hxC,if_false]]
      exact hl.trans hTransfer

  have hFloor : (∑ w ∈ P, near37DualFloor (idx w).val) = 9710175696 := by
    rw [← near37_dual_total]
    let F (w : V) : ℤ := if w∈C then 0 else near37DualFloor (idx w).val
    have hPF : P=H.filter (fun w => w∉C) := by ext w; simp [P]
    rw [hPF,sum_filter]
    have he : (∑ w ∈ H, if w∉C then near37DualFloor (idx w).val else 0) = ∑ w ∈ H,F w := by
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
        have he : e.symm w = (1 : Fin 35) := Fin.ext h
        exact hw.symm.trans (congrArg (fun i => (e i).val) he)
    have hv : w.val=v ↔ (e.symm w).val=12 := by
      constructor
      · intro h
        have eq : e.symm w = 12 := e.injective (Subtype.ext (hw.trans h))
        exact congrArg Fin.val eq
      · intro h
        have he : e.symm w = (12 : Fin 35) := Fin.ext h
        exact hw.symm.trans (congrArg (fun i => (e i).val) he)
    have hIdx : idx w.val = e.symm w := by
      dsimp only [idx]
      rw [dif_pos (show w.val ∈ H from w.prop)]
    have hMem : w.val ∈ C ↔ (e.symm w).val=1 ∨ (e.symm w).val=12 := by
      simp only [C,mem_insert,mem_singleton,hu,hv]
    change (if w.val∈C then 0 else near37DualFloor (idx w.val).val) =
      (if (e.symm w).val=1 ∨ (e.symm w).val=12 then 0 else near37DualFloor (e.symm w).val)
    rw [hIdx]
    by_cases hp : w.val∈C
    · rw [if_pos hp,if_pos (hMem.mp hp)]
    · rw [if_neg hp,if_neg (fun h => hp (hMem.mpr h))]
  have hPrice :
      (∑ w ∈ P, role37Price (status w) (small w)) =
        (J.card : ℤ)*near37GoodPrice+(B.card : ℤ)*near37BadPrice+(I.card : ℤ)*near37SmallPrice := by
    have hE (w : V) : role37Price (status w) (small w) =
        ((if w∈J then near37GoodPrice else 0) + (if w∈B then near37BadPrice else 0)) +
          (if w∈I then near37SmallPrice else 0) := by
      by_cases hb : w∈B
      · have hj : w∉J := fun h => (mem_sdiff.mp h).2 hb
        by_cases hi : w∈I <;> simp [role37Price,status,small,hb,hj,hi]
      · by_cases hj : w∈J <;> by_cases hi : w∈I <;> simp [role37Price,status,small,hb,hj,hi]
    simp only [hE,Finset.sum_add_distrib]
    have hJ : (∑ w ∈ P, if w∈J then near37GoodPrice else 0) = (J.card : ℤ)*near37GoodPrice := by
      rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hJP]
      simp
    have hB : (∑ w ∈ P, if w∈B then near37BadPrice else 0) = (B.card : ℤ)*near37BadPrice := by
      rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hBP]
      simp
    have hI : (∑ w ∈ P, if w∈I then near37SmallPrice else 0) = (I.card : ℤ)*near37SmallPrice := by
      rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hIP]
      simp
    rw [hJ,hB,hI]
  have hDual : (9710175696 : ℤ)+(J.card : ℤ)*near37GoodPrice+
      (B.card : ℤ)*near37BadPrice+(I.card : ℤ)*near37SmallPrice ≤
        (↑(∑ w ∈ P,SVal w) : ℤ) := by
    have h : (∑ w ∈ P, (near37DualFloor (idx w).val+role37Price (status w) (small w))) ≤
        ∑ w ∈ P, (SVal w : ℤ) := sum_le_sum (fun w _ => near37_role_floor (idx w).val (status w) (small w))
    rw [sum_add_distrib,hFloor,hPrice] at h
    have hCast : (↑(∑ w ∈ P,SVal w) : ℤ) = ∑ w ∈ P,(SVal w : ℤ) := by push_cast; rfl
    rw [hCast]
    simpa only [add_assoc] using h
  have hPos : (33 : ℕ).choose 20*18 <
      (∑ w ∈ P,SVal w)+alwaysCenterNumerator 33 3 20+alwaysCenterNumerator 33 6 20+(31 : ℕ).choose 20 := by
    let A := (33 : ℕ).choose 20
    let U := alwaysCenterNumerator 33 3 20
    let W := alwaysCenterNumerator 33 6 20
    let Z := (31 : ℕ).choose 20
    let S := ∑ w ∈ P,SVal w
    have hcombine (d : ℤ) (hd : d ≤ (S : ℤ))
        (hn : (A : ℤ)*18 < d+(U : ℤ)+(W : ℤ)+(Z : ℤ)) :
        A*18 < S+U+W+Z := by
      have hv : (A : ℤ)*18 < (S : ℤ)+(U : ℤ)+(W : ℤ)+(Z : ℤ) := by
        exact hn.trans_le (add_le_add_left (add_le_add_left (add_le_add_left hd _) _) _)
      exact_mod_cast hv
    rcases hBc with hB0 | hB2
    · have hJ : J.card=6 := by simp [hJc,hB0]
      rw [hB0,hJ,hI3] at hDual
      refine hcombine (9710175696+6*near37GoodPrice+0*near37BadPrice+3*near37SmallPrice) ?_ ?_
      · simpa only [Nat.cast_ofNat,Nat.cast_zero] using hDual
      · simpa only [Bool.false_eq_true,if_false] using near37_two_center_scores false
    · have hJ : J.card=4 := by rw [hJc,hB2]
      rw [hB2,hJ,hI3] at hDual
      refine hcombine (9710175696+4*near37GoodPrice+2*near37BadPrice+3*near37SmallPrice) ?_ ?_
      · simpa only [Nat.cast_ofNat] using hDual
      · simpa only [if_true] using near37_two_center_scores true
  have hSum : (∑ w ∈ P∪C∪L,BVal w) =
      (∑ w ∈ P,SVal w)+alwaysCenterNumerator 33 3 20+alwaysCenterNumerator 33 6 20+(31 : ℕ).choose 20 := by
    rw [sum_union hPL,sum_union hPC]
    have h1 : (∑ w ∈ P,BVal w) = ∑ w ∈ P,SVal w :=
      sum_congr rfl fun w hw => if_pos hw
    have huP : u∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hvP : v∉P := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
    have hxP : x∉P := fun h => hx (hNP _ h)
    have hxC : x∉C := fun h => hx (hCH h)
    have h2 : (∑ w ∈ C,BVal w) = alwaysCenterNumerator 33 3 20+alwaysCenterNumerator 33 6 20 := by
      have hf : v ∈ C := mem_insert_of_mem (mem_singleton_self _)
      have hg : u ∈ C := mem_insert_self _ _
      change (∑ w ∈ insert u {v}, BVal w) = _
      rw [sum_insert (fun h => huv (mem_singleton.mp h)),sum_singleton]
      simp only [BVal,huP,hvP,hg,hf,if_false,if_true,huN3,hvN6]
    have h3 : (∑ w ∈ L,BVal w) = (31 : ℕ).choose 20 := by
      rw [show L={x} from rfl,sum_singleton]
      simp only [BVal,hxP,hxC,if_false]
    rw [h1,h2,h3,← Nat.add_assoc]
  have hScore : P.card.choose 20*18 < ∑ w ∈ P∪C∪L,BVal w := by
    rw [hP,hSum]
    exact hPos
  obtain ⟨T,ht,hs⟩ := mixed_always_apply_marginals G P C L 20 18 BVal
    (by
      intro a ha b hb
      obtain rfl := mem_singleton.mp ha
      obtain rfl := mem_singleton.mp hb
      exact fun h => G.irrefl (mem_cutNbrs.mp h)) hMarg hScore
  exact ⟨T,ht,hs⟩

#print axioms near37_double_actual
end Wowii384b.Kernel
