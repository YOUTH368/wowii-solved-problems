
import Order39Structure

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Apply the finite slot bounds to actual marks. The arbitrary low weight
is justified separately from the singleton/pair decomposition. -/
theorem forty_sponsor_omission (G : SimpleGraph V)
    (extra : Bool) (m : Mask40) (P A B C S : Finset V)
    (e : Fin (fortyHigh extra) ≃ (P : Set V)) (hP : P.card = fortyHigh extra)
    (hSP : S ⊆ P) (hAB : Disjoint A B) (hPL : Disjoint P (A∪B))
    (hind : ∀ a ∈ A∪B, ∀ b ∈ A∪B, a ∉ cutNbrs G b)
    (hLow : ∀ v ∈ A∪B, 2 ≤ (cutNbrs G v).card)
    (hLA : ∀ v ∈ A, (P ∩ cutNbrs G v).card ≤ 2)
    (hLB : ∀ v ∈ B, (P ∩ cutNbrs G v).card ≤ 1)
    (hAct : ∀ i : Fin (fortyHigh extra), fortyDegree m i.val ≤ (cutNbrs G (e i).val).card)
    (hS : ∀ v ∈ S, v ∉ C ∧ ∃ a ∈ cutNbrs G v, capPromise (cutNbrs G) P C v a)
    (hScore :
      let h := fortyHigh extra
      let k := fortyK extra m
      h.choose k*19 < fortyBase h k m +
        (A.card*(h-2).choose k+B.card*(h-1).choose k) + fortyGain h k S.card) :
    ∃ T : Finset V, CanOmit G T ∧ 20 ≤ T.card := by
  classical
  let h := fortyHigh extra
  let k := fortyK extra m
  let N := cutNbrs G
  let L := A∪B
  let O := withCapOmissions N L C
  let dg (v : V) := if hv : v ∈ P then fortyDegree m (e.symm ⟨v,hv⟩).val else 0
  let H d := nominalNumerator h d k
  let Q d := oneFixedNumerator h d k
  let X (v : V) := if v ∈ S then Q (dg v)-H (dg v) else 0
  let r (v : V) := if v ∈ A then 2 else 1
  let u (v : V) := if v ∈ P then H (dg v)+X v else (h-r v).choose k
  let Big := S.filter (fun v => 10 ≤ dg v)
  have h37 : 37 ≤ h := by cases extra <;> decide
  have hd (v : V) (hv : v ∈ P) : dg v = fortyDegree m (e.symm ⟨v,hv⟩).val := dif_pos hv
  have hBounds (v : V) (hv : v ∈ P) :
      3 ≤ dg v ∧ dg v ≤ 10 ∧ (dg v = 10 → 34 ≤ (e.symm ⟨v,hv⟩).val ∧ (e.symm ⟨v,hv⟩).val < 37) := by
    rw [hd v hv]
    exact fortyDegree_bounds m _
  have hLocal (v : V) (hv : v ∈ P) :
      H (dg v) ≤ Q (dg v) ∧
      (dg v ≤ 9 → Q 9-H 9 ≤ Q (dg v)-H (dg v)) ∧ Q 10-H 10 ≤ Q (dg v)-H (dg v) := by
    have hl := hBounds v hv
    exact fortyLocal extra m ⟨dg v,by omega⟩ hl.1
  have hCompare : Q 10-H 10 ≤ Q 9-H 9 := by
    have h9 : (9 : Fin 11).val = (9 : ℕ) := by decide
    simpa only [h9] using (fortyLocal extra m (9 : Fin 11) (by decide)).2.2
  have hBig : Big.card ≤ 3 := by
    let T := (univ : Finset (Fin h)).filter (fun i => 34 ≤ i.val ∧ i.val < 37)
    have hTc : T.card = 3 := by
      change ((univ : Finset (Fin (fortyHigh extra))).filter (fun i => 34 ≤ i.val ∧ i.val<37)).card = 3
      cases extra <;> decide
    let f (v : V) (hv : v ∈ Big) : Fin h := e.symm ⟨v,hSP (mem_filter.mp hv).1⟩
    have hT : Big.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun v => if hv : v ∈ Big then f v hv else ⟨0,by omega⟩)
      · intro v hv
        change v ∈ Big at hv
        simp only [dif_pos hv]
        have hp := hSP (mem_filter.mp hv).1
        have hn := (mem_filter.mp hv).2
        have he : dg v = 10 := le_antisymm (hBounds v hp).2.1 hn
        exact mem_filter.mpr ⟨mem_univ _,(hBounds v hp).2.2 he⟩
      · intro a ha b hb he
        change a ∈ Big at ha
        change b ∈ Big at hb
        simp only [dif_pos ha,dif_pos hb] at he
        exact congrArg Subtype.val (e.symm.injective he)
    exact hT.trans hTc.le
  have hTier : fortyGain h k S.card ≤ ∑ v ∈ S, (Q (dg v)-H (dg v)) :=
    two_tier_gain_lower S Big (fun v => Q (dg v)-H (dg v)) (Q 10-H 10) (Q 9-H 9) 3 hCompare
      hBig (fun v hv => (hLocal v (hSP hv)).2.2)
      (fun v hv hnot => (hLocal v (hSP hv)).2.1 (by
        have hn : ¬ 10 ≤ dg v := fun hh => hnot (mem_filter.mpr ⟨hv,hh⟩)
        omega))
  have hsX : (∑ v ∈ P, X v) = ∑ v ∈ S, (Q (dg v)-H (dg v)) := by
    change (∑ v ∈ P, if v∈S then Q (dg v)-H (dg v) else 0) = _
    rw [← Finset.sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
  have hHigh : (∑ v ∈ P, u v) = fortyBase h k m + ∑ v ∈ P, X v := by
    have hLoc : (∑ v ∈ P, u v) = ∑ v ∈ P, (H (dg v)+X v) :=
      sum_congr rfl (fun v hv => if_pos hv)
    rw [hLoc,sum_add_distrib]
    apply congrArg (fun z : ℕ => z + ∑ v ∈ P,X v)
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv e.symm _ _ (fun v => by simp only [hd v.val v.prop,H])
  have hLowSum : (∑ v ∈ L, u v) = A.card*(h-2).choose k + B.card*(h-1).choose k := by
    rw [Finset.sum_union hAB]
    have hA : (∑ v ∈ A, u v) = A.card*(h-2).choose k := by
      have he : (∑ v ∈ A, u v) = ∑ _v ∈ A, (h-2).choose k := by
        apply sum_congr rfl
        intro v hv
        have hn : v ∉ P := fun x => (Finset.disjoint_left.mp hPL) x (mem_union_left _ hv)
        simp [u,r,hv,hn]
      rw [he]; simp
    have hB : (∑ v ∈ B, u v) = B.card*(h-1).choose k := by
      have he : (∑ v ∈ B, u v) = ∑ _v ∈ B, (h-1).choose k := by
        apply sum_congr rfl
        intro v hv
        have hn : v ∉ P := fun x => (Finset.disjoint_left.mp hPL) x (mem_union_right _ hv)
        have ha : v ∉ A := fun x => (Finset.disjoint_left.mp hAB) x hv
        simp [u,r,ha,hn]
      rw [he]; simp
    rw [hA,hB]
  have hMarg (v : V) (hv : v ∈ P∪L) :
      u v ≤ ((P.powersetCard k).filter (fun K => v ∈ O K)).card := by
    rcases mem_union.mp hv with hp | hl
    · rw [show u v = H (dg v)+X v from if_pos hp]
      have ha : dg v ≤ (N v).card := by
        rw [hd v hp]
        simpa only [Equiv.apply_symm_apply] using hAct (e.symm ⟨v,hp⟩)
      have hb := hBounds v hp
      have hcap : dg v ≤ P.card-1 := by change P.card=h at hP; omega
      have hself : v ∉ N v := fun h => G.irrefl (mem_cutNbrs.1 h)
      by_cases hs : v ∈ S
      · obtain ⟨hvc,a,haN,haP⟩ := hS v hs
        have hl := fixed_promise_cap_marginal P L C N v a (dg v) k hp hvc hself haN haP
          (by omega) ha hcap
        rw [hP] at hl
        have hHQ := (hLocal v hp).1
        have hEq : H (dg v)+X v = Q (dg v) := by
          rw [show X v = Q (dg v)-H (dg v) from if_pos hs]
          omega
        rw [hEq]
        exact hl
      · rw [show X v = 0 from if_neg hs,Nat.add_zero]
        have hh := actual_degree_baseline P N v (dg v) k hp hself ha hcap
        rw [hP] at hh
        apply hh.trans
        apply omission_incidence_mono _ _ _ (fun K _ => ?_) v
        intro _ ha
        exact augment_subset_withCapOmissions N L C K (mem_union_left _ ha)
    · have hp : v ∉ P := fun hp => (Finset.disjoint_left.mp hPL) hp hl
      rw [show u v = (h-r v).choose k from if_neg hp]
      have hr : (P∩N v).card ≤ r v := by
        by_cases ha : v ∈ A
        · simpa [r,ha] using hLA v ha
        · simpa [r,ha] using hLB v ((mem_union.mp hl).resolve_left ha)
      have hb := low_nominal_lower P L N v k (r v) hl (hLow v hl) hr
      rw [hP] at hb
      exact hb.trans (omission_incidence_mono _ _ _ (fun K _ =>
        augment_subset_withCapOmissions N L C K) v)
  have hNP : (P.powersetCard k).card*19 < ∑ v ∈ P∪L,u v := by
    rw [card_powersetCard,hP,Finset.sum_union hPL,hHigh,hLowSum]
    change h.choose k*19 < _
    have hG : fortyGain h k S.card ≤ ∑ v ∈ P, X v := hsX.symm ▸ hTier
    change h.choose k*19 < fortyBase h k m +
      (A.card*(h-2).choose k+B.card*(h-1).choose k)+fortyGain h k S.card at hScore
    exact hScore.trans_le (by
      rw [Nat.add_right_comm]
      exact Nat.add_le_add_right (Nat.add_le_add_left hG _) _)
  obtain ⟨K,_,hK⟩ := exists_omission_gt_of_lower_bounds (P∪L) (P.powersetCard k)
    O (fun K hK => withCapOmissions_subset P L C K N (mem_powersetCard.mp hK).1)
    19 u hMarg hNP
  refine ⟨O K,?_,hK⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound N L C K
    (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hind v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

#print axioms forty_sponsor_omission
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem two_low_reserve_seed (U W K : Finset V) (m : ℕ)
    (hWU : W ⊆ U) (hK : K ⊆ U) (hW : W.card ≤ 4) (hKc : K.card = 3)
    (hm : 3 ≤ m) (hSmall : m = 3 → U.card ≤ 6) :
    ∃ R : Finset V, W ⊆ R ∧ R ⊆ U ∧ R.card ≤ m+2 ∧ 2 ≤ (R∩K).card := by
  classical
  have hg : W.card+(2-(W∩K).card) ≤ m+2 := by
    by_cases h4 : 4 ≤ m
    · omega
    · have hU : U.card ≤ 6 := hSmall (by omega)
      have hI := card_inter_ge_of_small_complement U W K hWU hK
      omega
  obtain ⟨R,hWR,hRU,hHit,hR⟩ := extend_reserve_two U W K hWU hK (by omega)
  exact ⟨R,hWR,hRU,hR.trans hg,hHit⟩

theorem forty_reserve_omission (G : SimpleGraph V) (extra : Bool)
    (c : Fin 6 ↪ V) (I : Finset (Fin 6)) (A : Finset V)
    (hP : (highVertices G).card = fortyHigh extra)
    (hI : 3 ≤ I.card) (ha : A.card = 39-fortyHigh extra)
    (hIH : I.map c ⊆ highVertices G)
    (hANP : Disjoint A (highVertices G))
    (hLow : ∀ v ∈ A, (cutNbrs G v).card = 2)
    (hN : ∀ j ∈ I, (cutNbrs G (c j)).card = j.val+3)
    (hAll : ∀ v ∈ A∪I.map c, cutNbrs G v ⊆ highVertices G \ (A∪I.map c))
    (hcl : ∀ v ∈ A∪I.map c, G.IsClique (↑(cutNbrs G v) : Set V))
    (hU : let n := ((A∪I.map c).biUnion (cutNbrs G)).card
      if extra then n ≤ I.card+2 else n ≤ I.card+4 ∧ (I.card = 3 → n ≤ 6)) :
    ∃ T : Finset V, CanOmit G T ∧ 20 ≤ T.card := by
  classical
  let h := fortyHigh extra
  let P := highVertices G
  let C := A∪I.map c
  let U := C.biUnion (cutNbrs G)
  let W := A.biUnion (cutNbrs G)
  let q := I.card+A.card
  have hWU : W ⊆ U := by
    intro v hv
    obtain ⟨w,hw,hn⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨w,mem_union_left _ hw,hn⟩
  have hW : W.card ≤ 2*A.card := by
    have hS : (∑ v ∈ A, (cutNbrs G v).card) = A.card*2 := by
      rw [show (∑ v ∈ A, (cutNbrs G v).card) = ∑ _v ∈ A, 2 from sum_congr rfl hLow]
      simp
    exact card_biUnion_le.trans (hS.trans (Nat.mul_comm _ _)).le
  have hAC : Disjoint A (I.map c) := Finset.disjoint_left.mpr
    (fun _ ha hi => (Finset.disjoint_left.mp hANP) ha (hIH hi))
  have hC : C.card = q := by
    change (A∪I.map c).card = I.card + A.card
    rw [card_union_of_disjoint hAC,card_map,Nat.add_comm]
  have hCP : P ∩ C = I.map c := by
    ext v
    constructor
    · intro hv
      exact (mem_union.mp (mem_inter.mp hv).2).resolve_left
        (fun ha => (Finset.disjoint_left.mp hANP) ha (mem_inter.mp hv).1)
    · intro hv
      exact mem_inter.mpr ⟨hIH hv,mem_union_right _ hv⟩
  have hOut : (P\C).card+I.card = h := by
    have hs := card_sdiff_add_card_inter P C
    rw [hCP,card_map,hP] at hs
    exact hs
  have hNU (v : V) (hv : v ∈ C) : cutNbrs G v ⊆ U := fun _ h => mem_biUnion.mpr ⟨v,hv,h⟩
  by_cases he : extra = false
  · have hHa : h = 37 := by simp [h,he,fortyHigh]
    have hA : A.card = 2 := by change A.card=39-h at ha; omega
    have hU4 : U.card ≤ I.card+4 ∧ (I.card = 3 → U.card ≤ 6) := by simpa [he] using hU
    by_cases h0 : (0 : Fin 6) ∈ I
    · let K := cutNbrs G (c 0)
      have hK : K ⊆ U := hNU (c 0) (mem_union_right _ (mem_map.mpr ⟨0,h0,rfl⟩))
      have hKc : K.card = 3 := hN 0 h0
      obtain ⟨R,hWR,hRU,hRc,hRHit⟩ :=
        two_low_reserve_seed U W K I.card hWU hK (by omega) hKc hI hU4.2
      obtain ⟨Z,hRZ,hZU,hZc⟩ := grow_reserve_to U R q hRU (by have hq : q=I.card+A.card := rfl; omega)
      have hWZ := hWR.trans hRZ
      have hGap : U.card ≤ Z.card+2 := by have hq : q=I.card+A.card := rfl; omega
      have hZhit (v : V) (hv : v ∈ C) : 2 ≤ (Z ∩ cutNbrs G v).card := by
        rcases mem_union.mp hv with ha | hc
        · have hNW : cutNbrs G v ⊆ W := fun _ h => mem_biUnion.mpr ⟨v,ha,h⟩
          rw [inter_eq_right.mpr (hNW.trans hWZ),hLow v ha]
        · obtain ⟨j,hj,rfl⟩ := mem_map.mp hc
          by_cases hz : j = 0
          · subst j
            exact hRHit.trans (card_le_card (fun _ h => mem_inter.mpr
              ⟨hRZ (mem_inter.mp h).1,(mem_inter.mp h).2⟩))
          · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hz (Fin.ext h))
            have hh := card_inter_ge_of_small_complement U Z _ hZU (hNU _ hv)
            have hDeg := hN j hj
            omega
      exact omission_with_center_reserve G C Z 20 hAll hcl hZU hZhit (by
        change 40+Z.card ≤ 2*C.card+(P\C).card+1
        have hq : q = I.card+A.card := rfl
        omega)
    · obtain ⟨Z,hWZ,hZU,hZc⟩ := grow_reserve_to U W q hWU (by
        have hq : q = I.card+A.card := rfl
        omega)
      have hGap : U.card ≤ Z.card+2 := by
        have hq : q = I.card+A.card := rfl
        omega
      have hZhit (v : V) (hv : v ∈ C) : 2 ≤ (Z ∩ cutNbrs G v).card := by
        rcases mem_union.mp hv with ha | hc
        · have hNW : cutNbrs G v ⊆ W := fun _ h => mem_biUnion.mpr ⟨v,ha,h⟩
          rw [inter_eq_right.mpr (hNW.trans hWZ),hLow v ha]
        · obtain ⟨j,hj,rfl⟩ := mem_map.mp hc
          have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h =>
            have he : j = (0 : Fin 6) := Fin.ext (by simpa only [show (0 : Fin 6).val = 0 by decide] using h)
            h0 (he ▸ hj))
          have hh := card_inter_ge_of_small_complement U Z _ hZU (hNU _ hv)
          have hDeg := hN j hj
          omega
      exact omission_with_center_reserve G C Z 20 hAll hcl hZU hZhit (by
        change 40+Z.card ≤ 2*C.card+(P\C).card+1
        have hq : q = I.card+A.card := rfl
        omega)
  · have he' : extra = true := by cases extra <;> simp_all
    have hHa : h = 38 := by simp [h,he',fortyHigh]
    have hA : A.card = 1 := by change A.card=39-h at ha; omega
    have hU2 : U.card ≤ I.card+2 := by simpa [he'] using hU
    obtain ⟨Z,hWZ,hZU,hZc⟩ := grow_reserve_to U W q hWU (by
      have hq : q = I.card+A.card := rfl
      omega)
    have hGap : U.card ≤ Z.card+1 := by
      have hq : q = I.card+A.card := rfl
      omega
    have hZhit (v : V) (hv : v ∈ C) : 2 ≤ (Z ∩ cutNbrs G v).card := by
      rcases mem_union.mp hv with ha | hc
      · have hNW : cutNbrs G v ⊆ W := fun _ h => mem_biUnion.mpr ⟨v,ha,h⟩
        rw [inter_eq_right.mpr (hNW.trans hWZ),hLow v ha]
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hc
        have hh := card_inter_ge_of_small_complement U Z _ hZU (hNU _ hv)
        have hDeg := hN j hj
        omega
    exact omission_with_center_reserve G C Z 20 hAll hcl hZU hZhit (by
      change 40+Z.card ≤ 2*C.card+(P\C).card+1
      have hq : q = I.card+A.card := rfl
      omega)

#print axioms forty_reserve_omission
end Wowii384b.Kernel
