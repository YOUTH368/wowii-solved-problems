import T29Profiles33

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem range_list_total_33 (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

theorem t29_order33_omission (G : SimpleGraph V) (hc : G.Connected) (hshape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=29) (rr : AlwaysRanked G)
    (hh : (highVertices G).card=27 ∨ (highVertices G).card=28)
    (hm : caps39Code (alwaysMask 29 rr.mask)=63)
    (hRank : ∀ i : Fin (highVertices G).card, i.val<27 → i.val+2≤triangleCount G (rr.e i).val)
    (hMono : ∀ i j : Fin (highVertices G).card, i<j → j.val<27 →
      triangleCount G (rr.e i).val<triangleCount G (rr.e j).val) :
    ∃ T : Finset V, CanOmit G T ∧ 15≤T.card := by
  classical
  let P := highVertices G
  let p := P.card
  let N := cutNbrs G
  obtain ⟨L1,L2,h12,hLowD,hInd,hLow,hL1,hL2,hCover⟩ :=
    exists_low_cover_of_canonical G hc (by omega) hshape
  let L := L1∪L2
  have hLDef : L=L1∪L2 := rfl
  let M (w : V) := ((P.powersetCard 16).filter (fun K=>w∈alwaysOmit N L ∅ K)).card
  let d (w : V) := if hw : w∈P then t29Degree33 (rr.e.symm ⟨w,hw⟩).val else 0
  have hP : p=27 ∨ p=28 := hh
  have hCov : 32-p≤L1.card+2*L2.card := by
    change Fintype.card V-p-1≤L1.card+2*L2.card at hCover
    rw [hn] at hCover
    omega
  have hD (w : V) (hw : w∈P) : (3≤d w ∧ d w≤9) ∧ d w≤(N w).card := by
    let i := rr.e.symm ⟨w,hw⟩
    have hi : i.val<28 := i.isLt.trans_le (by change p≤28; rcases hP <;> omega)
    have he : (rr.e i).val=w := congrArg Subtype.val (rr.e.apply_symm_apply ⟨w,hw⟩)
    have hd := t29_dprofile33 G rr ht hh hm hRank hMono i
    rw [he] at hd
    dsimp only [d]
    rw [dif_pos hw]
    exact ⟨t29_degree_bounds33 ⟨i.val,hi⟩,hd⟩
  have hMarg (w : V) (hw : w∈P) :
      availableSlotWeight p (d w) 16 (fixedNeighbors G P ∅ w).card≤M w := by
    obtain ⟨hB,hD⟩ := hD w hw
    apply fixedNeighbors_baseline G P ∅ L w (d w) 16 hw (by simp)
    refine ⟨by omega,by rcases hP <;> omega,?_⟩
    simpa [usableNeighbors,unsafeMarked] using hD
  have hBase (w : V) (hw : w∈P) : nominalNumerator p (d w) 16≤M w :=
    (t29_available_baseline33 p (d w) _ hP (hD w hw).1).trans (hMarg w hw)
  have hProfit (hp : p=27) (w : V) (hw : w∈P) (x : V) (hx : x∉P) (hAdj : G.Adj w x) :
      nominalNumerator p (d w) 16+155584≤M w := by
    have hX : x∈fixedNeighbors G P ∅ w := by
      have hA := mem_cutNbrs.mpr hAdj
      simpa [fixedNeighbors,usableNeighbors,unsafeMarked,hx] using hA
    have hg : 1≤(fixedNeighbors G P ∅ w).card := card_pos.mpr ⟨x,hX⟩
    have hB : nominalNumerator p (d w) 16+155584≤availableSlotWeight p (d w) 16 (fixedNeighbors G P ∅ w).card := by
      rw [hp]
      exact t29_available_gain33 (d w) _ (hD w hw).1 hg
    exact hB.trans (hMarg w hw)
  have hHighEq :
      ∑ w∈P,nominalNumerator p (d w) 16 =
        ((List.range p).map (fun i=>fastNominal p (t29Degree33 i) 16)).sum := by
    rw [range_list_total_33,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
    apply Fintype.sum_equiv rr.e.symm
    intro w
    simp only [d,dif_pos (show w.val∈P from w.prop),fastNominal_eq]
  have hLowW (bound : ℕ) (w : V) (hw : w∈L) (hb : (P∩N w).card≤bound) :
      (p-bound).choose 16≤M w :=
    alwaysLow_marginal P ∅ L N 16 bound w hw
      (fun h=>Finset.disjoint_left.mp hLowD h hw) (by simp) (hLow w hw) hb
  have hLow1 : L1.card*(p-2).choose 16≤∑ w∈L1,M w := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum fun w hw=>hLowW 2 w (mem_union_left _ hw) (hL1 w hw))
  have hLow2 : L2.card*(p-1).choose 16≤∑ w∈L2,M w := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum fun w hw=>hLowW 1 w (mem_union_right _ hw) (hL2 w hw))
  have hLowB : (32-p)*(p-2).choose 16≤∑ w∈L,M w := by
    have hb : 2*(p-2).choose 16≤(p-1).choose 16 := pair_bonus_dominates p 16
      (by rcases hP <;> omega) (by rcases hP <;> omega)
    rw [hLDef,sum_union h12]
    calc
      _ ≤ (L1.card+2*L2.card)*(p-2).choose 16 := Nat.mul_le_mul_right _ hCov
      _ = L1.card*(p-2).choose 16+L2.card*(2*(p-2).choose 16) := by
        rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
      _ ≤ _ := add_le_add hLow1 ((Nat.mul_le_mul_left _ hb).trans hLow2)
  have hHighB : (∑ w∈P,nominalNumerator p (d w) 16)≤∑ w∈P,M w := sum_le_sum hBase
  have hScoreEq : (∑ w∈P,nominalNumerator p (d w) 16)+(32-p)*(p-2).choose 16=t29Score33 p := by
    rw [hHighEq,t29Score33,fastChoose_eq]
  have hScore : p.choose 16*14<(∑ w∈P,M w)+(∑ w∈L,M w) := by
    rcases hP with hp|hp
    · have hNum : p.choose 16*14<t29Score33 p+2*155584 := by
        rw [hp]
        simpa only [fastChoose_eq] using t29_score_27_33
      by_cases hL2Pos : L2.Nonempty
      · have hb : 2*(p-2).choose 16+2*155584≤(p-1).choose 16 := by
          rw [hp]
          simpa only [fastChoose_eq] using t29_pair_profit_33
        have hExtra : (32-p)*(p-2).choose 16+2*155584≤∑ w∈L,M w := by
          have hPlus := Nat.mul_le_mul_left L2.card hb
          have hL2c := card_pos.mpr hL2Pos
          have hM : (32-p)*(p-2).choose 16≤(L1.card+2*L2.card)*(p-2).choose 16 :=
            Nat.mul_le_mul_right _ hCov
          have hEq : (L1.card+2*L2.card)*(p-2).choose 16 =
              L1.card*(p-2).choose 16+L2.card*(2*(p-2).choose 16) := by
            rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
          have hMu : 2*155584≤L2.card*(2*155584) :=
            Nat.le_mul_of_pos_left _ hL2c
          rw [Nat.mul_add] at hPlus
          rw [hEq] at hM
          rw [hLDef,sum_union h12]
          omega
        rw [←hScoreEq] at hNum
        omega
      · have hLe : L2=∅ := not_nonempty_iff_eq_empty.mp hL2Pos
        have hL5 : 5≤L.card := by
          rw [hLe,card_empty] at hCov
          simp only [L,hLe,union_empty]
          omega
        obtain ⟨x,a,b,hx,ha,hb,hab,hAx,hBx⟩ := t29_relaxed_no_pairs_support33 G hshape hn hp ht L hLowD hInd hLow hL5
        let S : Finset V := {a,b}
        have hC : S.card=2 := by simp [S,hab]
        have hS : S⊆P := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
        have hFun (w : V) (hw : w∈P) :
            nominalNumerator p (d w) 16+(if w∈S then 155584 else 0)≤M w := by
          by_cases h : w∈S
          · have he : w=a ∨ w=b := by simpa [S] using h
            rw [if_pos h]
            exact he.elim (fun e=>e.symm ▸ hProfit hp a ha x hx hAx)
              (fun e=>e.symm ▸ hProfit hp b hb x hx hBx)
          · simpa [h] using hBase w hw
        have hExtra := sum_le_sum hFun
        rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hS,sum_const,
          smul_eq_mul,hC] at hExtra
        rw [←hScoreEq] at hNum
        omega
    · have hNum : p.choose 16*14<t29Score33 p := by
        rw [hp]
        simpa only [fastChoose_eq] using t29_score_28_33
      rw [←hScoreEq] at hNum
      omega
  obtain ⟨T,hT,hC⟩ := mixed_always_apply_marginals G P ∅ L 16 14 M hInd (fun _ _=>le_rfl)
    (by rw [union_empty,sum_union hLowD]; exact hScore)
  exact ⟨T,hT,by omega⟩

#print axioms t29_order33_omission
end Wowii384b.Kernel

