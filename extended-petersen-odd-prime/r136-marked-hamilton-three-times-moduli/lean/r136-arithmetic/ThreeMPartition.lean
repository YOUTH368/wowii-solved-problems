/- SPDX-License-Identifier: MIT -/
import ThreeMRemainingCounts
import ThreeMCrossAllocation
import ThreeMClassAllocation
set_option maxHeartbeats 2000000
namespace ThreeMPartition
open Finset ThreeMClassCount ThreeMInventory ThreeMSelected ThreeMBlocks
open ThreeMCapacity ThreeMRemainingCounts ThreeMCrossAllocation ThreeMAllocation ThreeMClassAllocation

theorem selected_cover {m : ℕ} {X : Finset ℕ} (hX : X⊆host (n m)) :
    A' m X ∪ B' m X ∪ U' m X ∪ C' m X = X := by
  ext x
  simp only [A',B',U',C',B,mem_union,mem_inter,mem_sdiff]
  constructor
  · tauto
  · intro hx
    have hh:=hX hx
    tauto

theorem selected_disjoint {m : ℕ} {X : Finset ℕ} (hm : 0<m) :
    Disjoint (A' m X) (B' m X) ∧ Disjoint (A' m X) (U' m X) ∧
    Disjoint (B' m X) (U' m X) ∧ Disjoint (A' m X) (C' m X) ∧
    Disjoint (B' m X) (C' m X) ∧ Disjoint (U' m X) (C' m X) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [disjoint_left]
    intro x ha hb
    exact (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_union_left _ (mem_union_left _ (mem_inter.mp ha).2))
  · exact (cls_disjoint (by decide : 3≠1)).mono inter_subset_right inter_subset_right
  · rw [disjoint_left]
    intro x hb hu
    exact (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_union_right _ (mem_inter.mp hu).2)
  · exact (A_C_disjoint m).mono inter_subset_right inter_subset_right
  · rw [disjoint_left]
    intro x hb hc
    exact (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_union_left _ (mem_union_right _ (mem_inter.mp hc).2))
  · have h := U_div3_disjoint m
    rw [div3_eq hm] at h
    exact h.mono inter_subset_right (inter_subset_right.trans (subset_union_right))

theorem keyed_partition {m k : ℕ} (X : Finset ℕ)
    (ho : Odd m) (hm : 1<m) (h3 : ¬3∣m) (hn : 3*m=4*k+1)
    (hF : 4*m<5*m.totient) (hQ : 4*m+2*Q m≤5*m.totient+2)
    (hX : X⊆host (n m)) (hcard : X.card=k) :
    Partition (n m) X := by
  classical
  let AA := A' m X
  let BB := B' m X
  let CC := C' m X
  let UU := U' m X
  let δ := (A m).card+(C m).card-AA.card-CC.card
  let q := (oddSel m X).card
  let l := crossCount q δ
  let cost := unitCost CC.card q δ
  have hc := selected_capacity ho hm h3 hn hF hQ hX hcard
  change cost≤UU.card ∧ l≤cost ∧ 2*l≤(fullOdd m X).card ∧
    AA.card≤2*(BB.card+(UU.card-cost)) ∧ BB.card≤AA.card+(UU.card-cost) at hc
  obtain ⟨hcost,hl,hfull,hcapA,hcapB⟩:=hc
  obtain ⟨D,hD,hDc⟩:=exists_subset_card_eq hfull
  obtain ⟨V,hV,hVc⟩:=exists_subset_card_eq (hl.trans hcost)
  have hu : ∀ u∈UU,(n m).Coprime u := fun u hu=> (mem_filter.mp (mem_inter.mp hu).2).2
  have hVcost : cost-l≤(UU\V).card := by rw [card_sdiff_of_subset hV,hVc];omega
  obtain ⟨W,hW,hWc⟩:=exists_subset_card_eq hVcost
  have hWUU : W⊆UU := hW.trans sdiff_subset
  obtain ⟨R,hR,hRcard,hRpart⟩:=allocateCross X D V (by omega) ho h3 hF hD
    (fun u hu' => hu u (hV hu')) (by omega)
  have hDodd : D⊆oddSel m X := hD.trans (fullOdd_sub m X)
  have hRcost := remaining_cost hDodd hRcard
  have hpar:=parity_oddSel m X
  have hq:=oddSel_le_C m X
  have hcf:=cost_formula (δ:=δ) hq hpar
  have hWcost : W.card=∑ d∈J m,(((cf m X d)\R).card+1)/2 := by
    change 2*cost+2*l=CC.card+q ∧ cost≤CC.card at hcf
    change (∑ d∈J m,(((cf m X d)\R).card+1)/2)+D.card=(CC.card+q)/2 at hRcost
    omega
  obtain ⟨hAB,hAU,hBU,hAC,hBC,hUC⟩:=selected_disjoint (X:=X) (by omega : 0<m)
  have hPfamily := allocateFamily (n m) (J m) (fun d=>cf m X d\R) (fun d=>3*d) W
    (fun d _ e _ hne => (cf_disjoint hne).mono sdiff_subset sdiff_subset)
    (fun d hd => hUC.symm.mono (sdiff_subset.trans (cf_subC' hd)) hWUU)
    (fun d _ x hx => (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hx).1).2).2)
    (fun u hu' => hu u (hWUU hu')) hWcost
  rw [remaining_union] at hPfamily
  let Used := V∪W
  have hUsed : Used⊆UU := union_subset hV hWUU
  have hVW : Disjoint V W := sdiff_disjoint.symm |>.mono_right hW
  have hUsedc : Used.card=cost := by
    rw [show Used=V∪W from rfl,card_union_of_disjoint hVW,hVc,hWc]
    omega
  have hsep : Disjoint (R∪V) ((CC\R)∪W) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨sdiff_disjoint.symm,hUC.symm.mono hR hWUU⟩,
      ⟨hUC.mono hV sdiff_subset,hVW⟩⟩
  have hPC := partition_union hRpart hPfamily hsep
  have heC : R∪V∪((CC\R)∪W)=CC∪Used := by
    ext x
    simp only [Used,mem_union,mem_sdiff]
    have hRx : x∈R→x∈CC := fun h=>hR h
    tauto
  rw [heC] at hPC
  let Urem := UU\Used
  have hUrem : Urem⊆UU := sdiff_subset
  have hUremc : Urem.card=UU.card-cost := by rw [show Urem=UU\Used from rfl,card_sdiff_of_subset hUsed,hUsedc]
  have hABUpart := allocate_ABU (n m) AA BB Urem hAB (hAU.mono_right hUrem) (hBU.mono_right hUrem)
    (fun a ha=>(mem_filter.mp (mem_inter.mp ha).2).2)
    (fun b hb => (Nat.prime_three.coprime_iff_not_dvd.mpr (B_not3 (by omega : 0<m) (mem_inter.mp hb).2)).symm)
    (fun u hu' => hu u (hUrem hu')) (dvd_mul_right 3 m)
    (by rw [hUremc]; exact hcapA) (by rw [hUremc]; exact hcapB)
  have hsep2 : Disjoint (AA∪BB∪Urem) (CC∪Used) := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_union.mp hx with hAB'|hUR
    · rcases mem_union.mp hAB' with hAA|hBB
      · rcases mem_union.mp hy with hCC|hUU
        · exact disjoint_left.mp hAC hAA hCC
        · exact disjoint_left.mp hAU hAA (hUsed hUU)
      · rcases mem_union.mp hy with hCC|hUU
        · exact disjoint_left.mp hBC hBB hCC
        · exact disjoint_left.mp hBU hBB (hUsed hUU)
    · rcases mem_union.mp hy with hCC|hUU
      · exact disjoint_left.mp hUC (hUrem hUR) hCC
      · exact (mem_sdiff.mp hUR).2 hUU
  have hpart := partition_union hABUpart hPC hsep2
  have hUcover : Urem∪Used=UU := by
    change (UU\Used)∪Used=UU
    rw [union_comm]
    exact union_sdiff_of_subset hUsed
  have he1 : AA∪BB∪Urem∪(CC∪Used)=AA∪BB∪UU∪CC := by
    calc
      _ = AA∪BB∪(Urem∪Used)∪CC := by ac_rfl
      _ = _ := by rw [hUcover]
  have he2 : AA∪BB∪Urem∪(CC∪Used)=X := he1.trans (selected_cover hX)
  rw [← he2]
  exact hpart

#print axioms selected_cover
#print axioms selected_disjoint
#print axioms keyed_partition
end ThreeMPartition
