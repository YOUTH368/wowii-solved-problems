/- SPDX-License-Identifier: MIT -/
import ThreeMSelected
import ThreeMCapacity
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ThreeMRemainingCounts
open Finset ThreeMInventory ThreeMSelected ThreeMCapacity

theorem original_cost (m : ℕ) (X : Finset ℕ) :
    2*(∑ d∈J m,((cf m X d).card+1)/2)=(C' m X).card+(oddSel m X).card := by
  rw [C'_sum,Finset.mul_sum]
  have h : ∑ d∈J m,(2*(((cf m X d).card+1)/2)) =
      ∑ d∈J m,((cf m X d).card+(if (cf m X d).card%2=1 then 1 else 0)) := by
    apply sum_congr rfl
    intro d _
    split <;> omega
  rw [h,sum_add_distrib]
  unfold oddSel
  rw [sum_boole]
  simp

theorem remaining_cost {m : ℕ} {X D R : Finset ℕ}
    (hD : D⊆oddSel m X)
    (hR : ∀ d∈J m,(R∩cf m X d).card=if d∈D then 1 else 0) :
    (∑ d∈J m,(((cf m X d)\R).card+1)/2)+D.card =
      ((C' m X).card+(oddSel m X).card)/2 := by
  have hsub : D⊆J m := hD.trans (filter_subset _ _)
  have hs : ∑ d∈J m,((((cf m X d)\R).card+1)/2+(if d∈D then 1 else 0)) =
      ∑ d∈J m,((cf m X d).card+1)/2 := by
    apply sum_congr rfl
    intro d hd
    rw [card_sdiff,hR d hd]
    by_cases h:d∈D
    · have hp := (mem_filter.mp (hD h)).2
      simp only [if_pos h]
      omega
    · simp [h]
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hsub] at hs
  simp only [Nat.cast_id] at hs
  have ho := original_cost m X
  omega

theorem remaining_union {m : ℕ} {X R : Finset ℕ} :
    (J m).biUnion (fun d=>(cf m X d)\R)=(C' m X)\R := by
  ext x
  simp [C',C,cf]
  tauto

theorem selected_capacity {m k : ℕ} {X : Finset ℕ}
    (ho : Odd m) (hm : 1<m) (h3 : ¬3∣m) (hn : 3*m=4*k+1)
    (hF : 4*m<5*m.totient) (hQ : 4*m+2*Q m≤5*m.totient+2)
    (hX : X⊆ThreeMClassCount.host (n m)) (hcard : X.card=k) :
    let a := (A' m X).card
    let b := (B' m X).card
    let c := (C' m X).card
    let u := (U' m X).card
    let δ := (A m).card+(C m).card-a-c
    let q := (oddSel m X).card
    unitCost c q δ≤u ∧ crossCount q δ≤unitCost c q δ ∧
      2*crossCount q δ≤(fullOdd m X).card ∧
      a≤2*(b+(u-unitCost c q δ)) ∧ b≤a+(u-unitCost c q δ) := by
  dsimp
  have ha : (A' m X).card≤(A m).card := card_le_card inter_subset_right
  have hb : (B' m X).card≤(B m).card := card_le_card inter_subset_right
  have hc : (C' m X).card≤(C m).card := card_le_card inter_subset_right
  have hx := selected_card_eq hX
  rw [hcard] at hx
  have hδ : (A m).card+(C m).card-(A' m X).card-(C' m X).card+
      (A' m X).card+(C' m X).card=(A m).card+(C m).card := by omega
  have hq := oddSel_le_C m X
  have hp := parity_oddSel m X
  have hfull := card_le_card (fullOdd_host m X)
  rw [selected_Q_eq ho (by omega)] at hfull
  have hmiss := omitted_odd_bound m X
  have hqQ : (oddSel m X).card+(C' m X).card≤Q m+(C m).card := by omega
  have hCap := capacities hn hF hQ (A_count ho hm) (B_count ho hm h3) (C_count ho hm)
    ha hb hc hx hδ hq hqQ hp
  have hCross := cross_bounds (oddSel m X).card ((A m).card+(C m).card-(A' m X).card-(C' m X).card)
  have hCost := cost_formula (δ:= (A m).card+(C m).card-(A' m X).card-(C' m X).card) hq hp
  omega

#print axioms original_cost
#print axioms remaining_cost
#print axioms remaining_union
#print axioms selected_capacity
end ThreeMRemainingCounts
