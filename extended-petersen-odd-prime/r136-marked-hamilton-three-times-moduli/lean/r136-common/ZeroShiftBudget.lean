/- SPDX-License-Identifier: MIT -/
import ZeroShiftCutSystem
import GridKeyPreservation
namespace ZeroShiftBudget
open Finset ZeroShiftRowPath ZeroShiftCutSystem GridKeyPreservation
variable {L t:ℕ} [NeZero L]

omit [NeZero L] in
theorem B_budget (ht:3≤t) (hL:t+1<L) :
    (allB (cuts L t)).card≤L-3 := by
  have hsub : allB (cuts L t) ⊆ (BCut L t).image (fun j:ℕ=>(j:ZMod L)) := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> obtain ⟨j,hj,rfl⟩:=mem_image.mp h <;>
      exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (BCut_card L t ht hL))

omit [NeZero L] in
theorem C_budget : (allC (cuts L t)).card≤2 := by
  have hsub : allC (cuts L t)⊆({0,1}:Finset (ZMod L)) := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> obtain ⟨j,hj,rfl⟩:=mem_image.mp h <;>
      simp [natCuts] at hj <;> simp [hj]
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans_eq (by rw [card_singleton]))

omit [NeZero L] in
theorem budget (ht:3≤t) (hL:t+1<L) :
    (allB (cuts L t)).card+(allC (cuts L t)).card<L := by
  have hB:=B_budget (L:=L) (t:=t) ht hL
  have hC:=C_budget (L:=L) (t:=t)
  omega

#print axioms B_budget
#print axioms C_budget
#print axioms budget
end ZeroShiftBudget
