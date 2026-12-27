/- SPDX-License-Identifier: MIT -/
import DependentCountClasses

namespace DependentRootInventory
open Finset CompositeDependentSlotComponents EvenFreeSlotMasks DependentBadInventory DependentFactorProduct

theorem leaves_cover_targets (h : ℕ) : (roots h).biUnion (leaves h)=targets h := by
  ext j
  constructor
  · intro hj
    obtain ⟨r,_,hj⟩ := mem_biUnion.mp hj
    exact leaves_sub h r hj
  · intro hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    have hd' := (mem_filter.mp hd).2
    have hb := dep_in_base h d hd'
    refine mem_biUnion.mpr ⟨root h d,mem_image.mpr ⟨d,hb,rfl⟩,?_⟩
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,rfl⟩,hd'⟩,rfl⟩

theorem sum_leaves_card (h : ℕ) : (∑ r∈roots h,(leaves h r).card)=(targets h).card := by
  rw [←leaves_cover_targets h,card_biUnion]
  intro r _ s _ hn
  exact leaves_disjoint h r s hn

theorem zeroRoots_eq (h : ℕ) :
    (roots h).filter (fun r=>enabled h r ∧ (leaves h r).card=0) =
      (roots h).filter (freeEnabled h) := by
  ext r
  simp only [mem_filter]
  constructor
  · exact fun ⟨hr,he⟩=>⟨hr,(enabled_zero_iff h r hr).mp he⟩
  · exact fun ⟨hr,he⟩=>⟨hr,(enabled_zero_iff h r hr).mpr he⟩

/-- Exact closed factorization of the complete compatible dependent-mask
component product when the modulus is divisible by three. -/
theorem closed_component_product (q : ℕ) :
    (∏ r∈roots (3*q+1),
      (2^((leaves (3*q+1) r).card)+(if enabled (3*q+1) r then 1 else 0))) =
      2^(3*q+1-(affected (3*q+1)).card-((goodDep q).card+(mixedDep q).card)-2*(doubleDep q).card) *
      3^((goodDep q).card+(mixedDep q).card) * 5^((doubleDep q).card) := by
  let h:=3*q+1
  have he := closed_product (roots h) (fun r=>(leaves h r).card) (fun r=>decide (enabled h r)) (leaves_le_two h)
  simp only [decide_eq_true_eq] at he
  have he0 : ((roots h).filter (fun r=>enabled h r ∧ (leaves h r).card=0)).card=( (roots h).filter (freeEnabled h)).card := by rw [zeroRoots_eq]
  rw [sum_leaves_card,he0] at he
  have hF := freeEnabled_card h
  have hsum : (targets h).card+((roots h).filter (freeEnabled h)).card=h-(affected h).card := by omega
  rw [hsum] at he
  have h1 := oneRoots_card q
  have h2 := twoRoots_card q
  dsimp [h] at he
  rw [h1,h2] at he
  exact he

#print axioms leaves_cover_targets
#print axioms sum_leaves_card
#print axioms zeroRoots_eq
#print axioms closed_component_product
end DependentRootInventory
