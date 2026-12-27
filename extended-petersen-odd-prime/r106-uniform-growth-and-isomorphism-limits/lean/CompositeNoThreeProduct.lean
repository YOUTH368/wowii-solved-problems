/- SPDX-License-Identifier: MIT -/
import DependentClosedProduct
import CompositeCompleteDependentFamily

namespace CompositeNoThreeProduct
open Finset CompositeDependentSlotComponents DependentRootInventory DependentFactorProduct
open EvenFreeSlotMasks CompositeCompleteSlotMasks CompositeCompleteDependentFamily EPGGraph EPGHole

theorem depSet_interval (h : ℕ) :
    depSet h=Ico ((2*h+2)/9) (h/3) := by
  ext j
  simp only [depSet,mem_filter,mem_range,Dep,mem_Ico]
  omega

theorem depSet_card (h : ℕ) : (depSet h).card=h/3-(2*h+2)/9 := by
  rw [depSet_interval,Nat.card_Ico]

theorem oneRoots_no_three (h : ℕ) (hn : ¬3∣8*h+1) :
    ((roots h).filter (fun r=>enabled h r ∧ (leaves h r).card=1))=depSet h := by
  have hb (r : ℕ) : ¬badSlot h r := fun hr=>hn hr.1
  ext r
  rw [mem_filter]
  constructor
  · rintro ⟨hr,he,h1⟩
    rw [good_leaf_count h r hr (hb r)] at h1
    by_cases hd : Dep h r
    · exact mem_filter.mpr ⟨mem_range.mpr ((root_mem h r).mp hr).1,hd⟩
    · simp [hd] at h1
  · intro hr
    have hd := (mem_filter.mp hr).2
    have hr' := good_dep_root h r hd (hb r)
    exact ⟨hr',(good_enabled h r hr' (hb r)).mpr (Or.inr hd),by rw [good_leaf_count h r hr' (hb r),if_pos hd]⟩

theorem twoRoots_no_three (h : ℕ) (hn : ¬3∣8*h+1) :
    ((roots h).filter (fun r=>enabled h r ∧ (leaves h r).card=2))=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hR,_,he⟩ := mem_filter.mp hr
  have hb : ¬badSlot h r := fun hr=>hn hr.1
  rw [good_leaf_count h r hR hb] at he
  split at he <;> omega

theorem product_count_no_three (h : ℕ) (hn : ¬3∣8*h+1) :
    productCount h=2^(h-(h/3-(2*h+2)/9))*3^(h/3-(2*h+2)/9) := by
  have he := closed_product (roots h) (fun r=>(leaves h r).card) (fun r=>decide (enabled h r)) (leaves_le_two h)
  simp only [decide_eq_true_eq] at he
  rw [sum_leaves_card,zeroRoots_eq,oneRoots_no_three h hn,twoRoots_no_three h hn] at he
  have hF := freeEnabled_card h
  have hA : affected h=∅ := by ext j; simp [affected,bad,hn]
  rw [hA,card_empty,Nat.sub_zero] at hF
  have hsum : (targets h).card+((roots h).filter (freeEnabled h)).card=h := by omega
  rw [hsum,depSet_card] at he
  simpa [productCount] using he

/-- Complete actual family exact count for the other even-modulus branch. -/
theorem complete_no_three_graph_count (h : ℕ) (hh : 2≤h) (hn : ¬3∣8*h+1) :
    (completeGraphFamily h).card=2^(h-(h/3-(2*h+2)/9))*3^(h/3-(2*h+2)/9) := by
  rw [completeGraphFamily_card h hh,product_count_no_three h hn]

#print axioms depSet_interval
#print axioms depSet_card
#print axioms oneRoots_no_three
#print axioms twoRoots_no_three
#print axioms product_count_no_three
#print axioms complete_no_three_graph_count
end CompositeNoThreeProduct
