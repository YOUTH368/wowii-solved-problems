/- SPDX-License-Identifier: MIT -/
import CompositeDependentSlotLegality
import CompositeComponentProduct

namespace CompositeCompleteSlotMasks
open Finset
open scoped BigOperators
open CompositeDependentSlotComponents CompositeDependentSlotLegality CompositeComponentProduct

abbrev Idx (h : ℕ) := ↑(roots h)
def C (h : ℕ) (r : Idx h) := centers h r.val
def P (h : ℕ) (r : Idx h) := leaves h r.val
def en (h : ℕ) (r : Idx h) : Bool := decide (enabled h r.val)

def completeMasks (h : ℕ) : Finset (Finset ℕ) :=
  componentMasks (C h) (P h) (en h)

def productCount (h : ℕ) : ℕ :=
  ∏ r∈roots h, (2^(leaves h r).card+if enabled h r then 1 else 0)

theorem component_disjoint (h : ℕ) :
    Pairwise (fun i j : Idx h => Disjoint (C h i∪P h i) (C h j∪P h j)) := by
  intro i j hn
  exact blocks_disjoint h i.val j.val (fun he=>hn (Subtype.ext he))

theorem component_support (h : ℕ) : Support (C h) (P h)=range (2*h) := by
  rw [←blocks_cover h]
  ext a
  constructor
  · intro ha
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨r.val,r.property,hr⟩
  · intro ha
    obtain ⟨r,hr,ha⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨⟨r,hr⟩,mem_univ _,ha⟩

set_option maxHeartbeats 2000000 in
theorem completeMasks_card (h : ℕ) : (completeMasks h).card=productCount h := by
  unfold completeMasks
  have hc : ∀ i : Idx h, C h i ≠ ∅ := fun i=>nonempty_iff_ne_empty.mp (centers_nonempty h i.val i.property)
  have hd : ∀ i : Idx h, Disjoint (C h i) (P h i) := fun i=>centers_leaves_disjoint h i.val i.val
  rw [componentMasks_card (C h) (P h) (en h) hc hd (component_disjoint h)]
  unfold productCount
  rw [←Finset.prod_attach (roots h)]
  change (∏ i : Idx h, (2^(P h i).card+if en h i then 1 else 0)) =
      ∏ i∈(roots h).attach, (2^(leaves h i.val).card+if enabled h i.val then 1 else 0)
  rw [show (roots h).attach=(univ : Finset (Idx h)) by ext i; simp]
  apply prod_congr rfl
  intro i _
  simp [P,en]

theorem completeMasks_mem_iff (h : ℕ) (S : Finset ℕ) :
    S∈completeMasks h ↔ SlotLegal h S := by
  unfold completeMasks
  rw [mem_componentMasks_iff _ _ _ (component_disjoint h),component_support h,slotLegal_iff_local]
  constructor
  · rintro ⟨hs,hL⟩
    refine ⟨hs,?_⟩
    intro r hr
    have he := hL (⟨r,hr⟩:Idx h)
    simpa [mem_localMasks_iff,C,P,en] using he
  · rintro ⟨hs,hL⟩
    refine ⟨hs,?_⟩
    intro r
    have he := hL r.val r.property
    simpa [mem_localMasks_iff,C,P,en] using he

#print axioms component_disjoint
#print axioms component_support
#print axioms completeMasks_card
#print axioms completeMasks_mem_iff
end CompositeCompleteSlotMasks
