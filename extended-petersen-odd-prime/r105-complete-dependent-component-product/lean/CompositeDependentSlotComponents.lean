/- SPDX-License-Identifier: MIT -/
import CompositeFreeSlotActualFamily

namespace CompositeDependentSlotComponents
open Finset
open EvenFreeSlotMasks

def Dep (h j : ℕ) : Prop := j < h ∧ 3*j+2 < h ∧ 2*h+2 < 9*j+9
instance (h j : ℕ) : Decidable (Dep h j) := by unfold Dep; infer_instance

def Allowed (h j : ℕ) : Prop := freeSlot h j ∨ Dep h j
instance (h j : ℕ) : Decidable (Allowed h j) := by unfold Allowed; infer_instance

def partner (h j : ℕ) : ℕ := 2*h-3*j-3

def depSet (h : ℕ) : Finset ℕ := (range (2*h)).filter (Dep h)
def targets (h : ℕ) : Finset ℕ := (depSet h).image (partner h)
def baseSlots (h : ℕ) : Finset ℕ := range (2*h) \ targets h

def badSlot (h j : ℕ) : Prop := bad h (j/2)
instance (h j : ℕ) : Decidable (badSlot h j) := by unfold badSlot; infer_instance
def root (h j : ℕ) : ℕ := if badSlot h j then 2*(j/2) else j

def roots (h : ℕ) : Finset ℕ := (baseSlots h).image (root h)
def centers (h r : ℕ) : Finset ℕ := (baseSlots h).filter (fun j=>root h j=r)
def leaves (h r : ℕ) : Finset ℕ := ((centers h r).filter (Dep h)).image (partner h)
def enabled (h r : ℕ) : Prop := ∀ j∈centers h r, Allowed h j
instance (h r : ℕ) : Decidable (enabled h r) := by unfold enabled; infer_instance

theorem dep_free_disjoint (h j : ℕ) (hd : Dep h j) : ¬freeSlot h j := by
  unfold Dep at hd
  unfold freeSlot
  omega

theorem dep_partner_rank (h j : ℕ) (hd : Dep h j) :
    h ≤ partner h j ∧ partner h j < 2*h ∧
    freeSlot h (partner h j) ∧ slotRank h (partner h j)=3*j+3 := by
  unfold Dep at hd
  have hp : h ≤ partner h j := by unfold partner; omega
  have hu : partner h j < 2*h := by unfold partner; omega
  refine ⟨hp,hu,?_,?_⟩
  · unfold freeSlot partner
    omega
  · unfold slotRank
    rw [if_neg (by omega)]
    unfold partner
    omega

theorem partner_injective (h : ℕ) :
    Set.InjOn (partner h) ↑(depSet h) := by
  intro i hi j hj he
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  unfold Dep at hi' hj'
  unfold partner at he
  omega

theorem dep_in_base (h j : ℕ) (hd : Dep h j) : j∈baseSlots h := by
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (by unfold Dep at hd; omega),?_⟩
  intro ht
  obtain ⟨d,hd',he⟩ := mem_image.mp ht
  have hp := dep_partner_rank h d (mem_filter.mp hd').2
  unfold Dep at hd
  omega

theorem target_properties (h j : ℕ) (hj : j∈targets h) :
    j∈range (2*h) ∧ freeSlot h j ∧ ¬Dep h j ∧ ¬badSlot h j := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
  have hd' := (mem_filter.mp hd).2
  obtain ⟨hl,hu,hf,_⟩ := dep_partner_rank h d hd'
  refine ⟨mem_range.mpr hu,hf,?_,?_⟩
  · unfold Dep
    omega
  · intro hb
    unfold badSlot bad at hb
    unfold Dep at hd'
    unfold partner at *
    omega

theorem root_div (h j : ℕ) : root h j / 2=j/2 := by
  unfold root
  split <;> omega

theorem root_eq_iff (h i j : ℕ) :
    root h i=root h j ↔ i=j ∨ (i/2=j/2 ∧ badSlot h i) := by
  constructor
  · intro he
    have hdiv : i/2=j/2 := by have hh:=congrArg (fun a:ℕ=>a/2) he; simpa only [root_div] using hh
    by_cases hb : badSlot h i
    · exact Or.inr ⟨hdiv,hb⟩
    · have hb' : ¬badSlot h j := by simpa only [badSlot,hdiv] using hb
      exact Or.inl (by simpa [root,hb,hb'] using he)
  · rintro (rfl|⟨he,hb⟩)
    · rfl
    · have hb' : badSlot h j := by simpa only [badSlot,he] using hb
      simp [root,hb,hb',he]

theorem centers_nonempty (h r : ℕ) (hr : r∈roots h) : (centers h r).Nonempty := by
  obtain ⟨j,hj,he⟩ := mem_image.mp hr
  exact ⟨j,mem_filter.mpr ⟨hj,he⟩⟩

theorem centers_sub (h r : ℕ) : centers h r⊆baseSlots h := fun _ hj=>(mem_filter.mp hj).1

theorem centers_disjoint (h r s : ℕ) (hn : r≠s) : Disjoint (centers h r) (centers h s) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact hn ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem leaves_sub (h r : ℕ) : leaves h r⊆targets h := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  have hh := mem_filter.mp hj
  have hb := centers_sub h r hh.1
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hh.2⟩,rfl⟩

theorem centers_leaves_disjoint (h r s : ℕ) : Disjoint (centers h r) (leaves h s) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact (mem_sdiff.mp (centers_sub h r ha)).2 (leaves_sub h s hb)

theorem leaves_disjoint (h r s : ℕ) (hn : r≠s) : Disjoint (leaves h r) (leaves h s) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,he⟩ := mem_image.mp ha
  obtain ⟨j,hj,hf⟩ := mem_image.mp hb
  have hai := mem_filter.mp hi
  have haj := mem_filter.mp hj
  have hi' : i∈depSet h := mem_filter.mpr ⟨(mem_sdiff.mp (centers_sub h r hai.1)).1,hai.2⟩
  have hj' : j∈depSet h := mem_filter.mpr ⟨(mem_sdiff.mp (centers_sub h s haj.1)).1,haj.2⟩
  have heq := partner_injective h hi' hj' (he.trans hf.symm)
  subst j
  exact disjoint_left.mp (centers_disjoint h r s hn) hai.1 haj.1

theorem blocks_disjoint (h r s : ℕ) (hn : r≠s) :
    Disjoint (centers h r∪leaves h r) (centers h s∪leaves h s) := by
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨centers_disjoint h r s hn,centers_leaves_disjoint h r s⟩,
     ⟨(centers_leaves_disjoint h s r).symm,leaves_disjoint h r s hn⟩⟩

theorem blocks_cover (h : ℕ) :
    (roots h).biUnion (fun r=>centers h r∪leaves h r)=range (2*h) := by
  ext a
  constructor
  · intro ha
    obtain ⟨r,_,ha⟩ := mem_biUnion.mp ha
    rcases mem_union.mp ha with hc|hl
    · exact (mem_sdiff.mp (centers_sub h r hc)).1
    · exact (target_properties h a (leaves_sub h r hl)).1
  · intro ha
    by_cases ht : a∈targets h
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
      have hd' := (mem_filter.mp hd).2
      have hb := dep_in_base h d hd'
      refine mem_biUnion.mpr ⟨root h d,mem_image.mpr ⟨d,hb,rfl⟩,mem_union.mpr (Or.inr ?_)⟩
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,rfl⟩,hd'⟩,rfl⟩
    · have hb := mem_sdiff.mpr ⟨ha,ht⟩
      exact mem_biUnion.mpr ⟨root h a,mem_image.mpr ⟨a,hb,rfl⟩,
        mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb,rfl⟩))⟩

#print axioms dep_free_disjoint
#print axioms dep_partner_rank
#print axioms partner_injective
#print axioms dep_in_base
#print axioms target_properties
#print axioms root_div
#print axioms root_eq_iff
#print axioms centers_nonempty
#print axioms centers_sub
#print axioms centers_disjoint
#print axioms leaves_sub
#print axioms centers_leaves_disjoint
#print axioms leaves_disjoint
#print axioms blocks_disjoint
#print axioms blocks_cover
end CompositeDependentSlotComponents
