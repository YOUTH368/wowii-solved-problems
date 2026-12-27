/- SPDX-License-Identifier: MIT -/
import CompositeDependentSlotComponents

namespace CompositeDependentSlotLegality
open Finset
open EvenFreeSlotMasks CompositeDependentSlotComponents

def SlotLegal (h : ℕ) (S : Finset ℕ) : Prop :=
  S⊆range (2*h) ∧
  (∀ j∈S,freeSlot h j ∨ (Dep h j ∧ partner h j∈S)) ∧
  ∀ l < h,bad h l → (2*l∈S ↔ 2*l+1∈S)

def LocalLegal (h : ℕ) (S : Finset ℕ) : Prop :=
  S⊆range (2*h) ∧ ∀ r∈roots h,
     S∩(centers h r∪leaves h r)⊆leaves h r ∨
     (enabled h r ∧ S∩(centers h r∪leaves h r)=centers h r∪leaves h r)

theorem legal_same_root (h : ℕ) (S : Finset ℕ) (hS : SlotLegal h S)
    (i j : ℕ) (hi : i < 2*h) (he : root h i=root h j) :
    i∈S ↔ j∈S := by
  rcases (root_eq_iff h i j).mp he with rfl|⟨hd,hb⟩
  · rfl
  · have hl : i/2 < h := by omega
    have hbad := hS.2.2 (i/2) hl hb
    by_cases hi0 : i%2=0 <;> by_cases hj0 : j%2=0
    · have h : i=j := by omega
      rw [h]
    · have hi' : i=2*(i/2) := by omega
      have hj' : j=2*(i/2)+1 := by omega
      -- Keep i/2 as a separate term so rewriting i does not change it.
      let l:=i/2
      change i=2*l at hi'
      change j=2*l+1 at hj'
      rw [hi',hj']
      exact hbad
    · have hi' : i=2*(i/2)+1 := by omega
      have hj' : j=2*(i/2) := by omega
      let l:=i/2
      change i=2*l+1 at hi'
      change j=2*l at hj'
      rw [hi',hj']
      exact hbad.symm
    · have h : i=j := by omega
      rw [h]

theorem slotLegal_local (h : ℕ) (S : Finset ℕ) (hS : SlotLegal h S) : LocalLegal h S := by
  refine ⟨hS.1,?_⟩
  intro r hr
  by_cases he : ∃ j∈centers h r,j∈S
  · obtain ⟨j,hj,hjs⟩ := he
    have hjr := (mem_filter.mp hj).2
    have hj0 := mem_range.mp (mem_sdiff.mp (centers_sub h r hj)).1
    have hc : centers h r⊆S := by
      intro i hi
      exact (legal_same_root h S hS j i hj0 (hjr.trans (mem_filter.mp hi).2.symm)).mp hjs
    have hl : leaves h r⊆S := by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      obtain ⟨hdc,hdep⟩ := mem_filter.mp hd
      rcases hS.2.1 d (hc hdc) with hf|hdep'
      · exact False.elim (dep_free_disjoint h d hdep hf)
      · exact hdep'.2
    right
    refine ⟨?_,inter_eq_right.mpr (union_subset hc hl)⟩
    intro i hi
    rcases hS.2.1 i (hc hi) with hf|hd
    · exact Or.inl hf
    · exact Or.inr hd.1
  · left
    intro i hi
    obtain ⟨his,hib⟩ := mem_inter.mp hi
    rcases mem_union.mp hib with hic|hil
    · exact False.elim (he ⟨i,hic,his⟩)
    · exact hil

theorem local_selected_center (h : ℕ) (S : Finset ℕ) (hS : LocalLegal h S)
    (r : ℕ) (hr : r∈roots h) (j : ℕ) (hj : j∈centers h r) (hjs : j∈S) :
    enabled h r ∧ centers h r∪leaves h r⊆S := by
  rcases hS.2 r hr with hn|hy
  · have hp : j∈leaves h r := hn (mem_inter.mpr ⟨hjs,mem_union.mpr (Or.inl hj)⟩)
    exact False.elim (disjoint_left.mp (centers_leaves_disjoint h r r) hj hp)
  · exact ⟨hy.1,inter_eq_right.mp hy.2⟩

theorem localLegal_slot (h : ℕ) (S : Finset ℕ) (hS : LocalLegal h S) : SlotLegal h S := by
  refine ⟨hS.1,?_,?_⟩
  · intro j hj
    by_cases ht : j∈targets h
    · exact Or.inl (target_properties h j ht).2.1
    · have hb : j∈baseSlots h := mem_sdiff.mpr ⟨hS.1 hj,ht⟩
      have hr : root h j∈roots h := mem_image.mpr ⟨j,hb,rfl⟩
      have hc : j∈centers h (root h j) := mem_filter.mpr ⟨hb,rfl⟩
      obtain ⟨he,ha⟩ := local_selected_center h S hS _ hr j hc hj
      rcases he j hc with hf|hd
      · exact Or.inl hf
      · right
        refine ⟨hd,ha (mem_union.mpr (Or.inr ?_))⟩
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hc,hd⟩,rfl⟩
  · intro l hl hb
    have h2 : badSlot h (2*l) := by unfold badSlot; simpa using hb
    have h3 : badSlot h (2*l+1) := by unfold badSlot; rw [show (2*l+1)/2=l by omega]; exact hb
    have hn2 : 2*l∉targets h := fun ht=>(target_properties h _ ht).2.2.2 h2
    have hn3 : 2*l+1∉targets h := fun ht=>(target_properties h _ ht).2.2.2 h3
    have hr2 : 2*l∈baseSlots h := mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn2⟩
    have hr3 : 2*l+1∈baseSlots h := mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn3⟩
    have he : root h (2*l)=root h (2*l+1) := (root_eq_iff h _ _).mpr (Or.inr ⟨by omega,h2⟩)
    let r:=root h (2*l)
    have hr : r∈roots h := mem_image.mpr ⟨2*l,hr2,rfl⟩
    have hc2 : 2*l∈centers h r := mem_filter.mpr ⟨hr2,rfl⟩
    have hc3 : 2*l+1∈centers h r := mem_filter.mpr ⟨hr3,he.symm⟩
    constructor
    · intro h
      exact (local_selected_center _ _ hS r hr _ hc2 h).2 (mem_union.mpr (Or.inl hc3))
    · intro h
      exact (local_selected_center _ _ hS r hr _ hc3 h).2 (mem_union.mpr (Or.inl hc2))

theorem slotLegal_iff_local (h : ℕ) (S : Finset ℕ) :
    SlotLegal h S ↔ LocalLegal h S :=
  ⟨slotLegal_local h S,localLegal_slot h S⟩

#print axioms legal_same_root
#print axioms slotLegal_local
#print axioms local_selected_center
#print axioms localLegal_slot
#print axioms slotLegal_iff_local
end CompositeDependentSlotLegality
