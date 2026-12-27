/- SPDX-License-Identifier: MIT -/
import CompositeMixedMaskCount
import EvenEPGDependentLabels

namespace EvenFreeSlotMasks
open Finset EvenEPG
def freeSlot (h j : ℕ) : Prop := h/3≤j ∧ j<h/3+h
instance (h j : ℕ) : Decidable (freeSlot h j) := by unfold freeSlot; infer_instance
def bad (h l : ℕ) : Prop := 3∣(8*h+1) ∧ l%3=0
instance (h l : ℕ) : Decidable (bad h l) := by unfold bad; infer_instance
def E (h : ℕ) : Finset ℕ := (range h).filter (fun l=> freeSlot h (2*l) ∧ (bad h l → freeSlot h (2*l+1)))
def O (h : ℕ) : Finset ℕ := (range h).filter (fun l=> freeSlot h (2*l+1) ∧ ¬bad h l)
def selectedOdds (h : ℕ) (P Q : Finset ℕ) := P.filter (bad h) ∪ Q
def toSlots (h : ℕ) (P : Finset ℕ×Finset ℕ) : Finset ℕ :=
  P.1.image (2*·) ∪ (selectedOdds h P.1 P.2).image (fun j=>2*j+1)
def slotRank (h j : ℕ) := if j<h then h+j+1 else 2*h-j
def toRanks (h : ℕ) (S : Finset ℕ) := S.image (slotRank h)
def freeMasks (h : ℕ) : Finset (Finset ℕ) :=
  ((E h).powerset ×ˢ (O h).powerset).image (fun P=>toRanks h (toSlots h P))

theorem mem_even (h j : ℕ) (P Q : Finset ℕ) :
    2*j∈toSlots h (P,Q) ↔ j∈P := by
  simp only [toSlots,mem_union,mem_image]
  constructor
  · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
    · have : a=j := by omega
      exact this ▸ ha
    · omega
  · intro hj; exact Or.inl ⟨j,hj,rfl⟩

theorem mem_odd (h j : ℕ) (P Q : Finset ℕ) :
    2*j+1∈toSlots h (P,Q) ↔ j∈selectedOdds h P Q := by
  simp only [toSlots,mem_union,mem_image]
  constructor
  · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
    · omega
    · have : a=j := by omega
      exact this ▸ ha
  · intro hj; exact Or.inr ⟨j,hj,rfl⟩

theorem slots_free (h : ℕ) (P Q : Finset ℕ) (hp : P⊆E h) (hq : Q⊆O h) :
    ∀ j∈toSlots h (P,Q), freeSlot h j := by
  intro j hj
  rw [toSlots,mem_union] at hj
  rcases hj with hj|hj
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp (hp ha)).2.1
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    rcases mem_union.mp ha with ha|ha
    · exact (mem_filter.mp (hp (mem_filter.mp ha).1)).2.2 (mem_filter.mp ha).2
    · exact (mem_filter.mp (hq ha)).2.1

theorem slots_eq_bad (h j : ℕ) (P Q : Finset ℕ) (hq : Q⊆O h) (hb : bad h j) :
    (2*j∈toSlots h (P,Q) ↔ 2*j+1∈toSlots h (P,Q)) := by
  have hn : j∉Q := fun hqj=>(mem_filter.mp (hq hqj)).2.2 hb
  rw [mem_even,mem_odd]
  simp [selectedOdds,hb,hn]

theorem slots_inj (h : ℕ) : Set.InjOn (toSlots h) ↑((E h).powerset ×ˢ (O h).powerset) := by
  rintro ⟨P,Q⟩ hP ⟨R,S⟩ hR he
  obtain ⟨_,hQ⟩ := mem_product.mp hP
  obtain ⟨_,hS⟩ := mem_product.mp hR
  have hp : P=R := by ext j; rw [←mem_even h j P Q,←mem_even h j R S,he]
  subst R
  apply Prod.ext
  · rfl
  ext j
  by_cases hb : bad h j
  · exact iff_of_false (fun hm=>(mem_filter.mp ((mem_powerset.mp hQ) hm)).2.2 hb)
      (fun hm=>(mem_filter.mp ((mem_powerset.mp hS) hm)).2.2 hb)
  · have hm := mem_odd h j P Q
    have hm' := mem_odd h j P S
    simp [selectedOdds,hb] at hm hm'
    rw [←hm,←hm',he]

theorem rank_inj (h : ℕ) : Set.InjOn (slotRank h) ↑(range (2*h)) := by
  intro a ha b hb he
  simp only [mem_coe,mem_range] at ha hb
  unfold slotRank at he
  split at he <;> split at he <;> omega

theorem rank_mem_iff (h j : ℕ) (S : Finset ℕ) (hj : j<2*h) (hS : S⊆range (2*h)) :
    slotRank h j∈toRanks h S ↔ j∈S := by
  constructor
  · intro hm
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    have eq := rank_inj h (hS ha) (mem_range.mpr hj) he
    exact eq ▸ ha
  · intro hm
    exact mem_image.mpr ⟨j,hm,rfl⟩

theorem rankMask_inj (h : ℕ) : Set.InjOn (fun P=>toRanks h (toSlots h P)) ↑((E h).powerset ×ˢ (O h).powerset) := by
  intro P hP Q hQ he
  change toRanks h (toSlots h P)=toRanks h (toSlots h Q) at he
  obtain ⟨hp1,hp2⟩ := mem_product.mp hP
  obtain ⟨hq1,hq2⟩ := mem_product.mp hQ
  have hp := slots_free h P.1 P.2 (mem_powerset.mp hp1) (mem_powerset.mp hp2)
  have hq := slots_free h Q.1 Q.2 (mem_powerset.mp hq1) (mem_powerset.mp hq2)
  have hpr : toSlots h P⊆range (2*h) := by intro j hj; have H:=hp j hj; unfold freeSlot at H; exact mem_range.mpr (by omega)
  have hqr : toSlots h Q⊆range (2*h) := by intro j hj; have H:=hq j hj; unfold freeSlot at H; exact mem_range.mpr (by omega)
  apply slots_inj h hP hQ
  ext j
  by_cases hj : j<2*h
  · rw [←rank_mem_iff h j _ hj hpr,←rank_mem_iff h j _ hj hqr,he]
  · exact iff_of_false (fun hm=>hj (mem_range.mp (hpr hm))) (fun hm=>hj (mem_range.mp (hqr hm)))

theorem freeMasks_card (h : ℕ) : (freeMasks h).card=2^((E h).card+(O h).card) := by
  rw [freeMasks,card_image_of_injOn (rankMask_inj h),card_product,card_powerset,card_powerset,pow_add]

theorem freeMasks_properties (h : ℕ) (T : Finset ℕ) (hT : T∈freeMasks h) :
    T⊆Icc 1 (2*h) ∧
    (∀ i∈T,(h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i) ∨ (2 ≤ i ∧ i ≤ h ∧ 2*h+2 < 3*i)) ∧
    ∀ j<h, bad h j → (slotRank h (2*j)∈T ↔ slotRank h (2*j+1)∈T) := by
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
  obtain ⟨hp1,hp2⟩ := mem_product.mp hP
  have hp := slots_free h P.1 P.2 (mem_powerset.mp hp1) (mem_powerset.mp hp2)
  have hpr : toSlots h P⊆range (2*h) := by intro j hj; have H:=hp j hj; unfold freeSlot at H; exact mem_range.mpr (by omega)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have H:=mem_range.mp (hpr hj)
    rw [mem_Icc,slotRank]
    split <;> omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have H:=hp j hj
    unfold freeSlot at H
    unfold slotRank
    split <;> omega
  · intro j hj hb
    rw [rank_mem_iff h _ _ (by omega) hpr,rank_mem_iff h _ _ (by omega) hpr]
    exact slots_eq_bad h j P.1 P.2 (mem_powerset.mp hp2) hb

#print axioms mem_even
#print axioms mem_odd
#print axioms slots_free
#print axioms slots_eq_bad
#print axioms slots_inj
#print axioms rank_inj
#print axioms rank_mem_iff
#print axioms rankMask_inj
#print axioms freeMasks_card
#print axioms freeMasks_properties
end EvenFreeSlotMasks
