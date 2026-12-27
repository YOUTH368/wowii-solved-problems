/- SPDX-License-Identifier: MIT -/
import CompositeDependentSlotComponents
import DependentBadInventory

namespace DependentRootInventory
open Finset CompositeDependentSlotComponents EvenFreeSlotMasks
def freeEnabled (h r : ℕ) : Prop := ∀ j∈centers h r,freeSlot h j
instance (h r:ℕ) : Decidable (freeEnabled h r) := by unfold freeEnabled; infer_instance
def choiceSlots (h : ℕ) : Finset ℕ := (E h).image (2*·) ∪ (O h).image (fun j=>2*j+1)

theorem root_mem (h r : ℕ) :
    r∈roots h ↔ r<2*h ∧ r∉targets h ∧ (badSlot h r→ r%2=0) := by
  constructor
  · intro hr
    obtain ⟨j,hj,he⟩ := mem_image.mp hr
    have hJ := mem_sdiff.mp hj
    have hdiv : r/2=j/2 := by rw [←he,root_div]
    have hb : badSlot h r↔badSlot h j := by simp only [badSlot,hdiv]
    have hjl := mem_range.mp hJ.1
    refine ⟨by omega,?_,?_⟩
    · by_cases hbad : badSlot h r
      · exact fun ht=>(target_properties h r ht).2.2.2 hbad
      · have he' : j=r := by simpa [root,show ¬badSlot h j from fun hj=>hbad (hb.mpr hj)] using he
        exact he' ▸ hJ.2
    · intro hbad
      rw [root,if_pos (hb.mp hbad)] at he
      omega
  · rintro ⟨hr,hnt,hmod⟩
    apply mem_image.mpr
    refine ⟨r,mem_sdiff.mpr ⟨mem_range.mpr hr,hnt⟩,?_⟩
    unfold root
    split
    · rename_i hb
      have hm := hmod hb
      omega
    · rfl

theorem centers_good (h r : ℕ) (hr : r∈roots h) (hb : ¬badSlot h r) :
    centers h r = {r} := by
  ext j
  simp only [centers,mem_filter,mem_singleton]
  constructor
  · rintro ⟨_,he⟩
    rcases (root_eq_iff h j r).mp (he.trans (show root h r=r by simp [root,hb]).symm) with h|⟨he,hbad⟩
    · exact h
    · exact False.elim (hb (by simpa only [badSlot,←he] using hbad))
  · intro he; subst j
    have ⟨hr,hnot,_⟩ := (root_mem h r).mp hr
    exact ⟨mem_sdiff.mpr ⟨mem_range.mpr hr,hnot⟩,by simp [root,hb]⟩

theorem centers_bad (h r : ℕ) (hr : r∈roots h) (hb : badSlot h r) :
    centers h r = {r,r+1} := by
  have ⟨hR,hnt,hmod⟩ := (root_mem h r).mp hr
  have hm := hmod hb
  have he0 : root h r=r := by simp [root,hb]; omega
  ext j
  simp only [centers,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,he⟩
    rcases (root_eq_iff h j r).mp (he.trans he0.symm) with he|⟨hd,_⟩ <;> omega
  · intro hj
    have hdiv : j/2=r/2 := by omega
    have hb' : badSlot h j := by simpa only [badSlot,hdiv] using hb
    exact ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun ht=>(target_properties h j ht).2.2.2 hb'⟩,
      by simp [root,hb',hdiv]; omega⟩

theorem leaves_card (h r : ℕ) :
    (leaves h r).card=((centers h r).filter (Dep h)).card := by
  unfold leaves
  apply card_image_of_injOn
  intro a ha b hb he
  have hA := mem_filter.mp ha
  have hB := mem_filter.mp hb
  exact partner_injective h (mem_filter.mpr ⟨(mem_sdiff.mp (centers_sub h r hA.1)).1,hA.2⟩)
      (mem_filter.mpr ⟨(mem_sdiff.mp (centers_sub h r hB.1)).1,hB.2⟩) he

theorem leaves_le_two (h r : ℕ) (hr : r∈roots h) : (leaves h r).card≤2 := by
  rw [leaves_card]
  have he := card_filter_le (s:=centers h r) (p:=Dep h)
  by_cases hb : badSlot h r
  · rw [centers_bad h r hr hb] at he ⊢
    simp at he
    omega
  · rw [centers_good h r hr hb] at he ⊢
    simp at he
    omega

theorem choiceSlots_mem (h r : ℕ) :
    r∈choiceSlots h ↔ r<2*h ∧ freeSlot h r ∧
      (badSlot h r → r%2=0 ∧ freeSlot h (r+1)) := by
  rw [choiceSlots,mem_union]
  constructor
  · rintro (he|ho)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      have hh := mem_filter.mp hj
      have hj' := mem_range.mp hh.1
      refine ⟨by omega,hh.2.1,?_⟩
      intro hb
      exact ⟨by omega,hh.2.2 (by simpa [badSlot] using hb)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ho
      have hh := mem_filter.mp hj
      have hj' := mem_range.mp hh.1
      refine ⟨by omega,hh.2.1,?_⟩
      intro hb
      exact False.elim (hh.2.2 (by simpa [badSlot,show (2*j+1)/2=j by omega] using hb))
  · rintro ⟨hr,hfree,hb⟩
    by_cases hm : r%2=0
    · left
      refine mem_image.mpr ⟨r/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
      rw [show 2*(r/2)=r by omega]
      exact ⟨hfree,fun hbad=>(hb hbad).2⟩
    · right
      refine mem_image.mpr ⟨r/2,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
      rw [show 2*(r/2)+1=r by omega]
      exact ⟨hfree,fun hbad=>hm (hb hbad).1⟩

theorem freeEnabled_mem (h r : ℕ) :
    r ∈ (roots h).filter (freeEnabled h) ↔ r∈choiceSlots h ∧ r∉targets h := by
  rw [mem_filter,choiceSlots_mem,root_mem]
  constructor
  · rintro ⟨⟨hr,hnt,hm⟩,hf⟩
    have hr' : r∈roots h := (root_mem h r).mpr ⟨hr,hnt,hm⟩
    by_cases hb : badSlot h r
    · have he := centers_bad h r hr' hb
      unfold freeEnabled at hf
      rw [he] at hf
      exact ⟨⟨hr,hf r (by simp),fun _=>⟨hm hb,hf (r+1) (by simp)⟩⟩,hnt⟩
    · have he := centers_good h r hr' hb
      unfold freeEnabled at hf
      rw [he] at hf
      exact ⟨⟨hr,hf r (by simp),fun h=>False.elim (hb h)⟩,hnt⟩
  · rintro ⟨⟨hr,hf,hm⟩,hnt⟩
    have hr' := (root_mem h r).mpr ⟨hr,hnt,fun hb=>(hm hb).1⟩
    refine ⟨⟨hr,hnt,fun hb=>(hm hb).1⟩,?_⟩
    unfold freeEnabled
    by_cases hb : badSlot h r
    · rw [centers_bad h r hr' hb]
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hf
      · rw [mem_singleton] at hj
        rw [hj]
        exact (hm hb).2
    · rw [centers_good h r hr' hb]
      intro j hj
      rw [mem_singleton] at hj
      rw [hj]
      exact hf

theorem choiceSlots_card (h : ℕ) : (choiceSlots h).card=h-(affected h).card := by
  have hd : Disjoint ((E h).image (2*·)) ((O h).image (fun j=>2*j+1)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨i,_,he⟩ := mem_image.mp hb
    omega
  have h1 : Set.InjOn (fun j:ℕ=>2*j) ↑(E h) := by intro j _ i _ he; dsimp at he; omega
  have h2 : Set.InjOn (fun j:ℕ=>2*j+1) ↑(O h) := by intro j _ i _ he; dsimp at he; omega
  rw [choiceSlots,card_union_of_disjoint hd,card_image_of_injOn h1,card_image_of_injOn h2,exact_exponent]

theorem targets_subset_choice (h : ℕ) : targets h⊆choiceSlots h := by
  intro a ha
  obtain ⟨hr,hf,_,hb⟩ := target_properties h a ha
  exact (choiceSlots_mem h a).mpr ⟨mem_range.mp hr,hf,fun h=>False.elim (hb h)⟩

theorem freeEnabled_card (h : ℕ) : ((roots h).filter (freeEnabled h)).card+(targets h).card=h-(affected h).card := by
  have he : (roots h).filter (freeEnabled h)=choiceSlots h\targets h := by ext r; rw [freeEnabled_mem,mem_sdiff]
  rw [he,card_sdiff_of_subset (targets_subset_choice h)]
  have hl := card_le_card (targets_subset_choice h)
  rw [choiceSlots_card] at hl ⊢
  omega

theorem enabled_zero_iff (h r : ℕ) (_hr : r∈roots h) :
    enabled h r ∧ (leaves h r).card=0 ↔ freeEnabled h r := by
  rw [leaves_card,card_eq_zero]
  constructor
  · rintro ⟨he,hz⟩ j hj
    have hn : ¬Dep h j := by
      intro hd
      have hmem : j∈(centers h r).filter (Dep h) := mem_filter.mpr ⟨hj,hd⟩
      rw [hz] at hmem
      simp at hmem
    exact (he j hj).resolve_right hn
  · intro hf
    refine ⟨fun j hj=>Or.inl (hf j hj),?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact dep_free_disjoint h j h2 (hf j h1)

#print axioms root_mem
#print axioms centers_good
#print axioms centers_bad
#print axioms leaves_card
#print axioms leaves_le_two
#print axioms choiceSlots_mem
#print axioms freeEnabled_mem
#print axioms choiceSlots_card
#print axioms targets_subset_choice
#print axioms freeEnabled_card
#print axioms enabled_zero_iff
end DependentRootInventory
