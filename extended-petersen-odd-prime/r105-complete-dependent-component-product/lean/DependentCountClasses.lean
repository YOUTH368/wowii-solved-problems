/- SPDX-License-Identifier: MIT -/
import DependentRootInventory
import DependentFactorProduct

namespace DependentRootInventory
open Finset CompositeDependentSlotComponents EvenFreeSlotMasks DependentBadInventory

theorem dep_iff_mem (q j : ℕ) : Dep (3*q+1) j ↔ j∈depSlots q := (dep_interval q j).symm

theorem free_iff_mem (q j : ℕ) : freeSlot (3*q+1) j ↔ j∈freeSlots q := by
  simp [freeSlot,freeSlots]
  omega

theorem bad_iff_mod (q j : ℕ) : badSlot (3*q+1) j ↔ j%6=0 ∨ j%6=1 := by
  unfold badSlot bad
  omega

theorem good_dep_root (h r : ℕ) (hd : Dep h r) (hb : ¬badSlot h r) : r∈roots h :=
  mem_image.mpr ⟨r,dep_in_base h r hd,by simp [root,hb]⟩

theorem bad_dep_root (h r : ℕ) (hd : Dep h r) (hb : badSlot h r) (hm : r%2=0) : r∈roots h :=
  mem_image.mpr ⟨r,dep_in_base h r hd,by simp [root,hb]; omega⟩

theorem good_leaf_count (h r : ℕ) (hr : r∈roots h) (hb : ¬badSlot h r) :
    (leaves h r).card = if Dep h r then 1 else 0 := by
  rw [leaves_card,centers_good h r hr hb]
  rw [filter_singleton]
  by_cases hd : Dep h r <;> simp [hd]

theorem bad_leaf_count (h r : ℕ) (hr : r∈roots h) (hb : badSlot h r) :
    (leaves h r).card=(if Dep h r then 1 else 0)+(if Dep h (r+1) then 1 else 0) := by
  rw [leaves_card,centers_bad h r hr hb]
  rw [filter_insert,filter_singleton]
  by_cases hd : Dep h r <;> by_cases he : Dep h (r+1) <;> simp [hd,he]

theorem good_enabled (h r : ℕ) (hr : r∈roots h) (hb : ¬badSlot h r) :
    enabled h r↔Allowed h r := by
  simp [enabled,centers_good h r hr hb]

theorem bad_enabled (h r : ℕ) (hr : r∈roots h) (hb : badSlot h r) :
    enabled h r↔Allowed h r ∧ Allowed h (r+1) := by
  simp [enabled,centers_bad h r hr hb]

theorem classOne (q r : ℕ) (hr : r∈roots (3*q+1)) :
    (enabled (3*q+1) r ∧ (leaves (3*q+1) r).card=1) ↔
      (¬badSlot (3*q+1) r ∧ Dep (3*q+1) r) ∨
      (badSlot (3*q+1) r ∧ Dep (3*q+1) r ∧ freeSlot (3*q+1) (r+1)) := by
  let h:=3*q+1
  change (enabled h r ∧ (leaves h r).card=1) ↔
      (¬badSlot h r ∧ Dep h r) ∨ (badSlot h r ∧ Dep h r ∧ freeSlot h (r+1))
  by_cases hb : badSlot h r
  · rw [bad_enabled h r hr hb,bad_leaf_count h r hr hb]
    have hrev : ¬ (freeSlot h r ∧ Dep h (r+1)) := by
      unfold freeSlot Dep h
      omega
    have hd0 := dep_free_disjoint h r
    have hd1 := dep_free_disjoint h (r+1)
    by_cases hp : Dep h r <;> by_cases hs : Dep h (r+1) <;>
      simp [hb,Allowed,hp,hs] at * <;> tauto
  · rw [good_enabled h r hr hb,good_leaf_count h r hr hb]
    by_cases hd : Dep h r <;> simp [hb,Allowed,hd]

theorem classTwo (h r : ℕ) (hr : r∈roots h) :
    (enabled h r ∧ (leaves h r).card=2) ↔ badSlot h r ∧ Dep h r ∧ Dep h (r+1) := by
  by_cases hb : badSlot h r
  · rw [bad_enabled h r hr hb,bad_leaf_count h r hr hb]
    by_cases hp : Dep h r <;> by_cases hs : Dep h (r+1) <;> simp [hb,Allowed,hp,hs]
  · rw [good_enabled h r hr hb,good_leaf_count h r hr hb]
    by_cases hd : Dep h r <;> simp [hb,Allowed,hd]

theorem oneRoots (q : ℕ) :
    ((roots (3*q+1)).filter (fun r=>enabled (3*q+1) r ∧ (leaves (3*q+1) r).card=1)) =
      goodDep q ∪ (mixedDep q).image (6*·) := by
  ext r
  rw [mem_filter,mem_union]
  constructor
  · rintro ⟨hr,h1⟩
    rcases (classOne q r hr).mp h1 with ⟨hb,hd⟩|⟨hb,hd,hf⟩
    · left
      have he := (dep_iff_mem q r).mp hd
      have hb' := (bad_iff_mod q r).not.mp hb
      exact mem_filter.mpr ⟨he,by tauto⟩
    · right
      have hm := (root_mem _ _).mp hr |>.2.2 hb
      have hmod := (bad_iff_mod q r).mp hb
      have he : 6*(r/6)=r := by omega
      refine mem_image.mpr ⟨r/6,?_,he⟩
      rw [mixedDep_mem]
      have h1 := (dep_iff_mem q r).mp hd
      have h2 := (free_iff_mem q (r+1)).mp hf
      simp only [depSlots,freeSlots,mem_Ico,mem_Icc] at h1 h2
      omega
  · rintro (hg|hm)
    · obtain ⟨hd,hb⟩ := mem_filter.mp hg
      have hd' := (dep_iff_mem q r).mpr hd
      have hb' : ¬badSlot (3*q+1) r := by rw [bad_iff_mod]; tauto
      have hr := good_dep_root _ _ hd' hb'
      exact ⟨hr,(classOne q r hr).mpr (Or.inl ⟨hb',hd'⟩)⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
      have hT := (mixedDep_mem q t).mp ht
      have hd' : Dep (3*q+1) (6*t) := (dep_iff_mem q _).mpr (by
        simp only [depSlots,mem_Ico]; omega)
      have hf' : freeSlot (3*q+1) (6*t+1) := (free_iff_mem q _).mpr (by
        simp only [freeSlots,mem_Icc]; omega)
      have hb' : badSlot (3*q+1) (6*t) := (bad_iff_mod q _).mpr (by omega)
      have hr := bad_dep_root _ _ hd' hb' (by omega)
      exact ⟨hr,(classOne q _ hr).mpr (Or.inr ⟨hb',hd',hf'⟩)⟩

theorem doubleDep_mem (q t : ℕ) :
    t∈doubleDep q ↔ 6*t∈depSlots q ∧ 6*t+1∈depSlots q := by
  simp only [doubleDep,mem_filter,mem_range,depSlots,mem_Ico]
  omega

theorem twoRoots (q : ℕ) :
    ((roots (3*q+1)).filter (fun r=>enabled (3*q+1) r ∧ (leaves (3*q+1) r).card=2)) =
      (doubleDep q).image (6*·) := by
  ext r
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hr,h2⟩
    obtain ⟨hb,hd0,hd1⟩ := (classTwo _ _ hr).mp h2
    have hm := (root_mem _ _).mp hr |>.2.2 hb
    have hmod := (bad_iff_mod q r).mp hb
    have he : 6*(r/6)=r := by omega
    refine ⟨r/6,?_,he⟩
    rw [doubleDep_mem,he]
    exact ⟨(dep_iff_mem q _).mp hd0,(dep_iff_mem q _).mp hd1⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hd0,hd1⟩ := (doubleDep_mem q t).mp ht
    have hd0' := (dep_iff_mem q _).mpr hd0
    have hb' : badSlot (3*q+1) (6*t) := (bad_iff_mod q _).mpr (by omega)
    have hr := bad_dep_root _ _ hd0' hb' (by omega)
    exact ⟨hr,(classTwo _ _ hr).mpr ⟨hb',hd0',(dep_iff_mem q _).mpr hd1⟩⟩

theorem oneRoots_card (q : ℕ) :
    (((roots (3*q+1)).filter (fun r=>enabled (3*q+1) r ∧ (leaves (3*q+1) r).card=1))).card =
      (goodDep q).card+(mixedDep q).card := by
  have hd : Disjoint (goodDep q) ((mixedDep q).image (6*·)) := by
    apply disjoint_left.mpr
    intro r hr hm
    obtain ⟨t,_,rfl⟩ := mem_image.mp hm
    have he := (mem_filter.mp hr).2.1
    omega
  rw [oneRoots,card_union_of_disjoint hd,card_image_of_injOn]
  intro a _ b _ he
  dsimp at he
  omega

theorem twoRoots_card (q : ℕ) :
    (((roots (3*q+1)).filter (fun r=>enabled (3*q+1) r ∧ (leaves (3*q+1) r).card=2))).card =
      (doubleDep q).card := by
  rw [twoRoots,card_image_of_injOn]
  intro a _ b _ he
  dsimp at he
  omega

#print axioms dep_iff_mem
#print axioms free_iff_mem
#print axioms bad_iff_mod
#print axioms good_dep_root
#print axioms bad_dep_root
#print axioms good_leaf_count
#print axioms bad_leaf_count
#print axioms good_enabled
#print axioms bad_enabled
#print axioms classOne
#print axioms classTwo
#print axioms oneRoots
#print axioms doubleDep_mem
#print axioms twoRoots
#print axioms oneRoots_card
#print axioms twoRoots_card
end DependentRootInventory
