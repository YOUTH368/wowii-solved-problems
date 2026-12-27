/- SPDX-License-Identifier: MIT -/
import CompositeTwistBase

namespace CompositeTwistBaseCover
open Finset EPGOrbit CompositeTwistBase

def baseCycleCover {m : ℕ} [NeZero m] (C : ZMod m → ZMod m) : Finset (Sym2 (ZMod m)) :=
  univ.image (fun z=>s(C z,C (z+1)))

theorem base_cycle_card {m : ℕ} [NeZero m] (hm : 3  ≤  m)
    (C : ZMod m → ZMod m) (hc : Function.Injective C) :
    (baseCycleCover C).card=m := by
  classical
  unfold baseCycleCover
  rw [card_image_of_injective,card_univ,ZMod.card]
  intro x y he
  rcases Sym2.eq_iff.mp he with h|h
  · exact hc h.1
  · have h1 := hc h.1
    have h2 := hc h.2
    have hz : (2:ZMod m)=0 := by linear_combination h2-h1
    have hv := congrArg ZMod.val hz
    have hcast : (2:ZMod m)=((2:ℕ):ZMod m) := by norm_num
    rw [hcast,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
    omega

theorem base_classes_disjoint {m : ℕ} [NeZero m] {a : ZMod m}
    (hno : NoOpposite ({a,1}:Finset (ZMod m))) (hne : a  ≠  1)
    {e : Sym2 (ZMod m)} (hF : BaseFirst a e) (hS : BaseSecond a e) : False := by
  have ha : a∈({a,1}:Finset (ZMod m)) := mem_insert_self _ _
  have h1 : (1:ZMod m)∈({a,1}:Finset (ZMod m)) := by simp
  rcases hF with ⟨x,hx0,hxa,hx⟩|⟨x,hxc,hx⟩ <;>
    rcases hS with ⟨y,hyc,hy⟩|⟨y,hy0,hy1,hy⟩
  · rcases (orbitEdge_eq_iff 1 1 x y).mp (hx.symm.trans hy) with h|h
    · rcases hyc with he|he
      · exact hx0 (h.1.trans he)
      · exact hxa (h.1.trans he)
    · exact hno 1 h1 (h.2 ▸ h1)
  · rcases (orbitEdge_eq_iff 1 a x y).mp (hx.symm.trans hy) with h|h
    · exact hne h.2.symm
    · exact hno a ha (h.2 ▸ h1)
  · rcases (orbitEdge_eq_iff a 1 x y).mp (hx.symm.trans hy) with h|h
    · exact hne h.2
    · exact hno 1 h1 (h.2 ▸ ha)
  · rcases (orbitEdge_eq_iff a a x y).mp (hx.symm.trans hy) with h|h
    · rcases hxc with he|he
      · exact hy0 (h.1.symm.trans he)
      · exact hy1 (h.1.symm.trans he)
    · exact hno a ha (h.2 ▸ ha)

theorem base_first_mem {m : ℕ} [NeZero m] {a : ZMod m}
    {e : Sym2 (ZMod m)} (h : BaseFirst a e) : e∈edgeCover ({a,1}:Finset (ZMod m)) := by
  rcases h with ⟨x,_,_,rfl⟩|⟨x,_,rfl⟩
  · exact mem_biUnion.mpr ⟨1,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  · exact mem_biUnion.mpr ⟨a,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem base_second_mem {m : ℕ} [NeZero m] {a : ZMod m}
    {e : Sym2 (ZMod m)} (h : BaseSecond a e) : e∈edgeCover ({a,1}:Finset (ZMod m)) := by
  rcases h with ⟨x,_,rfl⟩|⟨x,_,_,rfl⟩
  · exact mem_biUnion.mpr ⟨1,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  · exact mem_biUnion.mpr ⟨a,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

/-- Exact cover and exact classes for the two switched base cycles.
The hypothesis excludes parallel or opposite direction orbits. -/
theorem base_exact_classes {m : ℕ} [NeZero m] (hm : 3  ≤  m)
    (a : ZMod m) (hno : NoOpposite ({a,1}:Finset (ZMod m))) (hne : a  ≠  1)
    (C D : ZMod m → ZMod m) (hc : Function.Bijective C) (hd : Function.Bijective D)
    (hC : ∀ z, BaseFirst a s(C z,C (z+1))) (hD : ∀ z, BaseSecond a s(D z,D (z+1))) :
    Disjoint (baseCycleCover C) (baseCycleCover D)  ∧ 
    (baseCycleCover C)∪(baseCycleCover D)=edgeCover {a,1}  ∧ 
    (∀ e, e∈baseCycleCover C ↔ BaseFirst a e)  ∧ 
    (∀ e, e∈baseCycleCover D ↔ BaseSecond a e) := by
  classical
  have hClsC (e : Sym2 (ZMod m)) (he : e∈baseCycleCover C) : BaseFirst a e := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact hC z
  have hClsD (e : Sym2 (ZMod m)) (he : e∈baseCycleCover D) : BaseSecond a e := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact hD z
  have hdis : Disjoint (baseCycleCover C) (baseCycleCover D) := by
    rw [disjoint_left]
    intro e he hf
    exact base_classes_disjoint hno hne (hClsC e he) (hClsD e hf)
  have hsub : (baseCycleCover C)∪(baseCycleCover D)⊆edgeCover {a,1} := by
    intro e he
    rcases mem_union.mp he with he|he
    · exact base_first_mem (hClsC e he)
    · exact base_second_mem (hClsD e he)
  have hcover := eq_of_subset_of_card_le hsub (by
    rw [card_edgeCover _ hno,card_union_of_disjoint hdis,base_cycle_card hm C hc.injective,
      base_cycle_card hm D hd.injective,card_insert_of_notMem (by simpa using hne),card_singleton,ZMod.card]
    omega)
  refine ⟨hdis,hcover,fun e=>⟨hClsC e,?_⟩,fun e=>⟨hClsD e,?_⟩⟩
  · intro h
    have he : e∈baseCycleCover C ∪ baseCycleCover D := hcover.symm ▸ base_first_mem h
    exact (mem_union.mp he).resolve_right (fun hd' => base_classes_disjoint hno hne h (hClsD e hd'))
  · intro h
    have he : e∈baseCycleCover C ∪ baseCycleCover D := hcover.symm ▸ base_second_mem h
    exact (mem_union.mp he).resolve_left (fun hc' => base_classes_disjoint hno hne (hClsC e hc') h)

/-- Unique cyclic edge index for every horizontal origin in its
assigned base cycle. This is exactly the input needed to expand its
wrap edge through a new pair of rows. -/
theorem base_origin_index {m : ℕ} [NeZero m] (hm : 3  ≤  m)
    (a : ZMod m) (hno : NoOpposite ({a,1}:Finset (ZMod m))) (hne : a  ≠  1)
    (C D : ZMod m → ZMod m) (hc : Function.Bijective C) (hd : Function.Bijective D)
    (hC : ∀ z, BaseFirst a s(C z,C (z+1))) (hD : ∀ z, BaseSecond a s(D z,D (z+1))) :
    (∀ j : ZMod m, j=0  ∨  j=1 → ∃ z, s(C z,C (z+1))=orbitEdge a j)  ∧ 
    (∀ j : ZMod m, j ≠ 0 → j ≠ 1 → ∃ z, s(D z,D (z+1))=orbitEdge a j) := by
  obtain ⟨_,_,hF,hS⟩ := base_exact_classes hm a hno hne C D hc hd hC hD
  constructor
  · intro j hj
    have he := (hF (orbitEdge a j)).mpr (Or.inr ⟨j,hj,rfl⟩)
    obtain ⟨z,_,hz⟩ := mem_image.mp he
    exact ⟨z,hz⟩
  · intro j hj0 hj1
    have he := (hS (orbitEdge a j)).mpr (Or.inr ⟨j,hj0,hj1,rfl⟩)
    obtain ⟨z,_,hz⟩ := mem_image.mp he
    exact ⟨z,hz⟩

#print axioms base_cycle_card
#print axioms base_classes_disjoint
#print axioms base_first_mem
#print axioms base_second_mem
#print axioms base_exact_classes
#print axioms base_origin_index
end CompositeTwistBaseCover
