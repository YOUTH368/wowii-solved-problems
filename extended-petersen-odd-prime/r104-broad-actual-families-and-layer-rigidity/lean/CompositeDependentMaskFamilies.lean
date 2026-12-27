/- SPDX-License-Identifier: MIT -/
import CompositeBroadSignedFamily

namespace CompositeDependentMaskFamilies
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeBroadSignedFamily CompositeSignedEvenKey CompositeSafeSwapCount CompositeArbitrarySlotPairing

noncomputable section

def dependentLayer (h : ℕ) (T : Finset ℕ) : Finset (ZMod (4*(2*h)+1)) :=
  slotLengthSet (signedEvenDiff h (subsetSwitch T) false)

theorem int_left_odd_iff {h i : ℤ} (sw : ℤ → Bool) (hh : 1 ≤ h)
    (hi : 1 ≤ i) (hu : i ≤ 2*h) :
    (∃ j, 0 ≤ j ∧ j < 2*h ∧ slotInt h sw false j=2*i-1) ↔ sw i=false := by
  constructor
  · rintro ⟨j,hj,hju,he⟩
    unfold slotInt at he
    by_cases hs : false=sw (pairIndex h j)
    · rw [if_pos hs,oddLen] at he
      have hEq : pairIndex h j=i := by omega
      rw [hEq] at hs
      exact hs.symm
    · rw [if_neg hs,evenLen] at he
      omega
  · intro hs
    obtain ⟨j,hj,hju,he⟩ := pairIndex_surj hh hi hu
    refine ⟨j,hj,hju,?_⟩
    rw [slotInt,he,if_pos hs.symm,oddLen,he]

theorem odd_mem_dependentLayer (h : ℕ) (hh : 1 ≤ h) (T : Finset ℕ) (i : ℕ)
    (hi : 1 ≤ i) (hu : i ≤ 2*h) :
    ((2*(i:ℤ)-1:ℤ):ZMod (4*(2*h)+1))∈dependentLayer h T ↔ i∉T := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have h1 : 1≤(i:ℤ) := by exact_mod_cast hi
  have h2 : (i:ℤ)≤2*(h:ℤ) := by exact_mod_cast hu
  have hsw : subsetSwitch T (i:ℤ)=false ↔ i∉T := by simp [subsetSwitch]
  rw [←hsw,←int_left_odd_iff _ hhi h1 h2]
  unfold dependentLayer slotLengthSet
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨j,he⟩
    have hj : (j.val:ℤ)<2*(h:ℤ) := by exact_mod_cast j.isLt
    have hj0 : 0≤(j.val:ℤ) := by positivity
    refine ⟨j.val,hj0,hj,?_⟩
    apply intLength_cast_inj (k:=2*h) _ _ he
    · have := slotInt_bounds (subsetSwitch T) false hhi hj0 hj
      push_cast
      exact ⟨this.1,by omega⟩
    · push_cast
      exact ⟨by omega,by omega⟩
  · rintro ⟨j,hj,hju,he⟩
    let q : Fin (2*h) := ⟨j.toNat,by omega⟩
    refine ⟨q,?_⟩
    change ((slotInt (h:ℤ) (subsetSwitch T) false (q.val:ℤ)):ZMod (4*(2*h)+1)) = _
    have hq : (q.val:ℤ)=j := by dsimp [q]; omega
    rw [hq,he]

theorem dependentLayer_injOn (h : ℕ) (hh : 1≤h) :
    Set.InjOn (dependentLayer h) {T | T⊆Icc 1 (2*h)} := by
  intro T ht U hu he
  ext i
  by_cases hi : i∈Icc 1 (2*h)
  · have hT := odd_mem_dependentLayer h hh T i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    have hU := odd_mem_dependentLayer h hh U i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    rw [he] at hT
    tauto
  · have hnT : i∉T := fun hm=>hi (ht hm)
    have hnU : i∉U := fun hm=>hi (hu hm)
    simp only [hnT,hnU]

/-- Any finite supply of distinct admissible dependent slot masks produces
exactly the same number of literal Class-1 connection sets. -/
theorem dependent_mask_family (h : ℕ) (hh : 1≤h) (M : Finset (Finset ℕ))
    (hS : ∀ T∈M,T⊆Icc 1 (2*h))
    (hA : ∀ T∈M, admissibleDependent h (subsetSwitch T))
    (hG : ∀ T∈M, SlotsCompatible (2*h) (signedEvenDiff h (subsetSwitch T))) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      F.card=M.card ∧ ∀ R∈F,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  refine ⟨M.image (dependentLayer h),?_,?_⟩
  · rw [card_image_of_injOn]
    intro T ht U hu he
    exact dependentLayer_injOn h hh (hS T ht) (hS U hu) he
  · intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    exact dependent_even_actual h _ hh (hA T hT) (hG T hT)

#print axioms int_left_odd_iff
#print axioms odd_mem_dependentLayer
#print axioms dependentLayer_injOn
#print axioms dependent_mask_family
end
end CompositeDependentMaskFamilies
