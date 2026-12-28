/- SPDX-License-Identifier: MIT -/
import ConsecutiveAnchorFamily

namespace ConsecutiveAnchorClosureFamily
open Finset EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral
open ConsecutiveAnchorArithmetic ConsecutiveAnchorSwaps ConsecutiveAnchorSwapGraph
open ConsecutiveAnchorGraph ConsecutiveAnchorFamily CompositeSafeSwapCount CompositeDependentChoiceCount EvenEPG
open scoped BigOperators
abbrev V (k : ℕ) := ZMod (4*k+1)

def lastClosure (h : ℕ) : ℕ := (2*h-4)/3

def closureRanks (h r : ℕ) : Finset ℕ :=
  (highRanks (2*h)).filter (fun j : ℕ => (j:ℤ)+lower r (r+h:ℕ) j+1≠2*((r+h:ℕ):ℤ))

def closureFamily (h r : ℕ) : Finset (Finset (V (2*h))) :=
  (closureRanks h r).powerset.image (fun T=>swapLayer (2*h) r (r+h:ℕ) (subsetSwitch T))

theorem closure_bound (h r : ℕ) (hh : 2≤h) (hr : r≤lastClosure h) :
    r≤h-2 ∧ 3*(r+2)≤2*h+2 ∧ r<(2*h+2)/3 := by
  unfold lastClosure at hr
  omega

theorem closure_condition (h r : ℕ) : Closing ((2*h:ℕ):ℤ) r (r+h:ℕ) := by
  unfold Closing
  left
  push_cast
  ring

theorem closure_midpoint (h r : ℕ) :
    cutMiddle ((2*h:ℕ):ℤ) r (r+h:ℕ) (((2*h:ℕ):ℤ)-1)=2*((r+h:ℕ):ℤ) := by
  unfold cutMiddle
  rw [if_neg (by omega),if_pos (by omega)]

theorem closure_legal (h r : ℕ) (hh : 2≤h) (_hr : r≤lastClosure h) (T : Finset ℕ)
    (hT : T⊆closureRanks h r) :
    Legal ((2*h:ℕ):ℤ) r (r+h:ℕ) (subsetSwitch T) := by
  intro j hj
  have hmem := of_decide_eq_true hj
  change 0≤j ∧ j.toNat∈T at hmem
  have he := mem_filter.mp (hT hmem.2)
  have hi := mem_Icc.mp he.1
  have hj' : ((j.toNat):ℤ)=j := Int.toNat_of_nonneg hmem.1
  have hL := lower_bounds r (r+h:ℕ) j
  rw [closure_midpoint]
  refine ⟨hmem.1,by omega,by omega,?_⟩
  simpa only [hj'] using he.2

theorem closure_layer_inj (h r : ℕ) (hh : 2≤h) (hr : r≤lastClosure h) :
    Set.InjOn (fun T=>swapLayer (2*h) r (r+h:ℕ) (subsetSwitch T)) ↑(powerset (closureRanks h r)) := by
  intro T hT U hU he
  change swapLayer (2*h) r (r+h:ℕ) (subsetSwitch T)=swapLayer (2*h) r (r+h:ℕ) (subsetSwitch U) at he
  have hr' := closure_bound h r hh hr
  have hT' := mem_powerset.mp hT
  have hU' := mem_powerset.mp hU
  ext x
  by_cases hx : x<2*h
  · let i : Fin (2*h) := ⟨x,hx⟩
    have ht := base_mem_iff (2*h) r (r+h:ℕ) (subsetSwitch T) (by omega) (by omega) (by omega) i
    have hu := base_mem_iff (2*h) r (r+h:ℕ) (subsetSwitch U) (by omega) (by omega) (by omega) i
    rw [he] at ht
    have heq := ht.symm.trans hu
    have hi : i.val=x := rfl
    simp [subsetSwitch,hi] at heq
    tauto
  · have hxt : x∉T := fun hm=>hx (by have := (mem_Icc.mp (mem_filter.mp (hT' hm)).1).2; omega)
    have hxu : x∉U := fun hm=>hx (by have := (mem_Icc.mp (mem_filter.mp (hU' hm)).1).2; omega)
    simp [hxt,hxu]

theorem closureFamily_card (h r : ℕ) (hh : 2≤h) (hr : r≤lastClosure h) :
    (closureFamily h r).card=2^(closureRanks h r).card := by
  unfold closureFamily
  rw [card_image_of_injOn (closure_layer_inj h r hh hr),card_powerset]

theorem closureRanks_card_lower (h r : ℕ) :
    (highRanks (2*h)).card-1≤(closureRanks h r).card := by
  classical
  let K := (highRanks (2*h)).filter (fun j : ℕ=>(j:ℤ)+lower r (r+h:ℕ) j+1=2*((r+h:ℕ):ℤ))
  have hK : K.card≤1 := by
    apply Finset.card_le_one.mpr
    intro j hj l hl
    have hJ := (mem_filter.mp hj).2
    have hL := (mem_filter.mp hl).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjl|hlj
    · have hg := lower_gap r (r+h:ℕ) j l (by exact_mod_cast hjl)
      omega
    · have hg := lower_gap r (r+h:ℕ) l j (by exact_mod_cast hlj)
      omega
  have hsum := card_filter_add_card_filter_not (s:=highRanks (2*h))
    (fun j : ℕ=>(j:ℤ)+lower r (r+h:ℕ) j+1=2*((r+h:ℕ):ℤ))
  change K.card+(closureRanks h r).card=(highRanks (2*h)).card at hsum
  omega

theorem early_unswapped (h r x : ℕ) (T : Finset ℕ) (hT : T⊆closureRanks h r)
    (hx : x<(2*h+2)/3) : subsetSwitch T x=false := by
  have hn : x∉T := fun hm=>not_le_of_gt hx (mem_Icc.mp (mem_filter.mp (hT hm)).1).1
  simp [subsetSwitch,hn]

theorem right_not_mem (k : ℕ) (r s : ℤ) (sw : ℤ→Bool)
    (hr : 0≤r) (hrs : r<s) (hs : s≤k) (i : Fin k) :
    swapDiff k r s sw true i∉swapLayer k r s sw := by
  intro hm
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  have hi : (i.val:ℤ)<k := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ)<k := by exact_mod_cast j.isLt
  have hb1 := swapLength_bounds k r s j.val sw hr hrs hs (by positivity) hj false
  have hb2 := swapLength_bounds k r s i.val sw hr hrs hs (by positivity) hi true
  have he' := intLength_cast_inj hb1 hb2 he
  have hn := (swapLength_inj k r s j.val i.val sw hrs (by positivity) hj (by positivity) hi false true he').1
  contradiction

theorem closureFamily_disjoint (h r t : ℕ) (hh : 2≤h)
    (hr : r≤lastClosure h) (ht : t≤lastClosure h) (hrt : r<t) :
    Disjoint (closureFamily h r) (closureFamily h t) := by
  apply disjoint_left.mpr
  intro S hS hS'
  obtain ⟨T,hT,hST⟩ := mem_image.mp hS
  obtain ⟨U,hU,hSU⟩ := mem_image.mp hS'
  have hr' := closure_bound h r hh hr
  have ht' := closure_bound h t hh ht
  let i : Fin (2*h) := ⟨r,by omega⟩
  have he : swapDiff (2*h) r (r+h:ℕ) (subsetSwitch T) false i=((2*r+2:ℕ):V (2*h)) := by
    have hs := early_unswapped h r r T (mem_powerset.mp hT) hr'.2.2
    have hlen : swapLength ((2*h:ℕ):ℤ) r (r+h:ℕ) (subsetSwitch T) false r=2*(r:ℤ)+2 := by
      unfold swapLength side cutLength lower
      simp only [hs,Bool.false_eq_true,if_false,add_zero]
      omega
    change ((swapLength ((2*h:ℕ):ℤ) r (r+h:ℕ) (subsetSwitch T) false r:ℤ):V (2*h))=_
    rw [hlen]
    push_cast
    ring
  have he' : swapDiff (2*h) t (t+h:ℕ) (subsetSwitch U) true i=((2*r+2:ℕ):V (2*h)) := by
    have hs := early_unswapped h t r U (mem_powerset.mp hU) hr'.2.2
    have hlen : swapLength ((2*h:ℕ):ℤ) t (t+h:ℕ) (subsetSwitch U) true r=2*(r:ℤ)+2 := by
      unfold swapLength side cutLength lower
      simp only [hs,Bool.false_eq_true,if_false,if_true]
      omega
    change ((swapLength ((2*h:ℕ):ℤ) t (t+h:ℕ) (subsetSwitch U) true r:ℤ):V (2*h))=_
    rw [hlen]
    push_cast
    ring
  have hm : ((2*r+2:ℕ):V (2*h))∈swapLayer (2*h) r (r+h:ℕ) (subsetSwitch T) := by
    rw [←he]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hn := right_not_mem (2*h) t (t+h:ℕ) (subsetSwitch U) (by omega) (by omega) (by omega) i
  rw [he'] at hn
  change swapLayer (2*h) r (r+h:ℕ) (subsetSwitch T)=S at hST
  change swapLayer (2*h) t (t+h:ℕ) (subsetSwitch U)=S at hSU
  exact hn (hSU.symm ▸ (hST ▸ hm))

theorem closureFamily_avoids_old (h r : ℕ) (hh : 2≤h) (hr : r≤lastClosure h) :
    Disjoint (closureFamily h r) (dependentChoiceFamily h) := by
  apply disjoint_left.mpr
  intro S hS hOld
  obtain ⟨T,hT,hST⟩ := mem_image.mp hS
  obtain ⟨p,_,hpS⟩ := mem_image.mp hOld
  have hr' := closure_bound h r hh hr
  let i : Fin (2*h) := ⟨r,by omega⟩
  have he : swapDiff (2*h) r (r+h:ℕ) (subsetSwitch T) true i=((2*r+3:ℕ):V (2*h)) := by
    have hs := early_unswapped h r r T (mem_powerset.mp hT) hr'.2.2
    have hlen : swapLength ((2*h:ℕ):ℤ) r (r+h:ℕ) (subsetSwitch T) true r=2*(r:ℤ)+3 := by
      unfold swapLength side cutLength lower
      simp only [hs,Bool.false_eq_true,if_false,if_true]
      omega
    change ((swapLength ((2*h:ℕ):ℤ) r (r+h:ℕ) (subsetSwitch T) true r:ℤ):V (2*h))=_
    rw [hlen]
    push_cast
    ring
  have hn := right_not_mem (2*h) r (r+h:ℕ) (subsetSwitch T) (by omega) (by omega) (by omega) i
  rw [he] at hn
  have ha := choiceSwap_admissible (h:ℤ) p
  have hf : choiceSwap (h:ℤ) p (r+2)=false := by
    cases he' : choiceSwap (h:ℤ) p (r+2)
    · rfl
    · rcases ha _ he' with hh'|hh' <;> omega
  have hm := (odd_length_mem_slots_iff h (choiceSwap (h:ℤ) p) (by omega) (i:=(r:ℤ)+2)
      (by omega) (by omega)).mpr hf
  have hm' : ((2*r+3:ℕ):V (2*h))∈slotLengthSet (CompositeSignedEvenKey.signedEvenDiff h (choiceSwap h p) false) := by
    convert hm using 2
    push_cast
    ring
  change swapLayer (2*h) r (r+h:ℕ) (subsetSwitch T)=S at hST
  exact hn (hST.symm ▸ (hpS ▸ hm'))

theorem closureFamily_class1 (h r q : ℕ) (hq : q.Prime) (hq7 : 7≤q) (hh : 2≤h)
    (hn : 4*(2*h)+1=3*q) (hr : r≤lastClosure h) :
    ∀ R∈closureFamily h r,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  have hr' := closure_bound h r hh hr
  exact swap_semiprime_class1 (2*h) q hq hq7 hn r (r+h:ℕ) (subsetSwitch T)
    (by omega) (by omega) (by omega) (closure_condition h r) (closure_legal h r hh hr T (mem_powerset.mp hT))

#print axioms closure_bound
#print axioms closure_legal
#print axioms closure_layer_inj
#print axioms closureFamily_card
#print axioms closureRanks_card_lower
#print axioms right_not_mem
#print axioms closureFamily_disjoint
#print axioms closureFamily_avoids_old
#print axioms closureFamily_class1
end ConsecutiveAnchorClosureFamily
