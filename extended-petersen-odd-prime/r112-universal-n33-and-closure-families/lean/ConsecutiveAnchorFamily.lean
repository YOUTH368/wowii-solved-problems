/- SPDX-License-Identifier: MIT -/
import ConsecutiveAnchorSwapGraph
import ConsecutiveAnchorGraph
import CompositeSafeSwapCount

namespace ConsecutiveAnchorFamily
open Finset EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral
open ConsecutiveAnchorArithmetic ConsecutiveAnchorSwaps ConsecutiveAnchorSwapGraph
open ConsecutiveAnchorGraph CompositeSafeSwapCount CompositeDependentChoiceCount
abbrev V (k : ℕ) := ZMod (4*k+1)

def highRanks (k : ℕ) : Finset ℕ := Icc ((k+2)/3) (k-2)

theorem high_legal (h : ℕ) (hh : 2≤h) (T : Finset ℕ) (hT : T⊆highRanks (2*h)) :
    Legal (2*h:ℕ) 0 h (subsetSwitch T) := by
  intro j hj
  have hb : 0≤j ∧ j.toNat∈T := of_decide_eq_true hj
  have hi := mem_Icc.mp (hT hb.2)
  have hi' : ((j.toNat):ℤ)=j := Int.toNat_of_nonneg hb.1
  have h1 : (2*(h:ℤ)+2)/3≤j := by omega
  have h2 : j+1<2*(h:ℤ) := by omega
  have h3 := lower_bounds 0 h j
  have hclose : cutMiddle ((2*h:ℕ):ℤ) 0 h (((2*h:ℕ):ℤ)-1)=2*(h:ℤ) := by
    unfold cutMiddle
    rw [if_neg (by omega),if_pos (by omega)]
  rw [hclose]
  omega

theorem base_mem_iff (k : ℕ) (r s : ℤ) (sw : ℤ→Bool)
    (hr : 0≤r) (hrs : r<s) (hs : s≤k) (i : Fin k) :
    (anchorDiff k r s false i)∈swapLayer k r s sw ↔ sw i.val=false := by
  constructor
  · intro hm
    obtain ⟨j,_,he⟩ := mem_image.mp hm
    have hi : (i.val:ℤ)<k := by exact_mod_cast i.isLt
    have hj : (j.val:ℤ)<k := by exact_mod_cast j.isLt
    have hb1 := cutLength_bounds k r s j.val hr hrs hs (by positivity) hj (side sw j.val false)
    have hb2 := cutLength_bounds k r s i.val hr hrs hs (by positivity) hi false
    have he' := intLength_cast_inj hb1 hb2 he
    obtain ⟨hb,hval⟩ := cutLength_inj k r s j.val i.val hrs (by positivity) hj (by positivity) hi _ _ he'
    have hji : j=i := Fin.ext (by exact_mod_cast hval)
    subst j
    unfold side at hb
    cases hsw : sw i.val <;> simp [hsw] at hb ⊢
  · intro hh
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    simp [anchorDiff,swapDiff,swapLength,side,hh]

def highFamily (h : ℕ) : Finset (Finset (V (2*h))) :=
  (powerset (highRanks (2*h))).image (fun T=>swapLayer (2*h) 0 h (subsetSwitch T))

theorem high_layer_inj (h : ℕ) (hh : 2≤h) :
    Set.InjOn (fun T=>swapLayer (2*h) 0 h (subsetSwitch T)) ↑(powerset (highRanks (2*h))) := by
  intro T hT U hU he
  change swapLayer (2*h) 0 h (subsetSwitch T)=swapLayer (2*h) 0 h (subsetSwitch U) at he
  have hT' := mem_powerset.mp hT
  have hU' := mem_powerset.mp hU
  ext x
  by_cases hx : x<2*h
  · let i : Fin (2*h) := ⟨x,hx⟩
    have ht := base_mem_iff (2*h) 0 h (subsetSwitch T) (by omega) (by omega) (by omega) i
    have hu := base_mem_iff (2*h) 0 h (subsetSwitch U) (by omega) (by omega) (by omega) i
    rw [he] at ht
    have heq := ht.symm.trans hu
    have hi : i.val=x := rfl
    simp [subsetSwitch,hi] at heq
    tauto
  · have hxt : x∉T := fun hm=>hx (by have := (mem_Icc.mp (hT' hm)).2; omega)
    have hxu : x∉U := fun hm=>hx (by have := (mem_Icc.mp (hU' hm)).2; omega)
    simp [hxt,hxu]

theorem highRanks_card (h : ℕ) (hh : 2≤h) : (highRanks (2*h)).card=2*h-1-(2*h+2)/3 := by
  unfold highRanks
  rw [Nat.card_Icc]
  omega

theorem highFamily_card (h : ℕ) (hh : 2≤h) :
    (highFamily h).card=2^(2*h-1-(2*h+2)/3) := by
  unfold highFamily
  rw [card_image_of_injOn (high_layer_inj h hh),card_powerset,highRanks_card h hh]

theorem high_layer_no_three (h : ℕ) (hh : 2≤h) (T : Finset ℕ) (hT : T⊆highRanks (2*h)) :
    (3:V (2*h))∉swapLayer (2*h) 0 h (subsetSwitch T) := by
  intro hm
  obtain ⟨i,_,he⟩ := mem_image.mp hm
  have hj : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  cases he' : subsetSwitch T i.val
  · apply anchor_even_no_three h hh
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    simpa [swapDiff,swapLength,side,he',anchorDiff] using he
  · have hl := high_legal h hh T hT _ he'
    have hL := lower_bounds 0 (h:ℤ) i.val
    have hb := cutLength_bounds ((2*h:ℕ):ℤ) 0 h i.val (by omega) (by omega) (by omega)
      (by positivity) (by exact_mod_cast i.isLt) true
    have h3 : (3:ℤ)∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := by
      constructor
      · norm_num
      · push_cast
        omega
    have heq : cutLength ((2*h:ℕ):ℤ) 0 h true i.val=3 :=
      intLength_cast_inj hb h3 (by simpa [swapDiff,swapLength,side,he'] using he)
    have hlow : (i.val:ℤ)+1<((2*h:ℕ):ℤ) := hl.2.1
    simp [cutLength] at heq
    have hpos := mem_Icc.mp (hT (of_decide_eq_true he' : 0≤(i.val:ℤ) ∧ (i.val:ℤ).toNat∈T).2)
    omega

theorem highFamily_disjoint (h : ℕ) (hh : 2≤h) :
    Disjoint (highFamily h) (dependentChoiceFamily h) := by
  apply disjoint_left.mpr
  intro R hR hOld
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  exact high_layer_no_three h hh T (mem_powerset.mp hT) (old_even_three h hh _ hOld)

theorem highFamily_class1 (h q : ℕ) (hq : q.Prime) (hq7 : 7≤q) (hh : 2≤h)
    (hn : 4*(2*h)+1=3*q) :
    ∀ R∈highFamily h,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  apply swap_semiprime_class1 (2*h) q hq hq7 hn 0 h (subsetSwitch T) (by omega) (by omega) (by omega)
    _ (high_legal h hh T (mem_powerset.mp hT))
  unfold Closing
  left
  push_cast
  omega

#print axioms high_legal
#print axioms base_mem_iff
#print axioms high_layer_inj
#print axioms highRanks_card
#print axioms highFamily_card
#print axioms high_layer_no_three
#print axioms highFamily_disjoint
#print axioms highFamily_class1
end ConsecutiveAnchorFamily
