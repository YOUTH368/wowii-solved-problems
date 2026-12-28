/- SPDX-License-Identifier: MIT -/
import ConsecutiveAnchorArithmetic

namespace ConsecutiveAnchorSwaps
open Set OddEPG ConsecutiveAnchorArithmetic

def Legal (k r s : ℤ) (sw : ℤ→Bool) : Prop :=
  ∀ j,sw j=true → 0≤j ∧ j+1<k ∧ k≤j+lower r s j+1 ∧
    j+lower r s j+1≠cutMiddle k r s (k-1)

def side (sw : ℤ→Bool) (j : ℤ) (b : Bool) : Bool :=
  if sw j then !b else b

def swapLength (k r s : ℤ) (sw : ℤ→Bool) (b : Bool) (j : ℤ) : ℤ :=
  cutLength k r s (side sw j b) j

def swapMiddle (k r s : ℤ) (sw : ℤ→Bool) (j : ℤ) : ℤ :=
  if sw j then j+lower r s j+1 else cutMiddle k r s j

def swapLabel (k r s : ℤ) (sw : ℤ→Bool) (t : ℤ) : ℤ :=
  if t%2=0 then t/2 else swapMiddle k r s sw (t/2)

theorem side_invol (sw : ℤ→Bool) (j : ℤ) : Function.Involutive (side sw j) := by
  intro b
  cases h : sw j <;> cases b <;> simp [side,h]

theorem swapLength_bounds (k r s j : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (hj : 0≤j) (hjk : j<k) (b : Bool) :
    swapLength k r s sw b j∈Icc 1 (2*k) :=
  cutLength_bounds k r s j hr hrs hs hj hjk (side sw j b)

theorem swapLength_inj (k r s j l : ℤ) (sw : ℤ→Bool) (hrs : r<s)
    (hj : 0≤j) (hjk : j<k) (hl : 0≤l) (hlk : l<k) (b c : Bool)
    (he : swapLength k r s sw b j=swapLength k r s sw c l) : b=c ∧ j=l := by
  obtain ⟨hs,heq⟩ := cutLength_inj k r s j l hrs hj hjk hl hlk _ _ he
  subst l
  exact ⟨(side_invol sw j).injective hs,rfl⟩

theorem swapLength_surj (k r s a : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (ha : a∈Icc 1 (2*k)) :
    ∃ b j,0≤j ∧ j<k ∧ swapLength k r s sw b j=a := by
  obtain ⟨b,j,hj,hjk,he⟩ := cutLength_surj k r s a hr hrs hs ha
  refine ⟨side sw j b,j,hj,hjk,?_⟩
  unfold swapLength
  rwa [side_invol sw j b]

theorem swapMiddle_bounds (k r s j : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (hk : 2≤k) (hc : Closing k r s) (hlegal : Legal k r s sw)
    (hj : 0≤j) (hjk : j<k) :
    k≤swapMiddle k r s sw j ∧ swapMiddle k r s sw j<4*k+1 := by
  unfold swapMiddle
  cases he : sw j
  · simp only [Bool.false_eq_true,if_false]
    by_cases h : j+1<k
    · have h1 := cutMiddle_regular_bounds k r s j hj h
      omega
    · rw [show j=k-1 by omega]
      have h1 := cutMiddle_close_bounds k r s hr hrs hs hk hc
      omega
  · simp only [if_true]
    have h1 := hlegal j he
    have h2 := lower_bounds r s j
    omega

theorem swapMiddle_inj (k r s j l : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (hk : 2≤k) (hc : Closing k r s) (hlegal : Legal k r s sw)
    (hj : 0≤j) (hjl : j<l) (hl : l<k) :
    swapMiddle k r s sw j≠swapMiddle k r s sw l := by
  unfold swapMiddle
  cases he : sw j <;> cases hf : sw l
  · simp only [Bool.false_eq_true,if_false]
    exact cutMiddle_inj k r s j l hr hrs hs hk hc hj hjl hl
  · simp only [Bool.false_eq_true,if_false,if_true]
    have h1 := hlegal l hf
    have h2 := cutMiddle_regular_bounds k r s j hj (by omega)
    have h3 := lower_bounds r s l
    omega
  · simp only [Bool.false_eq_true,if_false,if_true]
    have h1 := hlegal j he
    have h2 := lower_bounds r s j
    by_cases h : l+1<k
    · have h3 := cutMiddle_regular_bounds k r s l (by omega) h
      omega
    · rw [show l=k-1 by omega]
      exact h1.2.2.2
  · simp only [if_true]
    have hgap := lower_gap r s j l hjl
    omega

theorem swapLabel_bounds (k r s t : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (hk : 2≤k) (hc : Closing k r s) (hlegal : Legal k r s sw)
    (ht : 0≤t) (htk : t<2*k) :
    0≤swapLabel k r s sw t ∧ swapLabel k r s sw t<4*k+1 := by
  unfold swapLabel
  split
  · omega
  · have h := swapMiddle_bounds k r s (t/2) sw hr hrs hs hk hc hlegal (by omega) (by omega)
    omega

theorem swapLabel_inj (k r s t u : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (hk : 2≤k) (hc : Closing k r s) (hlegal : Legal k r s sw)
    (ht : 0≤t) (htu : t<u) (hu : u<2*k) :
    swapLabel k r s sw t≠swapLabel k r s sw u := by
  have bound (v : ℤ) (hv : 0≤v) (hvk : v<k) : k≤swapMiddle k r s sw v :=
    (swapMiddle_bounds k r s v sw hr hrs hs hk hc hlegal hv hvk).1
  unfold swapLabel
  by_cases ht2 : t%2=0 <;> by_cases hu2 : u%2=0
  · rw [if_pos ht2,if_pos hu2]
    omega
  · rw [if_pos ht2,if_neg hu2]
    have := bound (u/2) (by omega) (by omega)
    omega
  · rw [if_neg ht2,if_pos hu2]
    have := bound (t/2) (by omega) (by omega)
    omega
  · rw [if_neg ht2,if_neg hu2]
    exact swapMiddle_inj k r s _ _ sw hr hrs hs hk hc hlegal (by omega) (by omega) (by omega)

theorem swapLabel_even (k r s j : ℤ) (sw : ℤ→Bool) :
    swapLabel k r s sw (2*j)=j := by simp [swapLabel]
theorem swapLabel_odd (k r s j : ℤ) (sw : ℤ→Bool) :
    swapLabel k r s sw (2*j+1)=swapMiddle k r s sw j := by
  unfold swapLabel
  rw [if_neg (by omega),show (2*j+1)/2=j by omega]

theorem swapLeft (k r s j : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (hk : 2≤k) (hc : Closing k r s) (hlegal : Legal k r s sw)
    (hj : 0≤j) (hjk : j<k) :
    cyclicDist k (swapLabel k r s sw (2*j)) (swapLabel k r s sw (2*j+1)) =
      swapLength k r s sw false j := by
  cases he : sw j
  · rw [swapLabel_even,swapLabel_odd]
    simp only [swapMiddle,swapLength,side,he,Bool.false_eq_true,if_false]
    simpa only [label_even,label_odd] using cutLeft k r s j hr hrs hs hk hc hj hjk
  · rw [swapLabel_even,swapLabel_odd]
    have h := hlegal j he
    have hl := lower_bounds r s j
    simp only [swapMiddle,swapLength,side,he,if_true,Bool.not_false,cutLength,if_pos h.2.1,cyclicDist]
    rw [abs_of_nonneg (by omega),min_eq_left (by omega)]
    omega

theorem close_swapLabel (k r s j : ℤ) (sw : ℤ→Bool) :
    closeLabel k (swapLabel k r s sw) (2*j+2) =
      closeLabel k (cutLabel k r s) (2*j+2) := by
  unfold closeLabel
  rw [show 2*j+2=2*(j+1) by ring,show (0:ℤ)=2*0 by norm_num]
  simp only [swapLabel_even,label_even]

theorem swapRight (k r s j : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s)
    (hs : s≤k) (hk : 2≤k) (hc : Closing k r s) (hlegal : Legal k r s sw)
    (hj : 0≤j) (hjk : j<k) :
    cyclicDist k (swapLabel k r s sw (2*j+1)) (closeLabel k (swapLabel k r s sw) (2*j+2)) =
      swapLength k r s sw true j := by
  rw [close_swapLabel,swapLabel_odd]
  cases he : sw j
  · simp only [swapMiddle,swapLength,side,he,Bool.false_eq_true,if_false]
    simpa only [label_odd] using cutRight k r s j hr hrs hs hk hc hj hjk
  · have h := hlegal j he
    have hl := lower_bounds r s j
    unfold closeLabel
    rw [if_neg (show 2*j+2≠2*k by omega),show 2*j+2=2*(j+1) by ring,label_even]
    simp only [swapMiddle,swapLength,side,he,if_true,Bool.not_true,cutLength,if_pos h.2.1,
      Bool.false_eq_true,if_false,add_zero,cyclicDist]
    rw [abs_of_nonpos (by omega),min_eq_left (by omega)]
    omega

#print axioms swapLength_inj
#print axioms swapLength_surj
#print axioms swapMiddle_bounds
#print axioms swapMiddle_inj
#print axioms swapLabel_bounds
#print axioms swapLabel_inj
#print axioms swapLeft
#print axioms swapRight
end ConsecutiveAnchorSwaps
