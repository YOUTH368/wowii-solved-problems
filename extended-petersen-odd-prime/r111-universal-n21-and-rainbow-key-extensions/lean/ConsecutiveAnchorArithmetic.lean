/- SPDX-License-Identifier: MIT -/
import OddEPGClosedWalk

namespace ConsecutiveAnchorArithmetic
open Set OddEPG

/-- Removing odd length 2r+1 and even length 2s leaves consecutive
pairs, listed by their lower endpoint. -/
def lower (r s j : ℤ) : ℤ :=
  if j<r then 2*j+1 else if j<s-1 then 2*j+2 else 2*j+3

def cutLength (k r s : ℤ) (b : Bool) (j : ℤ) : ℤ :=
  if j+1<k then lower r s j+(if b then 1 else 0)
  else if b then 2*s else 2*r+1

def cutMiddle (k r s j : ℤ) : ℤ :=
  if j+1<k then 4*k+1+j-lower r s j
  else if 2*s-(2*r+1)=k-1 then 2*s else 4*k+1-2*s

def cutLabel (k r s t : ℤ) : ℤ :=
  if t%2=0 then t/2 else cutMiddle k r s (t/2)

def Closing (k r s : ℤ) : Prop :=
  2*s-(2*r+1)=k-1 ∨ 2*r+1+2*s=3*k+2

theorem lower_bounds (r s j : ℤ) : 2*j+1≤lower r s j ∧ lower r s j≤2*j+3 := by
  unfold lower
  split <;> omega

theorem lower_gap (r s j l : ℤ) (h : j<l) : lower r s j+2*(l-j)≤lower r s l := by
  unfold lower
  repeat' first | split | omega

theorem lower_avoids_cut (r s j : ℤ) (_hrs : r<s) :
    lower r s j≠2*r+1 ∧ lower r s j+1≠2*r+1 ∧
      lower r s j≠2*s ∧ lower r s j+1≠2*s := by
  unfold lower
  repeat' first | split | omega

theorem cutLength_bounds (k r s j : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hj : 0≤j) (hjk : j<k) (b : Bool) :
    cutLength k r s b j ∈ Icc 1 (2*k) := by
  have hb := lower_bounds r s j
  unfold cutLength
  rw [mem_Icc]
  cases b <;> simp <;> split <;> omega

theorem cutLength_inj (k r s j l : ℤ) (hrs : r<s)
    (_hj : 0≤j) (hjk : j<k) (hl : 0≤l) (hlk : l<k) (b c : Bool)
    (he : cutLength k r s b j=cutLength k r s c l) : b=c ∧ j=l := by
  have hJ := lower_avoids_cut r s j hrs
  have hL := lower_avoids_cut r s l hrs
  by_cases h1 : j+1<k <;> by_cases h2 : l+1<k
  · have hEq : lower r s j+(if b then 1 else 0)=lower r s l+(if c then 1 else 0) := by
      simpa only [cutLength,if_pos h1,if_pos h2] using he
    have heq : j=l := by
      by_contra hne
      by_cases h : j<l
      · have hgap := lower_gap r s j l h
        cases b <;> cases c <;> simp at hEq <;> omega
      · have hgap := lower_gap r s l j (by omega)
        cases b <;> cases c <;> simp at hEq <;> omega
    subst l
    cases b <;> cases c <;> simp [cutLength,h1] at he ⊢
  · cases b <;> cases c <;> simp [cutLength,h1,h2] at he <;> omega
  · cases b <;> cases c <;> simp [cutLength,h1,h2] at he <;> omega
  · have heq : j=l := by omega
    subst l
    cases b <;> cases c <;> simp [cutLength,h1] at he ⊢ <;> omega


theorem cutLength_surj (k r s a : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (ha : a∈Icc 1 (2*k)) :
    ∃ b j,0≤j ∧ j<k ∧ cutLength k r s b j=a := by
  have h := mem_Icc.mp ha
  by_cases hp : a=2*r+1
  · exact ⟨false,k-1,by omega,by omega,by simp [cutLength,hp]⟩
  by_cases hq : a=2*s
  · exact ⟨true,k-1,by omega,by omega,by simp [cutLength,hq]⟩
  by_cases hlow : a<2*r+1
  · let j := (a-1)/2
    have hj : 0≤j ∧ j<r ∧ j+1<k := by dsimp [j]; omega
    have hL : lower r s j=2*j+1 := by simp [lower,hj.2.1]
    by_cases he : a=2*j+1
    · exact ⟨false,j,hj.1,by omega,by simp [cutLength,hj.2.2,hL,he]⟩
    · have he' : a=2*j+2 := by dsimp [j] at *; omega
      exact ⟨true,j,hj.1,by omega,by simp [cutLength,hj.2.2,hL,he']; omega⟩
  by_cases hmid : a<2*s
  · let j := (a-2)/2
    have hj : 0≤j ∧ r≤j ∧ j<s-1 ∧ j+1<k := by dsimp [j]; omega
    have hL : lower r s j=2*j+2 := by simp [lower,show ¬j<r by omega,hj.2.2.1]
    by_cases he : a=2*j+2
    · exact ⟨false,j,hj.1,by omega,by simp [cutLength,hj.2.2.2,hL,he]⟩
    · have he' : a=2*j+3 := by dsimp [j] at *; omega
      exact ⟨true,j,hj.1,by omega,by simp [cutLength,hj.2.2.2,hL,he']; omega⟩
  · let j := (a-3)/2
    have hj : 0≤j ∧ r≤j ∧ s-1≤j ∧ j+1<k := by dsimp [j]; omega
    have hL : lower r s j=2*j+3 := by simp [lower,show ¬j<r by omega,show ¬j<s-1 by omega]
    by_cases he : a=2*j+3
    · exact ⟨false,j,hj.1,by omega,by simp [cutLength,hj.2.2.2,hL,he]⟩
    · have he' : a=2*j+4 := by dsimp [j] at *; omega
      exact ⟨true,j,hj.1,by omega,by simp [cutLength,hj.2.2.2,hL,he']; omega⟩

theorem cutMiddle_regular_bounds (k r s j : ℤ) (hj : 0≤j) (hjk : j+1<k) :
    3*k≤cutMiddle k r s j ∧ cutMiddle k r s j<4*k+1 := by
  have h := lower_bounds r s j
  unfold cutMiddle
  rw [if_pos hjk]
  omega

theorem cutMiddle_close_bounds (k r s : ℤ) (_hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (hc : Closing k r s) :
    k≤cutMiddle k r s (k-1) ∧ cutMiddle k r s (k-1)<3*k := by
  unfold cutMiddle Closing at *
  rw [if_neg (by omega)]
  split <;> omega

theorem cutMiddle_inj (k r s j l : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (hc : Closing k r s) (hj : 0≤j) (hjl : j<l) (hl : l<k) :
    cutMiddle k r s j≠cutMiddle k r s l := by
  by_cases h : l+1<k
  · have hgap := lower_gap r s j l hjl
    unfold cutMiddle
    rw [if_pos (by omega),if_pos h]
    omega
  · have h1 := cutMiddle_regular_bounds k r s j hj (by omega)
    have h2 := cutMiddle_close_bounds k r s hr hrs hs hk hc
    have he : l=k-1 := by omega
    rw [he]
    omega

theorem cutLabel_bounds (k r s t : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (hc : Closing k r s) (ht : 0≤t) (htk : t<2*k) :
    0≤cutLabel k r s t ∧ cutLabel k r s t<4*k+1 := by
  unfold cutLabel
  split
  · omega
  · by_cases h : t/2+1<k
    · have h1 := cutMiddle_regular_bounds k r s (t/2) (by omega) h
      omega
    · have h1 := cutMiddle_close_bounds k r s hr hrs hs hk hc
      rw [show t/2=k-1 by omega]
      omega

theorem cutLabel_inj (k r s t u : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (hc : Closing k r s) (ht : 0≤t) (htu : t<u) (hu : u<2*k) :
    cutLabel k r s t≠cutLabel k r s u := by
  have bound (v : ℤ) (hv : 0≤v) (hvk : v<k) : k≤cutMiddle k r s v := by
    by_cases h : v+1<k
    · have h1 := cutMiddle_regular_bounds k r s v hv h
      omega
    · rw [show v=k-1 by omega]
      exact (cutMiddle_close_bounds k r s hr hrs hs hk hc).1
  unfold cutLabel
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
    exact cutMiddle_inj k r s _ _ hr hrs hs hk hc (by omega) (by omega) (by omega)

theorem label_even (k r s j : ℤ) : cutLabel k r s (2*j)=j := by simp [cutLabel]
theorem label_odd (k r s j : ℤ) : cutLabel k r s (2*j+1)=cutMiddle k r s j := by
  unfold cutLabel
  rw [if_neg (by omega), show (2*j+1)/2=j by omega]

theorem cutLeft (k r s j : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (hc : Closing k r s) (_hj : 0≤j) (hjk : j<k) :
    cyclicDist k (cutLabel k r s (2*j)) (cutLabel k r s (2*j+1)) = cutLength k r s false j := by
  rw [label_even,label_odd]
  have hl := lower_bounds r s j
  unfold cutMiddle cutLength
  by_cases h : j+1<k
  · rw [if_pos h,if_pos h]
    simp only [Bool.false_eq_true,if_false,add_zero,cyclicDist]
    rw [abs_of_nonneg (by omega),min_eq_right (by omega)]
    omega
  · rw [if_neg h,if_neg h]
    simp only [Bool.false_eq_true,if_false,cyclicDist]
    unfold Closing at hc
    by_cases hc' : 2*s-(2*r+1)=k-1
    · rw [if_pos hc',abs_of_nonneg (by omega),min_eq_left (by omega)]
      omega
    · rw [if_neg hc',abs_of_nonneg (by omega),min_eq_left (by omega)]
      omega

theorem cutRight (k r s j : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (_hc : Closing k r s) (_hj : 0≤j) (hjk : j<k) :
    cyclicDist k (cutLabel k r s (2*j+1)) (closeLabel k (cutLabel k r s) (2*j+2)) = cutLength k r s true j := by
  rw [label_odd]
  unfold closeLabel
  have hl := lower_bounds r s j
  unfold cutMiddle cutLength
  by_cases h : j+1<k
  · rw [if_neg (show 2*j+2≠2*k by omega),if_pos h,if_pos h,show 2*j+2=2*(j+1) by ring,label_even]
    simp only [if_true,cyclicDist]
    rw [abs_of_nonpos (by omega),min_eq_right (by omega)]
    omega
  · rw [if_pos (show 2*j+2=2*k by omega),if_neg h,if_neg h,show (0:ℤ)=2*0 by norm_num,label_even]
    simp only [if_true,cyclicDist]
    by_cases hc' : 2*s-(2*r+1)=k-1
    · rw [if_pos hc',abs_of_nonpos (by omega),min_eq_left (by omega)]
      omega
    · rw [if_neg hc',abs_of_nonpos (by omega),min_eq_right (by omega)]
      omega

#print axioms cutLength_bounds
#print axioms cutLength_inj
#print axioms cutLength_surj
#print axioms cutLabel_bounds
#print axioms cutLabel_inj
#print axioms cutLeft
#print axioms cutRight
end ConsecutiveAnchorArithmetic
