/- SPDX-License-Identifier: MIT -/
import OddEPGClosedWalk

namespace QuartetCore
open Set OddEPG

def coreLower (h j : ℤ) : ℤ := if j<h-4 then 2*j+6 else 2*j+7

def coreLength (h : ℤ) (b : Bool) (j : ℤ) : ℤ :=
  if j+1<2*h-2 then coreLower h j+(if b then 1 else 0)
  else if b then 2*h-2 else 1

def coreMiddle (h j : ℤ) : ℤ :=
  if j+1<2*h-2 then 8*h+1+j-coreLower h j else 2*h-2

def coreNext (h j : ℤ) : ℤ := if j+1=2*h-2 then 0 else j+1

theorem coreLower_bounds (h j : ℤ) : 2*j+6≤coreLower h j ∧ coreLower h j≤2*j+7 := by
  unfold coreLower
  split <;> omega

theorem coreLower_gap (h j l : ℤ) (_hjl : j<l) : coreLower h j+2*(l-j)≤coreLower h l := by
  unfold coreLower
  split <;> omega

theorem coreLength_bounds (h j : ℤ) (hh : 4≤h) (hj : 0≤j) (hjk : j<2*h-2) (b : Bool) :
    coreLength h b j∈Icc 1 (4*h) ∧ ¬coreLength h b j∈Icc 2 5 := by
  have hL := coreLower_bounds h j
  unfold coreLength
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,add_zero,mem_Icc] <;> omega

theorem coreLower_avoids (h j : ℤ) (_hh : 4≤h) (hj : 0≤j) :
    coreLower h j≠1 ∧ coreLower h j+1≠1 ∧
      coreLower h j≠2*h-2 ∧ coreLower h j+1≠2*h-2 := by
  unfold coreLower
  split <;> omega

theorem coreLength_inj (h j l : ℤ) (hh : 4≤h) (hj : 0≤j) (hjk : j<2*h-2)
    (hl : 0≤l) (hlk : l<2*h-2) (b c : Bool)
    (he : coreLength h b j=coreLength h c l) : b=c ∧ j=l := by
  have hJ := coreLower_avoids h j hh hj
  have hL := coreLower_avoids h l hh hl
  by_cases h1 : j+1<2*h-2 <;> by_cases h2 : l+1<2*h-2
  · have hEq : coreLower h j+(if b then 1 else 0)=coreLower h l+(if c then 1 else 0) := by
      simpa only [coreLength,if_pos h1,if_pos h2] using he
    have heq : j=l := by
      by_contra hne
      by_cases hlt : j<l
      · have hgap := coreLower_gap h j l hlt
        cases b <;> cases c <;> simp at hEq <;> omega
      · have hgap := coreLower_gap h l j (by omega)
        cases b <;> cases c <;> simp at hEq <;> omega
    subst l
    cases b <;> cases c <;> simp [coreLength,h1] at he ⊢
  · cases b <;> cases c <;> simp [coreLength,h1,h2] at he <;> omega
  · cases b <;> cases c <;> simp [coreLength,h1,h2] at he <;> omega
  · have heq : j=l := by omega
    subst l
    cases b <;> cases c <;> simp [coreLength,h1] at he ⊢ <;> omega

theorem coreLength_surj (h a : ℤ) (hh : 4≤h) (ha : a∈Icc 1 (4*h)) (ha' : ¬a∈Icc 2 5) :
    ∃ b j,0≤j ∧ j<2*h-2 ∧ coreLength h b j=a := by
  have ha0 := mem_Icc.mp ha
  rw [mem_Icc] at ha'
  by_cases hp : a=1
  · exact ⟨false,2*h-3,by omega,by omega,by simp [coreLength,hp,show ¬2*h-3+1<2*h-2 by omega]⟩
  by_cases hq : a=2*h-2
  · exact ⟨true,2*h-3,by omega,by omega,by simp [coreLength,hq,show ¬2*h-3+1<2*h-2 by omega]⟩
  -- The lower consecutive pair starts at six, and the upper interval starts at 2h-1.
  by_cases hmid : a<2*h-2
  · let j := (a-6)/2
    have hj : 0≤j ∧ j<h-4 ∧ j+1<2*h-2 := by dsimp [j]; omega
    have hL : coreLower h j=2*j+6 := by simp [coreLower,hj.2.1]
    by_cases he : a=2*j+6
    · exact ⟨false,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he]⟩
    · have he' : a=2*j+7 := by dsimp [j] at *; omega
      exact ⟨true,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he']; omega⟩
  · let j := (a-7)/2
    have hj : 0≤j ∧ h-4≤j ∧ j+1<2*h-2 := by dsimp [j]; omega
    have hL : coreLower h j=2*j+7 := by simp [coreLower,show ¬j<h-4 by omega]
    by_cases he : a=2*j+7
    · exact ⟨false,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he]⟩
    · have he' : a=2*j+8 := by dsimp [j] at *; omega
      exact ⟨true,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he']; omega⟩

theorem coreMiddle_regular_bounds (h j : ℤ) (hj : 0≤j) (hjk : j+1<2*h-2) :
    6*h-2≤coreMiddle h j ∧ coreMiddle h j<8*h+1 := by
  have hL := coreLower_bounds h j
  unfold coreMiddle
  rw [if_pos hjk]
  omega

theorem coreMiddle_inj (h j l : ℤ) (hh : 4≤h) (hj : 0≤j) (hjl : j<l) (hl : l<2*h-2) :
    coreMiddle h j≠coreMiddle h l := by
  by_cases hlt : l+1<2*h-2
  · have hg := coreLower_gap h j l hjl
    unfold coreMiddle
    rw [if_pos (by omega),if_pos hlt]
    omega
  · have h1 := coreMiddle_regular_bounds h j hj (by omega)
    have h2 : coreMiddle h l=2*h-2 := by simp [coreMiddle,hlt]
    omega

theorem coreLeft (h j : ℤ) (_hh : 4≤h) (hj : 0≤j) (hjk : j<2*h-2) :
    cyclicDist (2*h) j (coreMiddle h j)=coreLength h false j := by
  have hL := coreLower_bounds h j
  unfold coreMiddle coreLength
  by_cases hlt : j+1<2*h-2
  · rw [if_pos hlt,if_pos hlt]
    simp only [Bool.false_eq_true,if_false,add_zero,cyclicDist]
    rw [abs_of_nonneg (by omega),min_eq_right (by omega)]
    omega
  · rw [if_neg hlt,if_neg hlt]
    simp only [Bool.false_eq_true,if_false,cyclicDist]
    rw [abs_of_nonneg (by omega),min_eq_left (by omega)]
    omega

theorem coreRight (h j : ℤ) (hh : 4≤h) (hj : 0≤j) (hjk : j<2*h-2) :
    cyclicDist (2*h) (coreMiddle h j) (coreNext h j)=coreLength h true j := by
  have hL := coreLower_bounds h j
  unfold coreMiddle coreLength coreNext
  by_cases hlt : j+1<2*h-2
  · rw [if_pos hlt,if_pos hlt,if_neg (by omega)]
    simp only [if_true,cyclicDist]
    rw [abs_of_nonpos (by omega),min_eq_right (by omega)]
    omega
  · rw [if_neg hlt,if_neg hlt,if_pos (by omega)]
    simp only [if_true,cyclicDist]
    rw [abs_of_nonpos (by omega),min_eq_left (by omega)]
    omega

#print axioms coreLength_bounds
#print axioms coreLength_inj
#print axioms coreLength_surj
#print axioms coreMiddle_regular_bounds
#print axioms coreMiddle_inj
#print axioms coreLeft
#print axioms coreRight
end QuartetCore
