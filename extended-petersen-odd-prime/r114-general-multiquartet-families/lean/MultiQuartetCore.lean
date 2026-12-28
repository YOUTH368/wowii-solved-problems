/- SPDX-License-Identifier: MIT -/
import OddEPGClosedWalk

namespace MultiQuartetCore
open Set OddEPG

def coreLower (h m j : ℤ) : ℤ := if j<h-3*m-1 then 2*j+4*m+2 else 2*j+4*m+3

def coreLength (h m : ℤ) (b : Bool) (j : ℤ) : ℤ :=
  if j+1<2*h-2*m then coreLower h m j+(if b then 1 else 0)
  else if b then 2*h-2*m else 1

def coreMiddle (h m j : ℤ) : ℤ :=
  if j+1<2*h-2*m then 8*h+1+j-coreLower h m j else 2*h-2*m

def coreNext (h m j : ℤ) : ℤ := if j+1=2*h-2*m then 0 else j+1

theorem coreLower_bounds (h m j : ℤ) : 2*j+4*m+2≤coreLower h m j ∧ coreLower h m j≤2*j+4*m+3 := by
  unfold coreLower
  split <;> omega

theorem coreLower_gap (h m j l : ℤ) (_hjl : j<l) : coreLower h m j+2*(l-j)≤coreLower h m l := by
  unfold coreLower
  split <;> omega

theorem coreLength_bounds (h m j : ℤ) (hm : 1≤m) (hh : 3*m+1≤h) (hj : 0≤j) (hjk : j<2*h-2*m) (b : Bool) :
    coreLength h m b j∈Icc 1 (4*h) ∧ ¬coreLength h m b j∈Icc 2 (4*m+1) := by
  have hL := coreLower_bounds h m j
  unfold coreLength
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,add_zero,mem_Icc] <;> omega

theorem coreLower_avoids (h m j : ℤ) (hm : 1≤m) (_hh : 3*m+1≤h) (hj : 0≤j) :
    coreLower h m j≠1 ∧ coreLower h m j+1≠1 ∧
      coreLower h m j≠2*h-2*m ∧ coreLower h m j+1≠2*h-2*m := by
  unfold coreLower
  split <;> omega

theorem coreLength_inj (h m j l : ℤ) (hm : 1≤m) (hh : 3*m+1≤h) (hj : 0≤j) (hjk : j<2*h-2*m)
    (hl : 0≤l) (hlk : l<2*h-2*m) (b c : Bool)
    (he : coreLength h m b j=coreLength h m c l) : b=c ∧ j=l := by
  have hJ := coreLower_avoids h m j hm hh hj
  have hL := coreLower_avoids h m l hm hh hl
  by_cases h1 : j+1<2*h-2*m <;> by_cases h2 : l+1<2*h-2*m
  · have hEq : coreLower h m j+(if b then 1 else 0)=coreLower h m l+(if c then 1 else 0) := by
      simpa only [coreLength,if_pos h1,if_pos h2] using he
    have heq : j=l := by
      by_contra hne
      by_cases hlt : j<l
      · have hgap := coreLower_gap h m j l hlt
        cases b <;> cases c <;> simp at hEq <;> omega
      · have hgap := coreLower_gap h m l j (by omega)
        cases b <;> cases c <;> simp at hEq <;> omega
    subst l
    cases b <;> cases c <;> simp [coreLength,h1] at he ⊢
  · cases b <;> cases c <;> simp [coreLength,h1,h2] at he <;> omega
  · cases b <;> cases c <;> simp [coreLength,h1,h2] at he <;> omega
  · have heq : j=l := by omega
    subst l
    cases b <;> cases c <;> simp [coreLength,h1] at he ⊢ <;> omega

theorem coreLength_surj (h m a : ℤ) (hm : 1≤m) (hh : 3*m+1≤h) (ha : a∈Icc 1 (4*h)) (ha' : ¬a∈Icc 2 (4*m+1)) :
    ∃ b j,0≤j ∧ j<2*h-2*m ∧ coreLength h m b j=a := by
  have ha0 := mem_Icc.mp ha
  rw [mem_Icc] at ha'
  by_cases hp : a=1
  · exact ⟨false,2*h-2*m-1,by omega,by omega,by simp [coreLength,hp]⟩
  by_cases hq : a=2*h-2*m
  · exact ⟨true,2*h-2*m-1,by omega,by omega,by simp [coreLength,hq]⟩
  -- The lower consecutive pair starts at six, and the upper interval starts at 2h-1.
  by_cases hmid : a<2*h-2*m
  · let j := (a-4*m-2)/2
    have hj : 0≤j ∧ j<h-3*m-1 ∧ j+1<2*h-2*m := by dsimp [j]; omega
    have hL : coreLower h m j=2*j+4*m+2 := by simp [coreLower,hj.2.1]
    by_cases he : a=2*j+4*m+2
    · exact ⟨false,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he]⟩
    · have he' : a=2*j+4*m+3 := by dsimp [j] at *; omega
      exact ⟨true,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he']; omega⟩
  · let j := (a-4*m-3)/2
    have hj : 0≤j ∧ h-3*m-1≤j ∧ j+1<2*h-2*m := by dsimp [j]; omega
    have hL : coreLower h m j=2*j+4*m+3 := by simp [coreLower,show ¬j<h-3*m-1 by omega]
    by_cases he : a=2*j+4*m+3
    · exact ⟨false,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he]⟩
    · have he' : a=2*j+4*m+4 := by dsimp [j] at *; omega
      exact ⟨true,j,hj.1,by omega,by simp [coreLength,hj.2.2,hL,he']; omega⟩

theorem coreMiddle_regular_bounds (h m j : ℤ) (hm : 1≤m) (hj : 0≤j) (hjk : j+1<2*h-2*m) :
    6*h-2*m≤coreMiddle h m j ∧ coreMiddle h m j<8*h+1 := by
  have hL := coreLower_bounds h m j
  unfold coreMiddle
  rw [if_pos hjk]
  omega

theorem coreMiddle_inj (h m j l : ℤ) (hm : 1≤m) (hh : 3*m+1≤h) (hj : 0≤j) (hjl : j<l) (hl : l<2*h-2*m) :
    coreMiddle h m j≠coreMiddle h m l := by
  by_cases hlt : l+1<2*h-2*m
  · have hg := coreLower_gap h m j l hjl
    unfold coreMiddle
    rw [if_pos (by omega),if_pos hlt]
    omega
  · have h1 := coreMiddle_regular_bounds h m j hm hj (by omega)
    have h2 : coreMiddle h m l=2*h-2*m := by simp [coreMiddle,hlt]
    omega

theorem coreLeft (h m j : ℤ) (hm : 1≤m) (_hh : 3*m+1≤h) (hj : 0≤j) (hjk : j<2*h-2*m) :
    cyclicDist (2*h) j (coreMiddle h m j)=coreLength h m false j := by
  have hL := coreLower_bounds h m j
  unfold coreMiddle coreLength
  by_cases hlt : j+1<2*h-2*m
  · rw [if_pos hlt,if_pos hlt]
    simp only [Bool.false_eq_true,if_false,add_zero,cyclicDist]
    rw [abs_of_nonneg (by omega),min_eq_right (by omega)]
    omega
  · rw [if_neg hlt,if_neg hlt]
    simp only [Bool.false_eq_true,if_false,cyclicDist]
    rw [abs_of_nonneg (by omega),min_eq_left (by omega)]
    omega

theorem coreRight (h m j : ℤ) (hm : 1≤m) (hh : 3*m+1≤h) (hj : 0≤j) (hjk : j<2*h-2*m) :
    cyclicDist (2*h) (coreMiddle h m j) (coreNext h m j)=coreLength h m true j := by
  have hL := coreLower_bounds h m j
  unfold coreMiddle coreLength coreNext
  by_cases hlt : j+1<2*h-2*m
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
end MultiQuartetCore
