/- SPDX-License-Identifier: MIT -/
import OddEPGFullLabels
set_option warningAsError true
namespace OddEPG

def StepRep (n x y s : ℤ) : Prop := y-x=s ∨ y-x=s+n ∨ y-x=s-n

theorem ordinary_steps (k i j : ℤ) (sw : ℤ → Bool) :
    StepRep (4*k+1) (j-1) (ordinaryMiddle k sw i j)
      (if sw i then 2*i else -(2*i-1)) ∧
    StepRep (4*k+1) (ordinaryMiddle k sw i j) j
      (if sw i then -(2*i-1) else 2*i) := by
  unfold StepRep ordinaryMiddle
  by_cases h : sw i=true
  · simp only [h,if_true]
    exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
  · have hf : sw i=false := by cases hs : sw i <;> simp_all
    simp only [hf,Bool.false_eq_true,if_false]
    exact ⟨Or.inr (Or.inl (by omega)),Or.inr (Or.inr (by omega))⟩

theorem caseA_index_exact {k r i : ℤ} (_hk : 3  ≤  k) (hr : 4*r=3*(k+1)) :
    (∃ j, 1  ≤  j ∧ j < k ∧ aIndex r j=i) ↔ (1  ≤  i ∧ i  ≤  k ∧ i≠r) := by
  constructor
  · rintro ⟨j,hj,hk',he⟩
    unfold aIndex at he
    split at he <;> omega
  · rintro ⟨hi,hi',hne⟩
    by_cases h : i < r
    · refine ⟨i,hi,by omega,?_⟩
      simp [aIndex,h]
    · refine ⟨i-1,by omega,by omega,?_⟩
      unfold aIndex
      split <;> omega

theorem caseB_index_exact {k r i : ℤ} (_hk : 5  ≤  k) (hr : 4*r=3*k+1) :
    (∃ j, 1  ≤  j ∧ j  ≤  k-2 ∧ bIndex r j=i) ↔ (2  ≤  i ∧ i  ≤  k ∧ i≠r) := by
  constructor
  · rintro ⟨j,hj,hk',he⟩
    unfold bIndex at he
    split at he <;> omega
  · rintro ⟨hi,hi',hne⟩
    by_cases h : i < r
    · refine ⟨i-1,by omega,by omega,?_⟩
      unfold bIndex
      split <;> omega
    · refine ⟨i-2,by omega,by omega,?_⟩
      unfold bIndex
      split <;> omega

theorem caseA_ordinary_label_steps {k r j : ℤ} (sw : ℤ → Bool)
    (_hj : 1  ≤  j) (hu : j < k) :
    aLabel k r sw (2*j-2)=j-1 ∧
    aLabel k r sw (2*j-1)=aMiddle k r sw j ∧
    aLabel k r sw (2*j)=j := by
  unfold aLabel
  rw [if_neg (show 2*j-2≠2*k-1 by omega),if_pos (show (2*j-2)%2=0 by omega)]
  rw [if_neg (show 2*j-1≠2*k-1 by omega),if_neg (show (2*j-1)%2≠0 by omega)]
  rw [if_neg (show 2*j≠2*k-1 by omega),if_pos (show (2*j)%2=0 by omega)]
  rw [show (2*j-1+1)/2=j by omega]
  exact ⟨by omega,rfl,by omega⟩

theorem caseB_ordinary_label_steps {k r j : ℤ} (sw : ℤ → Bool)
    (_hj : 1  ≤  j) (hu : j  ≤  k-2) :
    bLabel k r sw (2*j-2)=j-1 ∧
    bLabel k r sw (2*j-1)=bMiddle k r sw j ∧
    bLabel k r sw (2*j)=j := by
  rw [bLabel_ordinary sw (show 2*j-2 ≤ 2*k-4 by omega),
      bLabel_ordinary sw (show 2*j-1 ≤ 2*k-4 by omega),
      bLabel_ordinary sw (show 2*j ≤ 2*k-4 by omega)]
  rw [if_pos (show (2*j-2)%2=0 by omega),if_neg (show (2*j-1)%2≠0 by omega),
      if_pos (show (2*j)%2=0 by omega)]
  rw [show (2*j-1+1)/2=j by omega]
  exact ⟨by omega,rfl,by omega⟩

theorem caseA_ordinary_length_pairs {k r j : ℤ} (sw : ℤ → Bool)
    (hj : 1  ≤  j) (hu : j < k) :
    let i := aIndex r j
    StepRep (4*k+1) (aLabel k r sw (2*j-2)) (aLabel k r sw (2*j-1))
      (if sw i then 2*i else -(2*i-1)) ∧
    StepRep (4*k+1) (aLabel k r sw (2*j-1)) (aLabel k r sw (2*j))
      (if sw i then -(2*i-1) else 2*i) := by
  obtain ⟨h₁,h₂,h₃⟩ := caseA_ordinary_label_steps sw hj hu
  rw [h₁,h₂,h₃]
  exact ordinary_steps k (aIndex r j) j sw

theorem caseB_ordinary_length_pairs {k r j : ℤ} (sw : ℤ → Bool)
    (hj : 1  ≤  j) (hu : j  ≤  k-2) :
    let i := bIndex r j
    StepRep (4*k+1) (bLabel k r sw (2*j-2)) (bLabel k r sw (2*j-1))
      (if sw i then 2*i else -(2*i-1)) ∧
    StepRep (4*k+1) (bLabel k r sw (2*j-1)) (bLabel k r sw (2*j))
      (if sw i then -(2*i-1) else 2*i) := by
  obtain ⟨h₁,h₂,h₃⟩ := caseB_ordinary_label_steps sw hj hu
  rw [h₁,h₂,h₃]
  exact ordinary_steps k (bIndex r j) j sw

theorem caseA_special_length_pairs {k r : ℤ} (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hr : 4*r=3*(k+1)) :
    StepRep (4*k+1) (aLabel k r sw (2*k-2)) (aLabel k r sw (2*k-1)) (2*r-1) ∧
    StepRep (4*k+1) (aLabel k r sw (2*k-1)) (aLabel k r sw 0) (2*r) := by
  have h₁ := (caseA_ordinary_label_steps (k:=k) (r:=r) (j:=k-1) sw (by omega) (by omega)).2.2
  have h₀ := (caseA_ordinary_label_steps (k:=k) (r:=r) (j:=1) sw (by omega) (by omega)).1
  rw [show 2*k-2=2*(k-1) by omega,h₁]
  change StepRep (4*k+1) (k-1) (aLabel k r sw (2*k-1)) (2*r-1) ∧ _
  simp only [aLabel,if_neg (show (0:ℤ)≠2*k-1 by omega),Int.zero_emod,
    if_true]
  exact ⟨Or.inl (by omega),Or.inr (Or.inr (by omega))⟩

theorem caseB_special_length_pairs {k r : ℤ} (sw : ℤ → Bool)
    (hk : 5 ≤ k) (hr : 4*r=3*k+1) :
    StepRep (4*k+1) (bLabel k r sw (2*k-4)) (bLabel k r sw (2*k-3)) 1 ∧
    StepRep (4*k+1) (bLabel k r sw (2*k-3)) (bLabel k r sw (2*k-2)) 2 ∧
    StepRep (4*k+1) (bLabel k r sw (2*k-2)) (bLabel k r sw (2*k-1)) (2*r-1) ∧
    StepRep (4*k+1) (bLabel k r sw (2*k-1)) (bLabel k r sw 0) (2*r) := by
  have h₁ := (caseB_ordinary_label_steps (k:=k) (r:=r) (j:=k-2) sw (by omega) (by omega)).2.2
  rw [show 2*k-4=2*(k-2) by omega,h₁,bLabel_special1,bLabel_special2,bLabel_special3]
  rw [bLabel_ordinary sw (show (0:ℤ) ≤ 2*k-4 by omega)]
  norm_num
  exact ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inr (Or.inr (by omega))⟩

/-- Signed representative steps give exactly the cyclic undirected length. -/
theorem stepRep_length {n x y s : ℤ} (_hn : 0 < n) (hx : 0 ≤ x ∧ x < n)
    (hy : 0 ≤ y ∧ y < n) (hs : 2*|s| < n) (h : StepRep n x y s) :
    min |y-x| (n-|y-x|) = |s| := by
  rcases h with h|h|h
  · rw [h]
    rw [min_eq_left (by omega)]
  · have hn' : s < 0 := by omega
    have hp : 0 ≤ s+n := by
      rw [abs_of_nonpos hn'.le] at hs
      omega
    rw [h,abs_of_nonneg hp,abs_of_nonpos hn'.le]
    rw [min_eq_right (by
      rw [abs_of_nonpos hn'.le] at hs
      omega)]
    omega
  · have hp : 0 < s := by omega
    have hn' : s-n ≤ 0 := by
      rw [abs_of_nonneg hp.le] at hs
      omega
    rw [h,abs_of_nonpos hn',abs_of_nonneg hp.le]
    rw [min_eq_right (by
      rw [abs_of_nonneg hp.le] at hs
      omega)]
    omega


#print axioms caseA_index_exact
#print axioms caseB_index_exact
#print axioms caseA_ordinary_length_pairs
#print axioms caseB_ordinary_length_pairs
#print axioms caseA_special_length_pairs
#print axioms caseB_special_length_pairs
#print axioms stepRep_length
end OddEPG
