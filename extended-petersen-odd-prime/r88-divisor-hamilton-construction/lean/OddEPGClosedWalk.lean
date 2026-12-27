/- SPDX-License-Identifier: MIT -/
import OddEPGStepArithmetic
set_option warningAsError true
namespace OddEPG
open Set

def cyclicDist (k x y : ℤ) : ℤ := min |y-x| (4*k+1-|y-x|)
def leftLength (sw : ℤ → Bool) (i : ℤ) : ℤ := if sw i then 2*i else 2*i-1
def rightLength (sw : ℤ → Bool) (i : ℤ) : ℤ := if sw i then 2*i-1 else 2*i
def aPairIndex (k r j : ℤ) : ℤ := if j=k then r else aIndex r j
def bPairIndex (k r j : ℤ) : ℤ := if j=k-1 then 1 else if j=k then r else bIndex r j

def closeLabel (k : ℤ) (f : ℤ → ℤ) (q : ℤ) : ℤ := if q=2*k then f 0 else f q

theorem left_right_lengths_int {k i : ℤ} (sw : ℤ → Bool)
    (hi : i ∈ Icc (1:ℤ) k) :
    leftLength sw i ∈ Icc 1 (2*k) ∧ rightLength sw i ∈ Icc 1 (2*k) ∧
    leftLength sw i ≠ rightLength sw i := by
  rcases hi with ⟨hi0,hi1⟩
  unfold leftLength rightLength
  cases sw i <;> simp only [Bool.false_eq_true,if_false,if_true,mem_Icc] <;> omega

theorem aPairIndex_maps {k r : ℤ} (hk : 3   ≤   k) (hr : 4*r=3*(k+1)) :
    MapsTo (aPairIndex k r) (Icc 1 k) (Icc 1 k) := by
  intro j hj
  have hj0 := hj.1
  have hj1 := hj.2
  unfold aPairIndex
  split
  · exact ⟨by omega,by omega⟩
  · exact (caseA_index_exact (i:=aIndex r j) hk hr).mp
      ⟨j,hj0,by omega,rfl⟩ |>.imp_right (fun h => h.1)

theorem bPairIndex_maps {k r : ℤ} (hk : 5   ≤   k) (hr : 4*r=3*k+1) :
    MapsTo (bPairIndex k r) (Icc 1 k) (Icc 1 k) := by
  intro j hj
  have hj0 := hj.1
  have hj1 := hj.2
  unfold bPairIndex
  split
  · exact ⟨by omega,by omega⟩
  · split
    · exact ⟨by omega,by omega⟩
    · have h := (caseB_index_exact (i:=bIndex r j) hk hr).mp ⟨j,hj0,by omega,rfl⟩
      exact ⟨by omega,h.2.1⟩

theorem aPairIndex_inj {k r : ℤ} (hk : 3   ≤   k) (hr : 4*r=3*(k+1)) :
    InjOn (aPairIndex k r) (Icc 1 k) := by
  intro j hj j' hj' he
  rcases hj with ⟨hj0,hj1⟩
  rcases hj' with ⟨hj0',hj1'⟩
  unfold aPairIndex at he
  by_cases h : j=k <;> by_cases h' : j'=k
  · omega
  · rw [if_pos h,if_neg h'] at he
    have hh := (caseA_index_exact (i:=aIndex r j') hk hr).mp ⟨j',hj0',by omega,rfl⟩
    exact False.elim (hh.2.2 he.symm)
  · rw [if_neg h,if_pos h'] at he
    have hh := (caseA_index_exact (i:=aIndex r j) hk hr).mp ⟨j,hj0,by omega,rfl⟩
    exact False.elim (hh.2.2 he)
  · rw [if_neg h,if_neg h'] at he
    rcases lt_trichotomy j j' with hlt|hEq|hlt
    · have hh := aIndex_gap r j j' hlt
      omega
    · exact hEq
    · have hh := aIndex_gap r j' j hlt
      omega

theorem bPairIndex_inj {k r : ℤ} (hk : 5   ≤   k) (hr : 4*r=3*k+1) :
    InjOn (bPairIndex k r) (Icc 1 k) := by
  intro j hj j' hj' he
  rcases hj with ⟨hj0,hj1⟩
  rcases hj' with ⟨hj0',hj1'⟩
  unfold bPairIndex at he
  by_cases h : j=k-1 <;> by_cases h' : j'=k-1
  · omega
  · rw [if_pos h,if_neg h'] at he
    by_cases t : j'=k
    · rw [if_pos t] at he
      omega
    · rw [if_neg t] at he
      have hh := (caseB_index_exact (i:=bIndex r j') hk hr).mp ⟨j',hj0',by omega,rfl⟩
      omega
  · rw [if_neg h,if_pos h'] at he
    by_cases t : j=k
    · rw [if_pos t] at he
      omega
    · rw [if_neg t] at he
      have hh := (caseB_index_exact (i:=bIndex r j) hk hr).mp ⟨j,hj0,by omega,rfl⟩
      omega
  · rw [if_neg h,if_neg h'] at he
    by_cases t : j=k <;> by_cases t' : j'=k
    · omega
    · rw [if_pos t,if_neg t'] at he
      have hh := (caseB_index_exact (i:=bIndex r j') hk hr).mp ⟨j',hj0',by omega,rfl⟩
      exact False.elim (hh.2.2 he.symm)
    · rw [if_neg t,if_pos t'] at he
      have hh := (caseB_index_exact (i:=bIndex r j) hk hr).mp ⟨j,hj0,by omega,rfl⟩
      exact False.elim (hh.2.2 he)
    · rw [if_neg t,if_neg t'] at he
      rcases lt_trichotomy j j' with hlt|hEq|hlt
      · have hh := bIndex_gap r j j' hlt
        omega
      · exact hEq
      · have hh := bIndex_gap r j' j hlt
        omega

theorem aPairIndex_surj {k r : ℤ} (hk : 3   ≤   k) (hr : 4*r=3*(k+1)) :
    SurjOn (aPairIndex k r) (Icc 1 k) (Icc 1 k) := by
  intro i hi
  rcases hi with ⟨hi0,hi1⟩
  by_cases h : i=r
  · refine ⟨k,⟨by omega,le_rfl⟩,?_⟩
    simp [aPairIndex,h]
  · obtain ⟨j,hj0,hj1,he⟩ := (caseA_index_exact hk hr).mpr ⟨hi0,hi1,h⟩
    exact ⟨j,⟨hj0,hj1.le⟩,by simp [aPairIndex,ne_of_lt hj1,he]⟩

theorem bPairIndex_surj {k r : ℤ} (hk : 5   ≤   k) (hr : 4*r=3*k+1) :
    SurjOn (bPairIndex k r) (Icc 1 k) (Icc 1 k) := by
  intro i hi
  rcases hi with ⟨hi0,hi1⟩
  by_cases h : i=1
  · refine ⟨k-1,⟨by omega,by omega⟩,?_⟩
    simp [bPairIndex,h]
  · by_cases hs : i=r
    · refine ⟨k,⟨by omega,le_rfl⟩,?_⟩
      simp [bPairIndex,show k≠k-1 by omega,hs]
    · obtain ⟨j,hj0,hj1,he⟩ := (caseB_index_exact hk hr).mpr ⟨by omega,hi1,hs⟩
      exact ⟨j,⟨hj0,by omega⟩,by simp [bPairIndex,show j≠k-1 by omega,show j≠k by omega,he]⟩

theorem aPairIndex_bij {k r : ℤ} (hk : 3   ≤   k) (hr : 4*r=3*(k+1)) :
    BijOn (aPairIndex k r) (Icc 1 k) (Icc 1 k) :=
  ⟨aPairIndex_maps hk hr,aPairIndex_inj hk hr,aPairIndex_surj hk hr⟩

theorem bPairIndex_bij {k r : ℤ} (hk : 5   ≤   k) (hr : 4*r=3*k+1) :
    BijOn (bPairIndex k r) (Icc 1 k) (Icc 1 k) :=
  ⟨bPairIndex_maps hk hr,bPairIndex_inj hk hr,bPairIndex_surj hk hr⟩

theorem stepRep_pair_dist {k i x y z : ℤ} (sw : ℤ → Bool)
    (hk : 1   ≤   k) (hi : 1   ≤   i ∧ i   ≤   k)
    (hx : 0   ≤   x ∧ x < 4*k+1) (hy : 0   ≤   y ∧ y < 4*k+1)
    (hz : 0   ≤   z ∧ z < 4*k+1)
    (h₁ : StepRep (4*k+1) x y (if sw i then 2*i else -(2*i-1)))
    (h₂ : StepRep (4*k+1) y z (if sw i then -(2*i-1) else 2*i)) :
    cyclicDist k x y=leftLength sw i ∧ cyclicDist k y z=rightLength sw i := by
  have hpos : 0 < 4*k+1 := by omega
  unfold cyclicDist leftLength rightLength
  cases h : sw i
  · simp only [h,Bool.false_eq_true,if_false] at h₁ h₂ ⊢
    have hL : |-(2*i-1)| = 2*i-1 := by rw [abs_neg,abs_of_nonneg (by omega)]
    have hR : |2*i|=2*i := abs_of_nonneg (by omega)
    exact ⟨(stepRep_length hpos hx hy (by rw [hL];omega) h₁).trans hL,
      (stepRep_length hpos hy hz (by rw [hR];omega) h₂).trans hR⟩
  · simp only [h,if_true] at h₁ h₂ ⊢
    have hL : |2*i|=2*i := abs_of_nonneg (by omega)
    have hR : |-(2*i-1)|=2*i-1 := by rw [abs_neg,abs_of_nonneg (by omega)]
    exact ⟨(stepRep_length hpos hx hy (by rw [hL];omega) h₁).trans hL,
      (stepRep_length hpos hy hz (by rw [hR];omega) h₂).trans hR⟩

theorem a_close_range {k r q : ℤ} (sw : ℤ → Bool) (hk : 3  ≤  k) (hr : 4*r=3*(k+1))
    (hW : WideA k r sw) (h0 : 0  ≤  q) (h1 : q  ≤  2*k) :
    0  ≤  closeLabel k (aLabel k r sw) q ∧ closeLabel k (aLabel k r sw) q < 4*k+1 := by
  unfold closeLabel
  split
  · exact aLabel_range sw hk hr (by omega) (by omega) hW
  · exact aLabel_range sw hk hr h0 (by omega) hW

theorem b_close_range {k r q : ℤ} (sw : ℤ → Bool) (hk : 5  ≤  k) (hr : 4*r=3*k+1)
    (hW : WideB k r sw) (h0 : 0  ≤  q) (h1 : q  ≤  2*k) :
    0  ≤  closeLabel k (bLabel k r sw) q ∧ closeLabel k (bLabel k r sw) q < 4*k+1 := by
  unfold closeLabel
  split
  · exact bLabel_range sw hk hr (by omega) (by omega) hW
  · exact bLabel_range sw hk hr h0 (by omega) hW

theorem stepRep_positive_pair_dist {k a b x y z : ℤ}
    (ha : 0 ≤ a ∧ a ≤ 2*k) (hb : 0 ≤ b ∧ b ≤ 2*k)
    (hx : 0 ≤ x ∧ x < 4*k+1) (hy : 0 ≤ y ∧ y < 4*k+1)
    (hz : 0 ≤ z ∧ z < 4*k+1)
    (h₁ : StepRep (4*k+1) x y a)
    (h₂ : StepRep (4*k+1) y z b) :
    cyclicDist k x y=a ∧ cyclicDist k y z=b := by
  unfold cyclicDist
  have hL := stepRep_length (n:=4*k+1) (by omega) hx hy (s:=a) (by rw [abs_of_nonneg ha.1];omega) h₁
  have hR := stepRep_length (n:=4*k+1) (by omega) hy hz (s:=b) (by rw [abs_of_nonneg hb.1];omega) h₂
  rw [abs_of_nonneg ha.1] at hL
  rw [abs_of_nonneg hb.1] at hR
  exact ⟨hL,hR⟩

/-- All alternating pairs have exactly the requested left/right lengths, including the closing pair. -/
theorem a_closed_pair_lengths {k r j : ℤ} (sw : ℤ → Bool) (hk : 3 ≤ k)
    (hr : 4*r=3*(k+1)) (hW : WideA k r sw) (hsp : sw r=false)
    (hj : j∈Icc 1 k) :
    cyclicDist k (aLabel k r sw (2*j-2)) (aLabel k r sw (2*j-1)) =
      leftLength sw (aPairIndex k r j) ∧
    cyclicDist k (aLabel k r sw (2*j-1)) (closeLabel k (aLabel k r sw) (2*j)) =
      rightLength sw (aPairIndex k r j) := by
  have hi := aPairIndex_maps hk hr hj
  rcases hj with ⟨hj0,hj1⟩
  have hx := aLabel_range sw hk hr (q:=2*j-2) (by omega) (by omega) hW
  have hy := aLabel_range sw hk hr (q:=2*j-1) (by omega) (by omega) hW
  have hz := a_close_range sw hk hr hW (q:=2*j) (by omega) (by omega)
  by_cases h : j=k
  · subst j
    simp only [aPairIndex,if_true,leftLength,rightLength,hsp,Bool.false_eq_true,if_false]
    obtain ⟨h₁,h₂⟩ := caseA_special_length_pairs sw hk hr
    apply stepRep_positive_pair_dist (by omega) (by omega) hx hy hz h₁
    simpa only [closeLabel,if_true] using h₂
  · apply stepRep_pair_dist sw (by omega) hi hx hy hz
    · have ht := (caseA_ordinary_length_pairs (r:=r) sw hj0 (by omega : j < k)).1
      simpa only [aPairIndex,if_neg h] using ht
    · have ht := (caseA_ordinary_length_pairs (r:=r) sw hj0 (by omega : j < k)).2
      simpa only [aPairIndex,if_neg h,closeLabel,if_neg (show 2*j≠2*k by omega)] using ht

theorem b_closed_pair_lengths {k r j : ℤ} (sw : ℤ → Bool) (hk : 5 ≤ k)
    (hr : 4*r=3*k+1) (hW : WideB k r sw) (hsp1 : sw 1=false) (hsp : sw r=false)
    (hj : j∈Icc 1 k) :
    cyclicDist k (bLabel k r sw (2*j-2)) (bLabel k r sw (2*j-1)) =
      leftLength sw (bPairIndex k r j) ∧
    cyclicDist k (bLabel k r sw (2*j-1)) (closeLabel k (bLabel k r sw) (2*j)) =
      rightLength sw (bPairIndex k r j) := by
  have hi := bPairIndex_maps hk hr hj
  rcases hj with ⟨hj0,hj1⟩
  have hx := bLabel_range sw hk hr (q:=2*j-2) (by omega) (by omega) hW
  have hy := bLabel_range sw hk hr (q:=2*j-1) (by omega) (by omega) hW
  have hz := b_close_range sw hk hr hW (q:=2*j) (by omega) (by omega)
  by_cases h : j=k-1
  · subst j
    simp only [bPairIndex,if_true,leftLength,rightLength,hsp1,Bool.false_eq_true,if_false]
    obtain ⟨h₁,h₂,_,_⟩ := caseB_special_length_pairs sw hk hr
    have h₁' : StepRep (4*k+1) (bLabel k r sw (2*(k-1)-2))
      (bLabel k r sw (2*(k-1)-1)) (2*1-1) := by
      norm_num
      rwa [show 2*(k-1)-2=2*k-4 by omega,show 2*(k-1)-1=2*k-3 by omega]
    apply stepRep_positive_pair_dist (by omega) (by omega) hx hy hz h₁'
    norm_num
    rw [closeLabel,if_neg (show 2*(k-1)≠2*k by omega),show 2*(k-1)-1=2*k-3 by omega,show 2*(k-1)=2*k-2 by omega]
    exact h₂
  · by_cases h' : j=k
    · subst j
      simp only [bPairIndex,if_neg (show k≠k-1 by omega),if_true,leftLength,rightLength,
        hsp,Bool.false_eq_true,if_false]
      obtain ⟨_,_,h₁,h₂⟩ := caseB_special_length_pairs sw hk hr
      apply stepRep_positive_pair_dist (by omega) (by omega) hx hy hz h₁
      simpa only [closeLabel,if_true] using h₂
    · apply stepRep_pair_dist sw (by omega) hi hx hy hz
      · have ht := (caseB_ordinary_length_pairs (r:=r) sw hj0 (by omega : j ≤ k-2)).1
        simpa only [bPairIndex,if_neg h,if_neg h'] using ht
      · have ht := (caseB_ordinary_length_pairs (r:=r) sw hj0 (by omega : j ≤ k-2)).2
        simpa only [bPairIndex,if_neg h,if_neg h',closeLabel,if_neg (show 2*j≠2*k by omega)] using ht

#print axioms left_right_lengths_int
#print axioms aPairIndex_bij
#print axioms bPairIndex_bij
#print axioms a_closed_pair_lengths
#print axioms b_closed_pair_lengths
end OddEPG
