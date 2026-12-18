/- SPDX-License-Identifier: MIT
Checks the small/large moment arguments and the dimension-four overlap.
Inputs to the final implications are the analytic mean-distance bounds.
This file does not assume that the original optimizer theorems are true.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

noncomputable section
namespace VarianceComparison

/- A slightly wider pi interval than in the paper suffices. -/
lemma pi_lower : (3.141592 : ℝ) < Real.pi := by
  linarith only [Real.pi_gt_d6]

lemma pi_upper : Real.pi < (3.1416 : ℝ) := by
  linarith only [Real.pi_lt_d4]

def m2 : ℝ := 128/(45*Real.pi)
def q2 : ℝ := 32/(9*Real.pi)
def m4 : ℝ := 16384/(4725*Real.pi)
def q4 : ℝ := 2048/(525*Real.pi)
def c4 : ℝ := 64/(15*Real.pi)

lemma two_means : 0.905412 < m2 ∧ m2 < 0.905416 ∧
    0 < q2-2/3 ∧ q2-2/3 < 0.465103 := by
  unfold m2 q2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [pi_upper]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_lower]
  · rw [sub_pos, lt_div_iff₀ (by positivity)]
    linarith only [pi_upper]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith only [pi_lower]

lemma four_means : 1.103741 < m4 ∧ m4 < 1.103745 ∧
    1.241708 < q4 ∧ q4 < 1.241713 ∧ c4^2 < 1.844498 := by
  unfold m4 q4 c4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [pi_upper]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_lower]
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [pi_upper]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_lower]
  · rw [div_pow, div_lt_iff₀ (by positivity)]
    have hp := pi_lower
    nlinarith only [hp, sq_nonneg (Real.pi - 3.141592)]

lemma small {h m x k : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hd : x ≤ m+k*h) (hc : 0 < 2-2*m*k-k^2*h) :
    x^2 < m^2+2*h := by
  have hs := pow_le_pow_left₀ hx hd 2
  linarith only [hs, mul_pos hh hc]

lemma large {h b m x c : ℝ}
    (hd : x^2 ≤ c*(b+h)) (hc : 0 < (2-c)*(b+h)-2*b+m^2) :
    x^2 < m^2+2*h := by
  linarith only [hc, hd]

/- Numerical signs at the H and L cutoffs, and monotonicity to either side. -/
lemma small_sign {m k h M K H : ℝ} (hm : 0 ≤ m) (hu : m ≤ M)
    (hk : 0 ≤ k) (hv : k ≤ K) (hh : 0 ≤ h) (hw : h ≤ H)
    (hpos : 0 < 2-2*M*K-K^2*H) :
    0 < 2-2*m*k-k^2*h := by
  have hM := hm.trans hu
  have h1 : 2*m*k ≤ 2*M*K := by gcongr
  have h2 : k^2*h ≤ K^2*H := by gcongr
  linarith only [hpos, h1, h2]

lemma large_sign {b c h m C L B : ℝ}
    (hc : c ≤ C) (hC : C < 2)
    (hh : L ≤ h) (hL : 0 ≤ b+L) (hl : 0 ≤ B) (hm : B ≤ m)
    (hpos : 0 < (2-C)*(b+L)-2*b+B^2) :
    0 < (2-c)*(b+h)-2*b+m^2 := by
  have h1 : (2-C)*(b+L) ≤ (2-c)*(b+h) :=
    mul_le_mul (by linarith only [hc]) (by linarith only [hh]) hL (by linarith)
  have h2 : B^2 ≤ m^2 := by gcongr
  linarith only [hpos, h1, h2]

theorem dimension_two {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hs : x ≤ m2+2*(q2-2/3)*h)
    (hl : x^2 ≤ (Real.pi^2/6)*(1/2+h)) :
    x^2 < m2^2+2*h := by
  obtain ⟨ha, hb, hc, hd⟩ := two_means
  by_cases hsml : h ≤ 0.36
  · exact small hh hx hs (small_sign (by linarith) hb.le (by linarith)
      (show 2*(q2-2/3) ≤ 2*0.465103 by linarith)
      hh.le hsml (by norm_num))
  · have hc2 : Real.pi^2/6 ≤ 1.644942 := by
      nlinarith only [pi_upper, Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr pi_upper)]
    exact large hl (large_sign hc2 (by norm_num)
      (show 0.008 ≤ h by linarith) (by norm_num) (by norm_num) ha.le (by norm_num))

theorem dimension_three {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hs : x ≤ 36/35+2*(6/5-3/4)*h)
    (hl : x^2 ≤ (4/3)^2*(3/5+h)) :
    x^2 < (36/35)^2+2*h := by
  by_cases hsml : h ≤ 0.18
  · exact small hh hx hs (by linarith only [hsml])
  · exact large hl (by linarith only [hsml])

/- In the overlap, x is the competitor mean. The bound on x is the
   chord/tangent estimate after the weighted moment rearrangement.
   The variables i and o denote the inner and outer excess moments. -/
def corrected (h i o : ℝ) : ℝ :=
  m4+2*(q4-4/5)*h - (i*Real.sqrt i)/(9*Real.pi)
    - 2*(q4-4/5-(5/16)*q4)*o

theorem corrected_to_linear {h i o : ℝ}
    (hh : 0.06 ≤ h) (hi : 0 ≤ i) (ho : 0 ≤ o) (hs : h = i+o) :
    corrected h i o ≤ m4+0.879*h := by
  obtain ⟨_, _, hq, hQ, _⟩ := four_means
  have hh' : 0 < h := by linarith
  have hA : 2*(q4-4/5)*h ≤ 0.8835*h :=
    mul_le_mul_of_nonneg_right (by linarith only [hQ]) hh'.le
  have hB : 0.10*o ≤ 2*(q4-4/5-(5/16)*q4)*o :=
    mul_le_mul_of_nonneg_right (by linarith only [hq]) ho
  unfold corrected
  by_cases hot : h/4 ≤ o
  · have hp : 0 ≤ i*Real.sqrt i/(9*Real.pi) := by positivity
    linarith only [hA, hB, hot, hp, hh']
  · have hr : 0.21 < Real.sqrt i := by
      by_contra! ht
      linarith only [hh, hs, hot, Real.sq_sqrt hi,
        pow_le_pow_left₀ (Real.sqrt_nonneg i) ht 2]
    have hci : 0.005*h ≤ i*Real.sqrt i/(9*Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_lt_mul_of_pos_right pi_upper hh',
        mul_le_mul_of_nonneg_left hr.le hi, hh', hs, hot]
    linarith only [hci, hA, hB, ho, hh']

theorem dimension_four {h x i o : ℝ}
    (hh : 0 < h) (hx : 0 ≤ x)
    (hi : 0 ≤ i) (ho : 0 ≤ o) (hs : h = i+o)
    (hc : x ≤ m4+2*(q4-4/5)*h)
    (hr : x ≤ corrected h i o)
    (hl : x^2 ≤ c4^2*(2/3+h)) :
    x^2 < m4^2+2*h := by
  obtain ⟨hm, hM, hq, hQ, hC⟩ := four_means
  by_cases hsml : h ≤ 0.063
  · exact small hh hx hc (small_sign (by linarith) hM.le (by linarith)
      (show 2*(q4-4/5) ≤ 2*0.441713 by linarith)
      hh.le hsml (by norm_num))
  by_cases hbig : 0.074 ≤ h
  · exact large hl (large_sign hC.le (by norm_num)
      hbig (by norm_num) (by norm_num) hm.le (by norm_num))
  · have hlin := hr.trans (corrected_to_linear (by linarith) hi ho hs)
    exact small hh hx hlin (by linarith only [hM, hbig])

#print axioms dimension_two
#print axioms dimension_three
#print axioms corrected_to_linear
#print axioms dimension_four
end VarianceComparison
