/- SPDX-License-Identifier: MIT
Scalar portion of the dimension transition in the manuscript.
The recurrence and two initial values refer to the boundary potential q,
not the bulk mean.  The Gamma integral producing q is external to this file.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

noncomputable section
namespace VarianceThreshold

def R (d : ℝ) : ℝ := 4*(d+2)^2*(d+1) / ((d+3)*(2*d+1)*(2*d+3))
def a (d : ℝ) : ℝ := d/(2*d+1)
def b (d : ℝ) : ℝ := d/(d+1)
def J (d q : ℝ) : ℝ := 4*a d*q*(q-b d)

lemma R_gt {d : ℝ} (hd : 0 ≤ d) : 1 < R d := by
  unfold R
  rw [lt_div_iff₀ (by positivity)]
  linarith only [show 0 < 5*d+7 by positivity]

lemma step {d q : ℝ} (hd : 0 ≤ d) (hq : 5/4 < q) :
    5/4 < R d * q ∧ J d q < J (d+2) (R d * q) := by
  have hR := R_gt hd
  have hqp : 0 < q := by linarith
  have hA : a d < a (d+2) := by
    unfold a
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hAn : 0 < a (d+2) := by unfold a; positivity
  have hc : 0 < a (d+2) * (R d)^2 - a d := by
    nlinarith only [hA, mul_pos hAn (show 0 < (R d)^2 - 1 by nlinarith)]
  have hpoly :
      0 < (a (d+2) * (R d)^2 - a d) * (5/4)
          - a (d+2) * R d * b (d+2) + a d * b d := by
    have hid :
      (a (d+2) * (R d)^2 - a d) * (5/4)
          - a (d+2) * R d * b (d+2) + a d * b d =
      (8*d^6+288*d^5+2099*d^4+6481*d^3+9757*d^2+6935*d+1792) /
      (4*(d+1)*(d+3)^2*(2*d+1)^2*(2*d+3)^2*(2*d+5)) := by
      unfold a b R
      field_simp
      ring
    rw [hid]
    positivity
  have hstep :
      0 < (a (d+2) * (R d)^2 - a d) * q
          - a (d+2) * R d * b (d+2) + a d * b d := by
    linarith only [hpoly, mul_lt_mul_of_pos_left hq hc]
  constructor
  · linarith only [hq, mul_lt_mul_of_pos_right hR hqp]
  · unfold J
    linarith only [mul_pos hqp hstep]

theorem threshold (q : ℕ → ℝ) (h5 : q 5 = 80/63)
    (h6 : q 6 = 32768/(8085*Real.pi))
    (hr : ∀ d : ℕ, 5 ≤ d → q (d+2) = R d * q d)
    (n : ℕ) (hn : 5 ≤ n) : 5/4 < q n ∧ 1 < J n (q n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 5
    · subst n
      rw [h5]
      norm_num [J, a, b]
    by_cases h' : n = 6
    · subst n
      rw [h6]
      have hb : (129/100 : ℝ) < 32768/(8085*Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith only [Real.pi_lt_d4]
      generalize 32768/(8085*Real.pi) = x at hb ⊢
      constructor
      · linarith only [hb]
      · unfold J a b
        norm_num
        nlinarith only [hb, sq_nonneg (x-129/100)]
    obtain ⟨d, he⟩ : ∃ d : ℕ, n = d+2 := ⟨n-2, by omega⟩
    subst n
    have hd : 5 ≤ d := by omega
    obtain ⟨hu, hv⟩ := ih d (by omega) hd
    obtain ⟨hx, hy⟩ := step (Nat.cast_nonneg d) hu
    rw [hr d hd, Nat.cast_add, Nat.cast_ofNat]
    exact ⟨hx, hv.trans hy⟩

#print axioms threshold
end VarianceThreshold
