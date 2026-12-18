/- SPDX-License-Identifier: MIT
Weighted one-dimensional rearrangement in the dimension-four comparison.
The input g is the squared-radius image density, extended by zero to the
whole line. Only the upper bound on positive s and vanishing at nonpositive
s are needed. The total mass can be arbitrary and finite.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section
namespace VarianceFill
open MeasureTheory Set Filter

theorem fill (g : ℝ → ℝ)
    (hg : Integrable g) (hsg : Integrable (fun s => s*g s))
    (hcap : ∀ᵐ s ∂(volume : Measure ℝ), 0 ≤ g s ∧ g s ≤ max 0 (2*s))
    {i : ℝ} (hi : 0 ≤ i) (hm : (∫ s, g s) = i) :
    2 * i * Real.sqrt i / 3 ≤ ∫ s, s * g s := by
  let r := Real.sqrt i
  have hr : 0 ≤ r := Real.sqrt_nonneg i
  have hrr : r^2 = i := Real.sq_sqrt hi
  let f : ℝ → ℝ := fun s => 2*s^2 - (2*r)*s
  have hf : IntegrableOn f (Ioc 0 r) := by
    have hcont : Continuous f := by unfold f; fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hp : ∀ᵐ s ∂(volume : Measure ℝ),
      (Ioc 0 r).indicator f s ≤ s*g s - r*g s := by
    filter_upwards [hcap] with s hs
    by_cases hc : s ∈ Ioc 0 r
    · rw [indicator_of_mem hc]
      have ha := hs.2
      rw [max_eq_right (by linarith [hc.1] : 0 ≤ 2*s)] at ha
      unfold f
      linarith only [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr ha)]
    · rw [indicator_of_notMem hc]
      by_cases hs0 : s ≤ 0
      · have ha := hs.2
        rw [max_eq_left (by linarith : 2*s ≤ 0)] at ha
        rw [le_antisymm ha hs.1]
        simp
      · have hsr : r ≤ s := by
          by_contra! ht
          exact hc ⟨lt_of_not_ge hs0, ht.le⟩
        linarith only [mul_nonneg (sub_nonneg.mpr hsr) hs.1]
  have hint := integral_mono_ae (integrable_indicator_iff measurableSet_Ioc |>.2 hf)
    (hsg.sub (hg.const_mul r)) hp
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hr] at hint
  change (∫ s in (0:ℝ)..r, f s) ≤ ∫ s, (s*g s - r*g s) at hint
  rw [integral_sub hsg (hg.const_mul r), integral_const_mul, hm] at hint
  have hc : (∫ s in (0:ℝ)..r, f s) = -r^3/3 := by
    unfold f
    rw [intervalIntegral.integral_sub
      (show IntervalIntegrable (fun s : ℝ => 2*s^2) volume 0 r from
        (by fun_prop : Continuous (fun s : ℝ => 2*s^2)).intervalIntegrable _ _)
      (show IntervalIntegrable (fun s : ℝ => (2*r)*s) volume 0 r from
        (by fun_prop : Continuous (fun s : ℝ => (2*r)*s)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    norm_num
    ring
  change 2 * i * r / 3 ≤ ∫ s, s*g s
  linarith only [hint, hc, congrArg (fun z => z*r) hrr]

#print axioms fill
end VarianceFill
