/- SPDX-License-Identifier: MIT -/
import Stein28ActualLocalAnnulus
import Stein28InnerMassQuantitative

open MeasureTheory Set Metric
open VarianceCut Stein28ActualMargin Stein28ActualLocal Stein28AnnularTransport Stein28MeasureDefects

namespace Stein28ActualLocalQuantitative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A quantitative local modulus in the probability mass that leaves the
original ball. The dimension and the fixed inner-neighborhood choice are
absorbed in a positive constant `κ`. The hypotheses are the same as in
the actual annular local result. -/
theorem local_ball_variance_spilled_mass :
    ∃ δ κ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < κ ∧
      ∀ μ : Measure E, CenteredCappedLaw (localCap E) μ →
        μ (ball (0 : E) (1-δ)) = (ballProb E) (ball (0 : E) (1-δ)) →
        μ (closedBall (0 : E) (1+δ))ᶜ = 0 →
        κ * (μ.real ((ball (0 : E) 1)ᶜ))^2 ≤
          pairDistanceVariance μ - pairDistanceVariance (ballProb E) := by
  obtain ⟨δ, η, hδ, hδ', hη, H⟩ := local_annular_ball_variance (E := E)
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨δ, η/(4*d), hδ, hδ', by positivity, ?_⟩
  intro μ hμ hCore hOuter
  let _ := hμ.probability
  have Hgap := (H μ hμ hCore hOuter).1
  let β := ballProb E
  let B := ball (0 : E) 1
  let a := μ.restrict Bᶜ
  let c := μ.restrict B
  let b := β - c
  have hc : c ≤ β := by
    have hc' := Measure.restrict_mono (s := B) (s' := B) Subset.rfl hμ.cap
    simpa only [β, ballProb, localCap, B, Measure.restrict_smul] using hc'
  have hμsplit : c + a = μ := Measure.restrict_add_restrict_compl measurableSet_ball
  have hβsplit : c + b = β := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le hc
  have ha_le : a ≤ μ := Measure.restrict_le_self
  have hb_le : b ≤ β := by
    rw [← hβsplit]
    exact Measure.le_add_left le_rfl
  let _ : IsFiniteMeasure a := isFiniteMeasure_of_le μ ha_le
  let _ : IsFiniteMeasure b := isFiniteMeasure_of_le β hb_le
  have hMa : a.real univ = μ.real Bᶜ := by
    rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
  have hmasses := add_remove_mass_eq hμsplit hβsplit
  have hβlaw : CenteredCappedLaw (localCap E) β := ballProb_centered_capped
  have hir : Integrable (fun x => 1-‖x‖^2) b :=
    (integrable_const _).sub (hβlaw.h₂.mono_measure hb_le)
  have hdef := Stein28InnerMassQuantitative.inner_deficit_lb b hb_le hir
  change (b.real univ)^2 / (4*d) ≤ _ at hdef
  rw [← hmasses, hMa] at hdef
  have hia : 0 ≤ ∫ x, ‖x‖^2-1 ∂a := by
    have hae : ∀ᵐ x ∂a, x ∈ Bᶜ := ae_restrict_mem measurableSet_ball.compl
    apply integral_nonneg_of_ae
    filter_upwards [hae] with x hx
    have h : 1 ≤ ‖x‖ := le_of_not_gt (by simpa [B, mem_ball, dist_zero_right] using hx)
    exact sub_nonneg.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖x‖+1 by positivity)])
  have hsurp := surplus_eq_second_moment (fun x : E => ‖x‖) hμsplit hβsplit hμ.h₂ hβlaw.h₂
  have hlow : (μ.real Bᶜ)^2/(4*d) ≤ (∫ x, ‖x‖^2 ∂μ) - ∫ x, ‖x‖^2 ∂β := by
    rw [← hsurp]
    unfold surplus
    linarith only [hdef, hia]
  calc
    (η/(4*d)) * (μ.real Bᶜ)^2 = η*((μ.real Bᶜ)^2/(4*d)) := by ring
    _ ≤ η*((∫ x, ‖x‖^2 ∂μ) - ∫ x, ‖x‖^2 ∂β) := mul_le_mul_of_nonneg_left hlow hη.le
    _ ≤ pairDistanceVariance μ - pairDistanceVariance β := Hgap

#print axioms local_ball_variance_spilled_mass

end Stein28ActualLocalQuantitative
