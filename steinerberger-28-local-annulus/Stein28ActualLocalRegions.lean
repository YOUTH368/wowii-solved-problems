/- SPDX-License-Identifier: MIT -/
import Stein28ActualLocalAnnulus

open MeasureTheory Set Metric
open scoped ENNReal
open VarianceCut Stein28ActualMargin Stein28ActualLocal

namespace Stein28ActualLocalRegions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A concrete fixed-volume region version. No convexity or smoothness is
assumed; the region is centered and lies between the two concentric balls.
If its uniform law differs from the uniform ball law, its variance is
strictly greater. -/
theorem strict_local_ball_variance_regions :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ K : Set E, MeasurableSet K → volume K = volume (ball (0 : E) 1) →
        ball (0 : E) (1-δ) ⊆ K → K ⊆ closedBall (0 : E) (1+δ) →
        let μ := (localCap E) • (volume : Measure E).restrict K
        (∫ x : E, x ∂μ) = 0 → μ ≠ ballProb E →
        pairDistanceVariance (ballProb E) < pairDistanceVariance μ := by
  obtain ⟨δ, η, hδ, hδ', hη, H⟩ := local_annular_ball_variance (E := E)
  refine ⟨δ, hδ, hδ', ?_⟩
  intro K hK hV hInner hOuter μ hcenter hne
  have hP : IsProbabilityMeasure μ := ⟨by
    change ((localCap E) • (volume : Measure E).restrict K) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, hV, smul_eq_mul, localCap]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne⟩
  let _ := hP
  have hI : Integrable (fun x : E => ‖x‖^2) μ := by
    have hR := (show Continuous (fun x : E => ‖x‖^2) by fun_prop).continuousOn.integrableOn_compact (μ := (volume : Measure E))
      (isCompact_closedBall (0 : E) (1+δ))
    have hh : (localCap E) ≠ ∞ := ENNReal.inv_ne_top.mpr (measure_ball_pos _ _ zero_lt_one).ne'
    exact (hR.mono_set hOuter).smul_measure hh
  have hCap : μ ≤ (localCap E) • (volume : Measure E) := by
    change (localCap E) • ((volume : Measure E).restrict K) ≤ _
    rw [← Measure.restrict_smul]
    exact Measure.restrict_le_self
  have hLaw : CenteredCappedLaw (localCap E) μ := ⟨hP, hCap, hI, hcenter⟩
  have hcoreEq : μ (ball (0 : E) (1-δ)) = (ballProb E) (ball (0 : E) (1-δ)) := by
    let I := ball (0 : E) (1-δ)
    have hSub : I ⊆ ball (0 : E) 1 := ball_subset_ball (by linarith)
    change ((localCap E) • volume.restrict K) I = (ballProb E) I
    rw [ballProb, localCap, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr hInner, inter_eq_left.mpr hSub]
  have houtZero : μ (closedBall (0 : E) (1+δ))ᶜ = 0 := by
    change ((localCap E) • volume.restrict K) (closedBall (0 : E) (1+δ))ᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_closedBall.compl]
    have hInter : (closedBall (0 : E) (1+δ))ᶜ ∩ K = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 (fun x hx => hx.1 (hOuter hx.2))
    rw [hInter, measure_empty, smul_zero]
  obtain ⟨Hbound, Hpos⟩ := H μ hLaw hcoreEq houtZero
  exact sub_pos.1 ((mul_pos hη (Hpos hne)).trans_le Hbound)

#print axioms strict_local_ball_variance_regions

end Stein28ActualLocalRegions
