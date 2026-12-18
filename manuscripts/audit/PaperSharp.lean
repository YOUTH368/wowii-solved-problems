import PaperRegions
import VarianceScale
open MeasureTheory Set Metric DistanceVarianceSet VarianceCut VarianceDGeFive
open scoped ENNReal
noncomputable section
namespace ShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "d" => Module.finrank ℝ E
local notation "ω" => (volume : Measure E) (ball 0 1)

theorem positive_variance {c : ℝ≥0∞} {μ : Measure E} (h : CenteredCappedLaw c μ) :
    0 < pairDistanceVariance μ := by
  obtain ⟨κ,hκ,hv⟩ := uniform_centered_mean_coercivity (E:=E)
  exact lt_of_lt_of_le (mul_pos hκ (pow_pos (innerSpaceMean_pos_of_centeredCappedLaw h) 2)) (hv h)

theorem sharp_constant (hd : 5 ≤ d) :
    ∃ t ∈ Ioo (0:ℝ) 1, IsMinOn (objective E) (Ioo 0 1) t ∧
    0 < (ω).toReal ^ ((-2:ℝ)/d) * objective E t ∧
    ∀ v : ℝ≥0∞, v ≠ 0 → v ≠ ∞ →
    IsLeast {z : ℝ≥0∞ | ∃ S : Set E, NullMeasurableSet S volume ∧ volume S = v ∧
      z = pairEvariance (uniformOn v S)}
      (ENNReal.ofReal ((ω).toReal ^ ((-2:ℝ)/d) * objective E t * v.toReal ^ ((2:ℝ)/d))) := by
  obtain ⟨t,ht,hm,_⟩ := scalar_minimum hd
  refine ⟨t,ht,hm,?_,?_⟩
  · have hp : 0 < (ω).toReal := ENNReal.toReal_pos unit_volume_pos.ne' unit_volume_lt_top.ne
    rw [← scalar_identity ht]
    exact mul_pos (by positivity) (positive_variance (feasible_ratio ht))
  intro v hv hvt
  obtain ⟨⟨A,hA,hvA,he⟩,h⟩ := sharp_at_volume hd ht hm v hv hvt
  refine ⟨⟨A,hA.nullMeasurableSet,hvA,he⟩,?_⟩
  rintro z ⟨S,hS,hvS,rfl⟩
  obtain ⟨T,hT,hvT,hl⟩ := representative hS
  rw [hvT,hvS] at hl
  exact h ⟨T,hT,hvT.trans hvS,congrArg pairEvariance hl.symm⟩
end ShellReduction
