import VariancePolar
import Mathlib.Analysis.Normed.Module.Connected
open MeasureTheory Set Metric DistanceVarianceSet VarianceCut DistanceVariancePolar VarianceDGeFive
open scoped ENNReal
noncomputable section
namespace ShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "d" => Module.finrank ℝ E

theorem representative {S : Set E} (h : NullMeasurableSet S volume) :
    ∃ T : Set E, MeasurableSet T ∧ volume T = volume S ∧
      uniformOn (volume T) T = uniformOn (volume S) S := by
  refine ⟨toMeasurable volume S,measurableSet_toMeasurable _ _,measure_toMeasurable _,?_⟩
  rw [measure_toMeasurable,uniformOn,uniformOn,Measure.restrict_smul,Measure.restrict_smul,
    Measure.restrict_congr_set h.toMeasurable_ae_eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_region (hd : 1 < d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let S := {x : E | a < ‖x‖ ∧ ‖x‖ < b}
    IsOpen S ∧ Bornology.IsBounded S ∧ IsConnected S := by
  intro S
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const),
    (isBounded_ball (x := (0:E)) (r := b)).subset (fun x hx => mem_ball_zero_iff.mpr hx.2),?_⟩
  have he : (fun p : ℝ × E => p.1 • p.2) '' (Ioo a b ×ˢ sphere (0:E) 1) = S := by
    ext x
    constructor
    · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩
      change r ∈ Ioo a b at hr
      change y ∈ sphere (0:E) 1 at hy
      change a < ‖r • y‖ ∧ ‖r • y‖ < b
      rw [norm_smul,Real.norm_of_nonneg (ha.trans hr.1).le,mem_sphere_zero_iff_norm.mp hy,mul_one]
      exact hr
    · intro hx
      have hp := ha.trans hx.1
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨hx,mem_sphere_zero_iff_norm.mpr ?_⟩,smul_inv_smul₀ hp.ne' x⟩
      change ‖‖x‖⁻¹ • x‖ = 1
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  rw [← he]
  exact ((isConnected_Ioo hab).prod (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank hd) (0:E) zero_le_one)).image _ (by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_ball_region (x : E) {r : ℝ} (hr : 0 < r) :
    IsOpen (ball x r) ∧ Bornology.IsBounded (ball x r) ∧ IsConnected (ball x r) :=
  ⟨isOpen_ball,isBounded_ball,isConnected_ball hr⟩

variable [Nontrivial E]
theorem zero_average :
    ell E 0 = innerSpaceMean (unitBallLaw E) (unitBallLaw E) ∧
    ell E 0 = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, angularVolumeKernel E s t := by
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  have he : volumeShell E 0 (0+1) = closedBall (0:E) 1 := by
    ext x
    simp only [volumeShell,mem_ofPred_eq,zero_add,mem_closedBall,dist_zero_right]
    rw [and_iff_right (pow_nonneg (norm_nonneg x) _),← one_pow d,
      pow_le_pow_iff_left₀ (norm_nonneg x) zero_le_one hd,one_pow]
  have hs : annulus E 0 = closedBall (0:E) 1 := by
    ext x
    simp [annulus,innerR,outer,zero_pow hd,shell,mem_closedBall]
  have hl : law E 0 = unitBallLaw E := by
    rw [law,hs,unit_ball_law_as_closed_restrict]
    rfl
  rw [ell,hl]
  refine ⟨rfl,?_⟩
  have h := shell_pair_mean_volume_coordinates E (show (0:ℝ) ≤ 0 from le_rfl)
  rw [volumeShellMeasure,he,zero_add] at h
  rw [unit_ball_law_as_closed_restrict]
  exact h
end ShellReduction
