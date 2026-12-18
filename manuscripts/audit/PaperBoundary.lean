/- SPDX-License-Identifier: MIT
Dilation setup adapted from YOUTH368 Positive.lean. -/
import Positive
import VarianceGamma
open Filter VarianceDGeFive
open scoped Topology
noncomputable section

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal Pointwise
namespace PaperBoundary
open VarianceCut


variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]
  [FiniteDimensional ℝ Space] [MeasurableSpace Space] [BorelSpace Space] [Nontrivial Space]

local notation "dimₑ" => Module.finrank ℝ Space



local notation "β" => unitBallLaw Space

def mixed (μ : Measure Space) (r : ℝ) :=
  ∫ p : Space × Space, ‖r • p.1 - p.2‖ ∂μ.prod μ

omit [BorelSpace Space] [Nontrivial Space] in
theorem reciprocal (μ : Measure Space) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    mixed μ r = r * mixed μ r⁻¹ := by
  unfold mixed
  rw [← integral_prod_swap, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  change ‖r • p.2 - p.1‖ = r * ‖r⁻¹ • p.1 - p.2‖
  have hh (x : Space) : r * ‖x‖ = ‖r • x‖ := by rw [norm_smul,Real.norm_of_nonneg hr.le]
  rw [hh, smul_sub, smul_inv_smul₀ hr.ne', norm_sub_rev]

def radial (e : Space) (r : ℝ) :=
  (dimₑ : ℝ) * ∫ t in (0:ℝ)..r, t^(dimₑ-1)*distancePotential β (t • e)

theorem radial_eq (e : Space) (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    radial e r = r^dimₑ * mixed β r := by
  let μ : Measure Space := unitBallLaw Space
  let g (x : Space) := r • x
  let ν := μ.map g
  let _ : IsProbabilityMeasure μ := unit_ball_law_probability (Space := Space)
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hg.aemeasurable
  have hμ : Integrable (fun x : Space => ‖x‖) μ := unit_ball_law_first_moment
  have hν : Integrable (fun x : Space => ‖x‖) ν := by
    change Integrable (fun x : Space => ‖x‖) (μ.map g)
    apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
    change Integrable (fun x : Space => ‖r • x‖) μ
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hμ.const_mul r
  have hmap : innerSpaceMean ν μ = mixed μ r := by
    have hh := Measure.map_prod_map μ μ hg (measurable_id (α:=Space))
    rw [Measure.map_id] at hh
    change (∫ p : Space × Space, ‖p.1-p.2‖ ∂(μ.map g).prod μ) = _
    rw [hh, integral_map (hg.prodMap measurable_id).aemeasurable (by fun_prop)]
    rfl
  change _ = r^dimₑ * mixed μ r
  rw [← hmap,← potential_integral ν μ hν hμ]
  have hp : distancePotential μ = fun x : Space => distancePotential μ (‖x‖ • e) := by
    funext x
    apply potential_eq_of_norm_eq μ unit_ball_law_invariant
    rw [norm_smul,he,Real.norm_of_nonneg (norm_nonneg _),mul_one]
  have hvol : 0 < ((volume : Measure Space) (ball 0 1)).toReal :=
    ENNReal.toReal_pos unit_volume_pos.ne' unit_volume_lt_top.ne
  have hνeq : ν = ENNReal.ofReal (r^dimₑ)⁻¹ •
      (((unitCap Space) • (volume : Measure Space)).restrict (ball 0 r)) := unit_ball_dilate_map hr
  rw [hνeq, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,Measure.restrict_smul,MeasureTheory.integral_smul_measure,smul_eq_mul,hp,
    weighted_radial_ball_integral (fun t => distancePotential μ (t • e)) hr.le]
  unfold radial unitCap
  rw [ENNReal.toReal_inv,measureReal_def]
  dsimp [μ]
  field_simp

theorem endpoint (e : Space) (he : ‖e‖ = 1) :
    2*(dimₑ:ℝ)*distancePotential β e = (2*(dimₑ:ℝ)+1)*innerSpaceMean β β := by
  let _ : IsProbabilityMeasure β := unit_ball_law_probability
  let f (t : ℝ) := t^(dimₑ-1)*distancePotential β (t • e)
  have hP : Continuous (distancePotential β) :=
    (potential_lipschitz β unit_ball_law_first_moment).continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 1) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hh : HasDerivAt (radial e) ((dimₑ:ℝ)*distancePotential β e) 1 := by
    have h := hi.const_mul (dimₑ:ℝ)
    rw [show f 1 = distancePotential β e by simp [f]] at h
    exact h
  have h1 : radial e 1 = innerSpaceMean β β := by
    rw [radial_eq e he one_pos]
    simp [mixed,innerSpaceMean]
  have heq : radial e =ᶠ[𝓝 (1:ℝ)] (fun r : ℝ => r^(2*dimₑ+1)*radial e r⁻¹) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with r hr
    rw [radial_eq e he hr,radial_eq e he (inv_pos.mpr hr),reciprocal β hr,
      inv_pow,pow_succ,show 2*dimₑ = dimₑ*2 by omega,pow_mul]
    field_simp
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 := by
    have hi' := (hasDerivAt_id' (1:ℝ)).inv one_ne_zero
    norm_num at hi'
    exact hi'
  have hr := ((hasDerivAt_id' (1:ℝ)).pow (2*dimₑ+1)).mul
    ((show HasDerivAt (radial e) ((dimₑ:ℝ)*distancePotential β e) ((1:ℝ)⁻¹) by simpa using hh).comp 1 hinv)
  have h := hh.unique (hr.congr_of_eventuallyEq heq)
  simp only [Pi.pow_apply,one_pow,inv_one,Function.comp_apply,h1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  linarith

theorem boundary_value (e : Space) (he : ‖e‖ = 1) (hd : 2 ≤ dimₑ) :
    distancePotential β e = VarianceThreshold.boundary dimₑ := by
  have h := endpoint e he
  rw [unit_ball_mean_gamma hd] at h
  have hp : (0:ℝ) < dimₑ := by exact_mod_cast (show 0 < dimₑ by omega)
  unfold VarianceThreshold.boundary
  field_simp
  linarith

theorem actual_threshold (e : Space) (he : ‖e‖ = 1) (hd : 5 ≤ dimₑ) :
    1 < 2*innerSpaceMean β β*(distancePotential β e - distancePotential β 0) := by
  have h := (VarianceThreshold.boundary_threshold dimₑ hd).2
  rw [← boundary_value e he (by omega)] at h
  unfold VarianceThreshold.J VarianceThreshold.a VarianceThreshold.b at h
  rw [unit_ball_center_potential]
  have hp : (0:ℝ) < dimₑ := by exact_mod_cast (show 0 < dimₑ by omega)
  have heq : 4*((dimₑ:ℝ)/(2*dimₑ+1))*distancePotential β e = 2*innerSpaceMean β β := by
    field_simp
    linarith [endpoint e he]
  rw [heq] at h
  exact h

theorem explicit_q (e : Space) (he : ‖e‖ = 1) (hd : 2 ≤ dimₑ) :
    distancePotential β e =
      2^(dimₑ+1)*Real.Gamma ((dimₑ:ℝ)/2+1)^2 /
      (Real.sqrt Real.pi * (dimₑ+1:ℝ) * Real.Gamma ((dimₑ:ℝ)+1/2)) := by
  rw [boundary_value e he hd]
  unfold VarianceThreshold.boundary Steinerberger28.gammaMean
  have hp : (0:ℝ) < dimₑ := by exact_mod_cast (show 0 < dimₑ by omega)
  have hg := Real.Gamma_pos_of_pos (by positivity : 0 < (dimₑ:ℝ)+1/2)
  rw [show (dimₑ:ℝ)+3/2=((dimₑ:ℝ)+1/2)+1 by ring, Real.Gamma_add_one (by positivity : (dimₑ:ℝ)+1/2 ≠ 0)]
  field_simp

#print axioms explicit_q
#print axioms endpoint
#print axioms boundary_value
#print axioms actual_threshold
end PaperBoundary
