/- SPDX-License-Identifier: MIT -/
import GeFiveGeometry

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Stein28InnerMassQuantitative

lemma mass_surplus_lower {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    [IsFiniteMeasure ρ] (f : A → ℝ) (hf : Measurable f) (hI : Integrable f ρ)
    (hn : ∀ᵐ x ∂ρ, 0 ≤ f x) {s : ℝ} :
    s * (ρ.real univ - ρ.real {x | f x ≤ s}) ≤ ∫ x, f x ∂ρ := by
  let S : Set A := {x | f x ≤ s}
  have hS : MeasurableSet S := measurableSet_le hf measurable_const
  have hcomp := measureReal_add_measureReal_compl (μ := ρ) hS
  have h := integral_mono_ae (μ := ρ)
    ((integrable_const s).indicator hS.compl) hI (show Sᶜ.indicator (fun _ => s) ≤ᵐ[ρ] f by
      filter_upwards [hn] with x hx
      by_cases hmem : x ∈ S
      · simpa [hmem] using hx
      · have hh : s ≤ f x := (lt_of_not_ge hmem).le
        simpa [hmem] using hh)
  rw [integral_indicator_const s hS.compl,smul_eq_mul] at h
  have he : ρ.real univ - ρ.real S = ρ.real Sᶜ := by linarith
  simpa [S,he,mul_comm] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

open VarianceDGeFive

omit [Nontrivial E] in
lemma unit_law_inner_ball {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    (unitBallLaw E).real (ball (0 : E) a) = a^Module.finrank ℝ E := by
  have hs : ball (0 : E) a ⊆ ball 0 1 := ball_subset_ball ha1
  rw [measureReal_def,unitBallLaw,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_ball,Set.inter_eq_left.mpr hs,
    volume_ball_scale ha,unitCap]
  rw [show ((volume : Measure E) (ball 0 1))⁻¹ *
      (ENNReal.ofReal (a ^ Module.finrank ℝ E) * (volume : Measure E) (ball 0 1)) =
      ENNReal.ofReal (a ^ Module.finrank ℝ E) *
        (((volume : Measure E) (ball 0 1))⁻¹ * (volume : Measure E) (ball 0 1)) by ac_rfl]
  rw [ENNReal.inv_mul_cancel (unit_volume_pos (Space := E)).ne'
    (unit_volume_lt_top (Space := E)).ne,mul_one,ENNReal.toReal_ofReal (pow_nonneg ha.le _)]

/-- An absolutely continuous submeasure of the uniform unit ball must spend
a quadratic amount of squared-radius deficit to remove a given mass. -/
theorem inner_deficit_lb (ρ : Measure E) (hle : ρ ≤ unitBallLaw E)
    (hI : Integrable (fun x => 1 - ‖x‖^2) ρ) :
    (ρ.real univ)^2 / (4 * (Module.finrank ℝ E : ℝ)) ≤
      ∫ x, (1 - ‖x‖^2) ∂ρ := by
  let β := unitBallLaw E
  let _ : IsProbabilityMeasure β := unit_ball_law_probability
  let _ : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top β univ)⟩
  let d : ℝ := Module.finrank ℝ E
  let w := ρ.real univ
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hd1 : 1 ≤ d := by
    change (1:ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos)
  have hw : 0 ≤ w := measureReal_nonneg
  have hw1 : w ≤ 1 := by
    have := ENNReal.toReal_mono (measure_ne_top β univ) (hle univ)
    simpa [w,measureReal_def,β, measure_univ] using this
  let t := w/(2*d)
  have ht : 0 ≤ t := div_nonneg hw (by positivity)
  have ht' : t<1 := (div_lt_iff₀ (by positivity : 0 < 2*d)).mpr (by linarith)
  let f : E → ℝ := fun x => 1-‖x‖^2
  have hf : Measurable f := by fun_prop
  have hn : ∀ᵐ x ∂ρ, 0 ≤ f x := by
    have hp : ∀ᵐ x ∂ρ, x ∈ ball (0 : E) 1 :=
      (ae_mono hle) (unit_ball_law_ae (Space:=E))
    filter_upwards [hp] with x hx
    rw [mem_ball,dist_zero_right] at hx
    have hn₀ : 0 ≤ ‖x‖ := norm_nonneg _
    dsimp [f]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (show 0≤1+‖x‖ by positivity)]
  let L : Set E := {x | f x ≤ t}
  let B : Set E := ball 0 (1-t)
  have hsubset : L ⊆ Bᶜ := by
    intro x hx hb
    change x ∈ ball (0 : E) (1-t) at hb
    rw [mem_ball,dist_zero_right] at hb
    change 1 - ‖x‖^2 ≤ t at hx
    have hn₀ : 0 ≤ ‖x‖ := norm_nonneg _
    have hn₁ : ‖x‖ ≤ 1 := by linarith
    nlinarith [mul_nonneg hn₀ (sub_nonneg.mpr hn₁)]
  have hle₁ : ρ.real L ≤ β.real Bᶜ :=
    ENNReal.toReal_mono (measure_ne_top β _) ((hle L).trans (measure_mono hsubset))
  have hb : β.real B = (1-t)^Module.finrank ℝ E := unit_law_inner_ball (sub_pos.mpr ht') (by linarith)
  have hc : β.real B + β.real Bᶜ = 1 := by
    simpa [B] using measureReal_add_measureReal_compl (μ := β) (s := B) measurableSet_ball
  have hbnd : 1 - d*t ≤ (1-t)^Module.finrank ℝ E := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith) (Module.finrank ℝ E)
    simpa [sub_eq_add_neg,d] using hh
  have hsmall : ρ.real L ≤ d*t := by linarith
  have hmt : d*t=w/2 := by dsimp [t]; field_simp
  have hl := mass_surplus_lower ρ f hf hI hn (s := t)
  have hquad : w^2/(4*d) = t*(w-w/2) := by dsimp [t]; field_simp; ring
  calc
    w^2/(4*d) = t*(w-w/2) := hquad
    _ ≤ t*(w-ρ.real L) := mul_le_mul_of_nonneg_left (by linarith) ht
    _ ≤ ∫ x, (1-‖x‖^2) ∂ρ := hl

#print axioms mass_surplus_lower
#print axioms inner_deficit_lb
end Stein28InnerMassQuantitative
