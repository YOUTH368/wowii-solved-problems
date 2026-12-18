import Dim10SphereHeight
import UniqueSphereIsotropy

open Set Filter Metric MeasureTheory intervalIntegral
open scoped Interval ENNReal InnerProductSpace
noncomputable section
namespace VarianceDTen
open DistanceVariancePolar
noncomputable def axis (r : ℝ) : Space := toSpace (0,r)

theorem norm_axis (r : ℝ) : ‖axis r‖=|r| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:Transverse)‖^2+‖r‖^2=|r|^2
  simp [Real.norm_eq_abs]

theorem axis_inner (r : ℝ) (y : Space) : ⟪axis r,y⟫_ℝ = r*y.snd := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:Transverse),y.fst⟫_ℝ + ⟪r,y.snd⟫_ℝ = _
  simp [mul_comm]

noncomputable def chordSq (r s t : ℝ) : ℝ := r^2+s^2-2*r*s*t

noncomputable def symmetricAngularKernel (r s : ℝ) : ℝ :=
  (128/(35*Real.pi))*(∫ t in (-1:ℝ)..1, (1-t^2)^(7/2:ℝ)*Real.sqrt (chordSq r s t))
theorem sphere_average_chord (x : Space) (hx : 0 < ‖x‖) {s : ℝ} (hs : 0 < s) :
    (∫ y : Space, ‖x-s • y‖ ∂(sphereAmbientLaw Space)) =
      symmetricAngularKernel ‖x‖ s := by
  let r := ‖x‖
  let σ := (sphereAmbientLaw Space)
  let e := axis r
  have he : ‖x‖ = ‖e‖ := by rw [show e=axis r from rfl,norm_axis,abs_of_pos hx]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({x-e} : Set Space)).orthogonal.reflection
  have hL : L x = e := Submodule.reflection_sub he
  have hEq : (∫ y : Space, ‖x-s • y‖ ∂σ) = ∫ y : Space, ‖e-s • y‖ ∂σ := by
    have h (y : Space) : ‖x-s • y‖ = ‖e-s • L y‖ := by
      rw [← hL, ← L.map_smul, ← L.map_sub, L.norm_map]
    simp_rw [h]
    have hc : Continuous (fun y : Space => ‖e-s • y‖) := by fun_prop
    rw [← integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable,
      show σ.map L = σ from sphereAmbientLaw_rotation Space L]
  have hRep : (∫ y : Space, ‖e-s • y‖ ∂σ) =
      ∫ y : Space, Real.sqrt (chordSq r s y.snd) ∂σ := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [sphereAmbientLaw_ae_unit Space] with y hy
    have hsQ : ‖e-s • y‖^2 = chordSq r s y.snd := by
      rw [norm_sub_sq_real, norm_smul, hy, Real.norm_eq_abs, abs_of_pos hs,
        real_inner_smul_right]
      change ‖axis r‖^2 - 2*(s*⟪axis r,y⟫_ℝ) + (s*1)^2 = _
      rw [norm_axis, abs_of_pos hx,axis_inner]
      unfold chordSq
      ring
    rw [← hsQ,Real.sqrt_sq (norm_nonneg _)]
  rw [show (sphereAmbientLaw Space)=σ from rfl, hEq,hRep]
  change (∫ y : Space, Real.sqrt (chordSq r s y.snd) ∂(sphereAmbientLaw Space)) = _
  rw [sphere_ten_height_integral (fun t => Real.sqrt (chordSq r s t))
    (by unfold chordSq; fun_prop)]
  rfl

theorem angular_volume_kernel_eq {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    angularVolumeKernel Space v w =
      symmetricAngularKernel (v^((10:ℝ)⁻¹)) (w^((10:ℝ)⁻¹)) := by
  let _ := sphereLaw_probability Space
  let r := v^((10:ℝ)⁻¹)
  let s := w^((10:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hv _
  have hs : 0 < s := Real.rpow_pos_of_pos hw _
  unfold angularVolumeKernel
  rw [finrank_space]
  let c := symmetricAngularKernel r s
  change (∫ ω : sphere (0:Space) 1, ∫ η : sphere (0:Space) 1, ‖r•ω.1-s•η.1‖
      ∂sphereLaw Space ∂sphereLaw Space)=c
  have he (ω : sphere (0:Space) 1) :
      (∫ η : sphere (0:Space) 1, ‖r•ω.1-s•η.1‖ ∂sphereLaw Space)=c := by
    have hnorm : ‖r•ω.1‖=r := by
      rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,Real.norm_eq_abs,abs_of_pos hr]
    have h := sphere_average_chord (r•ω.1) (by rwa [hnorm]) hs
    rw [hnorm,sphereAmbientLaw,integral_map measurable_subtype_coe.aemeasurable
      ((by fun_prop : Continuous (fun y : Space => ‖r•ω.1-s•y‖)).aestronglyMeasurable)] at h
    exact h
  simp only [he,MeasureTheory.integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

#print axioms sphere_average_chord
#print axioms angular_volume_kernel_eq
end VarianceDTen

