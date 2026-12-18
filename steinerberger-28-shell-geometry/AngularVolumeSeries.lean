import GenericSphereHeight
import AngularSeriesBridge

open Set MeasureTheory VarianceSphereHeight VarianceDGeFive GenericAngularODE
open scoped Interval
namespace VarianceAngularSeries

noncomputable section

def sphereExponent (n : ℕ) : ℝ := (n:ℝ)/2-1
def volumeRadius (n : ℕ) (s : ℝ) : ℝ := s ^ ((((n+1:ℕ):ℝ))⁻¹)

theorem sphere_normalization {n : ℕ} (hn : 2 ≤ n) :
    sphereHeightConstant n * A (sphereExponent n) 0 = 1 := by
  have hs := sphere_height_integral hn (fun _ => (1:ℝ)) continuous_const
  let _ : IsProbabilityMeasure (DistanceVariancePolar.sphereAmbientLaw (Space n)) :=
    DistanceVariancePolar.sphereAmbientLaw_probability (Space n)
  simpa [A, ka, w, q, sphereExponent, sphereWeight, MeasureTheory.integral_const,
    smul_eq_mul, probReal_univ] using hs.symm

theorem normalized_weighted_angular {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    sphereHeightConstant n * (∫ z in (-1:ℝ)..1, sphereWeight n z *
        Real.sqrt (1+r^2-2*r*z)) =
      A (sphereExponent n) r / A (sphereExponent n) 0 := by
  have he : (∫ z in (-1:ℝ)..1, sphereWeight n z *
        Real.sqrt (1+r^2-2*r*z)) = A (sphereExponent n) r := by
    simp only [A, ka, w, q, sphereExponent, sphereWeight, Real.sqrt_eq_rpow]
  have h0 : A (sphereExponent n) 0 ≠ 0 :=
    fun h => by simpa [h] using sphere_normalization hn
  rw [he]
  apply (eq_div_iff h0).2
  calc
    _ = A (sphereExponent n) r * (sphereHeightConstant n*A (sphereExponent n) 0) := by ring
    _ = _ := by rw [sphere_normalization hn, mul_one]

theorem angular_volume_kernel_eq_normalized {n : ℕ} (hn : 2 ≤ n)
    {v u : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    DistanceVariancePolar.angularVolumeKernel (Space n) v u =
      volumeRadius n v * (A (sphereExponent n) (volumeRadius n u / volumeRadius n v) /
        A (sphereExponent n) 0) := by
  let R := volumeRadius n v
  let S := volumeRadius n u
  have hR : 0 < R := Real.rpow_pos_of_pos hv _
  rw [angular_volume_kernel_eq hn hv.le hu]
  change sphereHeightConstant n * (∫ z in (-1:ℝ)..1, sphereWeight n z *
      Real.sqrt (chordSq R S z)) = R * _
  have hsqrt (z : ℝ) : Real.sqrt (chordSq R S z) =
      R * Real.sqrt (1+(S/R)^2-2*(S/R)*z) := by
    have hq : chordSq R S z = R^2*(1+(S/R)^2-2*(S/R)*z) := by
      unfold chordSq
      field_simp [hR.ne']
    rw [hq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  simp_rw [hsqrt, mul_left_comm (sphereWeight n _) R]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (sphereHeightConstant n) R,
    mul_assoc, normalized_weighted_angular hn (S/R)]

/-- The actual angular-volume kernel equals the radial factor times the
normalized angular series off the positive equal-radius diagonal. -/
theorem angular_volume_kernel_eq_series {n : ℕ} (hn : 2 ≤ n)
    (a : ℕ → ℝ)
    (ha : Summable fun j => |a j|)
    (ha₁ : Summable fun j => |angNext a j|)
    (ha₂ : Summable fun j => |angNext (angNext a) j|)
    (ha0 : a 0 = 1)
    (h : ∀ j : ℕ, a (j+1) =
      a j * ((j:ℝ)-1/2)*((j:ℝ)-(sphereExponent n+1)) /
        (((j:ℝ)+1)*((j:ℝ)+(sphereExponent n+3/2))))
    {v u : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    DistanceVariancePolar.angularVolumeKernel (Space n) v u =
      volumeRadius n v * (∑' j : ℕ, a j * ((volumeRadius n u / volumeRadius n v)^2)^j) := by
  let R := volumeRadius n v
  let S := volumeRadius n u
  have hv : 0 < v := hu.trans_lt huv
  have hR : 0 < R := Real.rpow_pos_of_pos hv _
  have hS : 0 ≤ S := Real.rpow_nonneg hu _
  have hlt : S < R := Real.rpow_lt_rpow hu huv (by positivity)
  have ht : S/R ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg hS hR.le, (div_lt_iff₀ hR).2 (by simpa only [one_mul] using hlt)⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ sphereExponent n := by unfold sphereExponent; linarith
  have hser := normalized_angular_integral_eq_series hp a ha ha₁ ha₂ ha0 h ht
  rw [angular_volume_kernel_eq_normalized hn hu hv, hser]

#print axioms sphere_normalization
#print axioms angular_volume_kernel_eq_series

end
end VarianceAngularSeries

