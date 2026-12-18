import VarianceScalar
import UniqueMomentBase
open MeasureTheory Set Metric DistanceVarianceSet VarianceCut DistanceVariancePolar
open scoped ENNReal
noncomputable section
namespace ShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "d" => Module.finrank ℝ E

theorem volume_coords {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    law E t = volumeShellMeasure E (innerR d t ^ d) (innerR d t ^ d + 1) := by
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨ha,hb,h⟩ := radii hd ht
  have he : outer d t ^ d = innerR d t ^ d + 1 := by linarith
  have hs : annulus E t = volumeShell E (innerR d t ^ d) (innerR d t ^ d + 1) := by
    ext x
    simp only [annulus,shell,volumeShell,mem_ofPred_eq,← he]
    rw [sq_le_sq₀ ha.le (norm_nonneg x),sq_le_sq₀ (norm_nonneg x) (ha.trans hb).le,
      pow_le_pow_iff_left₀ ha.le (norm_nonneg x) hd.ne',
      pow_le_pow_iff_left₀ (norm_nonneg x) (ha.trans hb).le hd.ne']
  rw [law,hs]
  rfl

theorem angular_average {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let u := innerR d t ^ d
    ell E t = ∫ s in u..u+1, ∫ z in u..u+1, angularVolumeKernel E s z := by
  intro u
  rw [ell,volume_coords ht]
  exact shell_pair_mean_volume_coordinates E (pow_nonneg (radii Module.finrank_pos ht).1.le _)

theorem open_representative {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    shell (E := E) (a^2) (b^2) =ᵐ[(volume : Measure E)] {x | a < ‖x‖ ∧ ‖x‖ < b} := by
  rw [region ha hab]
  have he (r : ℝ) : ∀ᵐ x : E ∂volume, ‖x‖ ≠ r := by
    apply ae_iff.mpr
    simpa [sphere,dist_zero_right] using Measure.addHaar_sphere volume (0:E) r
  filter_upwards [he a,he b] with x h1 h2
  apply propext
  change (dist x (0:E) ≤ b ∧ ¬ dist x (0:E) < a) ↔ a < ‖x‖ ∧ ‖x‖ < b
  rw [dist_zero_right]
  constructor
  · rintro ⟨h,k⟩; exact ⟨lt_of_le_of_ne (not_lt.mp k) h1.symm,lt_of_le_of_ne h h2⟩
  · rintro ⟨h,k⟩; exact ⟨k.le,not_lt.mpr h.le⟩
end ShellReduction
