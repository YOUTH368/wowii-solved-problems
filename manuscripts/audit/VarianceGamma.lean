import VarianceThreshold
import BandBase
open Steinerberger28
noncomputable section
namespace VarianceThreshold
def boundary (n : ℕ) : ℝ := (2*(n:ℝ)+1)/(2*n)*gammaMean n
theorem boundary_threshold (n : ℕ) (hn : 5 ≤ n) :
    5/4 < boundary n ∧ 1 < J n (boundary n) := by
  apply threshold boundary _ _ _ n hn
  · unfold boundary
    rw [gammaMean_step 3 (by decide), gammaMean_step 1 (by decide), gammaMean_one]
    norm_num [meanRatio]
  · unfold boundary
    rw [gammaMean_step 4 (by decide), gammaMean_step 2 (by decide), gammaMean_two]
    norm_num [meanRatio]
    field_simp
    ring
  · intro d hd
    unfold boundary R
    rw [gammaMean_step d (by omega)]
    unfold meanRatio
    push_cast
    have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    field_simp
    ring
end VarianceThreshold

