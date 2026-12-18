import TreesExtremal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Filter Topology
noncomputable section
namespace CaterpillarTwins.Refined

def ratio (n : ℕ) := (f n : ℝ) / ((n : ℝ)^((2:ℝ)/3))
def lo (t : ℕ) := ((2:ℝ) + 10 * (t:ℝ)⁻¹) ^ ((-2:ℝ)/3)
def hi (t : ℕ) := (3 + 12*(t:ℝ)⁻¹)*(1 + (t:ℝ)⁻¹)^2/2

lemma ratio_cube (n : ℕ) : (ratio n)^3 = (f n : ℝ)^3/(n : ℝ)^2 := by
  unfold ratio
  rw [div_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma lo_cube (t : ℕ) (ht : 1 ≤ t) : lo t ^ 3 = (t : ℝ)^2/(2*t+10)^2 := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  unfold lo
  rw [← Real.rpow_mul_natCast (by positivity),show ((-2:ℝ)/3)*(↑(3:ℕ):ℝ) = -(↑(2:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_natCast]
  field_simp

lemma hi_eq (t : ℕ) (ht : 1 ≤ t) : hi t =
    ((3*(t:ℝ)+12)*(t+1)^2)/(2*t^3) := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  unfold hi
  field_simp

theorem comparison (t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, lo t ≤ ratio n ∧ ratio n ≤ hi t := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  filter_upwards [lower_eventually t ht,upper_eventually t ht,eventually_gt_atTop 0] with n hl hu hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ ratio n := by unfold ratio; positivity
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hr
    rw [lo_cube t ht,ratio_cube,div_le_div_iff₀ (by positivity) (by positivity),← mul_pow,mul_comm ((f n:ℝ)^3)]
    exact_mod_cast hl
  · rw [hi_eq t ht]
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [ratio_cube,div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((f n : ℝ)^3),← mul_pow]
    exact_mod_cast hu

theorem asymptotic_coefficients :
    (2:ℝ)^((-2:ℝ)/3) ≤ liminf ratio atTop ∧
    liminf ratio atTop ≤ limsup ratio atTop ∧ limsup ratio atTop ≤ 3/2 := by
  have h0 : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hL : Tendsto lo atTop (𝓝 ((2:ℝ)^((-2:ℝ)/3))) := by
    have h : Tendsto (fun t : ℕ => 2+10*(t:ℝ)⁻¹) atTop (𝓝 2) := by
      simpa using (h0.const_mul 10).const_add 2
    exact h.rpow_const (Or.inl (by norm_num))
  have hU : Tendsto hi atTop (𝓝 (3/2)) := by
    unfold hi
    simpa using (((h0.const_mul 12).const_add 3).mul ((h0.const_add 1).pow 2)).div_const 2
  have hs := comparison 1 le_rfl
  have hl := hs.mono (fun _ h => h.1)
  have hu := hs.mono (fun _ h => h.2)
  refine ⟨le_of_tendsto hL ?_,liminf_le_limsup (isBoundedUnder_of_eventually_le hu)
    (isBoundedUnder_of_eventually_ge hl),ge_of_tendsto hU ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hu)
      ((comparison t ht).mono (fun _ h => h.1))
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hl)
      ((comparison t ht).mono (fun _ h => h.2))
end CaterpillarTwins.Refined
#print axioms CaterpillarTwins.Refined.asymptotic_coefficients
