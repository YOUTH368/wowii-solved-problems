import TreesLimits
import TreesUpper
import TreesLower
open Filter CaterpillarTwins CaterpillarTwins.Refined CaterpillarTwins.Rulers
noncomputable section
namespace PaperTrees

theorem real_lower {s M : ℕ} (w : Fin s → ℕ) (hs : 0 < s)
    (h : ¬ hasTwins (cat w) (M+1)) :
    ((s + ∑ i, w i : ℕ) : ℝ) ≤ 2*(M+1)*Real.sqrt M + 5*M + 3 := by
  let D := (s + ∑ i, w i) - (5*M+3)
  have hd : (D:ℝ)^2 ≤ 4*M*((M:ℝ)+1)^2 := by exact_mod_cast strong_lower_bound w hs h
  have hu : (D:ℝ) ≤ 2*(M+1)*Real.sqrt M := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  have hn : s + ∑ i, w i ≤ D + 5*M + 3 := by unfold D; omega
  have hh : ((s + ∑ i, w i : ℕ) : ℝ) ≤ (D:ℝ)+5*M+3 := by exact_mod_cast hn
  linarith

theorem both_bounds {s d m : ℕ} {w : Fin s → ℕ} (hw : ∀ i, w i ≤ d)
    (hr : Ruler w) (h : hasTwins (cat w) m) (hs : 0 < s) :
    m ≤ s+d+1 ∧ (m:ℝ) ≤ ((s:ℝ)-1)/2 + d + 2 := by
  have hu := ruler_upper hw hr h
  have hh : 2*(m:ℝ) ≤ s + 2*(d:ℝ) + 3 := by exact_mod_cast hu
  exact ⟨by omega, by linarith⟩

theorem order_bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ n : ℕ in atTop, a*(n:ℝ)^((2:ℝ)/3) ≤ (f n:ℝ) ∧ (f n:ℝ) ≤ b*(n:ℝ)^((2:ℝ)/3) := by
  refine ⟨lo 1,hi 1,by unfold lo; positivity,by unfold hi; positivity,?_⟩
  filter_upwards [comparison 1 le_rfl,eventually_gt_atTop 0] with n h hn
  have hp : 0 < (n:ℝ)^((2:ℝ)/3) := by positivity
  exact ⟨(le_div_iff₀ hp).mp h.1,(div_le_iff₀ hp).mp h.2⟩
end PaperTrees
