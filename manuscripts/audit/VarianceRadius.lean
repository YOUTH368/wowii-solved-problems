import Positive
open MeasureTheory Set Metric VarianceDGeFive DistanceVarianceSet VarianceCut
open scoped ENNReal
noncomputable section
namespace ShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "d" => Module.finrank ℝ E
local notation "vol" => (volume : Measure E)
local notation "ω" => (volume : Measure E) (ball 0 1)
def outer (k : ℕ) (t : ℝ) := (1-t^k)^(-((k : ℝ)⁻¹))
def innerR (k : ℕ) (t : ℝ) := t * outer k t

theorem radii {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < innerR k t ∧ innerR k t < outer k t ∧ outer k t ^ k - innerR k t ^ k = 1 := by
  have hu : 0 < 1-t^k := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 hk.ne')
  have hb : 0 < outer k t := Real.rpow_pos_of_pos hu _
  have hv : outer k t ^ k = (1-t^k)⁻¹ := by
    rw [outer,← Real.rpow_mul_natCast hu.le, neg_mul, inv_mul_cancel₀ (by positivity)]
    exact Real.rpow_neg_one _
  refine ⟨mul_pos ht.1 hb,mul_lt_of_lt_one_left hb ht.2,?_⟩
  rw [innerR,mul_pow,hv]
  field_simp

theorem unique_radii {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : b^k - a^k = 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, innerR k t = a ∧ outer k t = b := by
  have hb := ha.trans hab
  have ht : a/b ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha hb,(div_lt_one hb).mpr hab⟩
  obtain ⟨h1,h2,h3⟩ := radii hk ht
  have h4 : 0 < 1-(a/b)^k := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 hk.ne')
  have he : outer k (a/b)^k = b^k := by
    apply mul_left_cancel₀ h4.ne'
    rw [innerR,mul_pow] at h3
    rw [sub_mul,one_mul,h3,sub_mul,one_mul,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'),hv]
  have hh := (pow_left_inj₀ (h1.trans h2).le hb.le hk.ne').mp he
  exact ⟨_,ht,by rw [innerR,hh,div_mul_cancel₀ _ hb.ne'],hh⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma region {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    shell (E := E) (a^2) (b^2) = closedBall 0 b \ ball 0 a := by
  ext x
  simp only [shell,mem_ofPred_eq,mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,not_lt]
  rw [sq_le_sq₀ ha.le (norm_nonneg _),sq_le_sq₀ (norm_nonneg _) (ha.trans hab).le,and_comm]

theorem volume_identity {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    vol (shell (E := E) (a^2) (b^2)) = ω ↔ b^d - a^d = 1 := by
  have hb := ha.trans hab
  have sub : ball (0:E) a ⊆ closedBall 0 b := (ball_subset_ball hab.le).trans ball_subset_closedBall
  have ce : vol (closedBall 0 b) = vol (ball 0 b) := by
    simpa using congrArg (fun m : Measure E => m univ) (sphere_closedBall_restrict_eq_ball b)
  have fin : vol (closedBall 0 b \ ball 0 a) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset (by rw [ce]; exact measure_ball_lt_top.ne)
  have hp : 0 < (ω).toReal := ENNReal.toReal_pos unit_volume_pos.ne' unit_volume_lt_top.ne
  rw [region ha hab,← ENNReal.toReal_eq_toReal_iff' fin unit_volume_lt_top.ne,
    ← measureReal_def,measureReal_sdiff sub isOpen_ball.measurableSet (by rw [ce]; exact measure_ball_lt_top.ne),
    measureReal_def,measureReal_def,ce,volume_ball_scale hb,volume_ball_scale ha,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),← sub_mul]
  exact ⟨fun h => mul_right_cancel₀ hp.ne' (h.trans (one_mul _).symm),fun h => by rw [h,one_mul]⟩

theorem normalized_shell (a b : ℝ) (ha : 0 < a) (hab : a < b) (hv : b^d-a^d = 1) :
    CenteredCappedLaw (unitCap E) (uniformOn ω (shell (E := E) (a^2) (b^2))) := by
  apply symmetric_cap_restrict_feasible (unitCap E) _ (shell_measurable _ _) b
  · intro x hx
    exact (sq_le_sq₀ (norm_nonneg _) (ha.trans hab).le).mp hx.2
  · intro x; simp [shell]
  · rw [Measure.smul_apply,smul_eq_mul,(volume_identity ha hab).mpr hv]
    exact ENNReal.inv_mul_cancel unit_volume_pos.ne' unit_volume_lt_top.ne

theorem ball_second {b : ℝ} (hb : 0 < b) :
    (∫ z : E in ball 0 b, ‖z‖^2) = d * (ω).toReal * (b^(d+2) / ((d:ℝ)+2)) := by
  have hd : 0 < d := Module.finrank_pos
  rw [weighted_radial_ball_integral (fun r => r^2) hb.le]
  simp_rw [← pow_add, show d - 1 + 2 = d+1 by omega]
  rw [integral_pow,measureReal_def]
  norm_num
  left
  ring

theorem shell_second {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ z : E, ‖z‖^2 ∂uniformOn ω (shell (E := E) (a^2) (b^2))) =
      (d:ℝ)/((d:ℝ)+2) * (b^(d+2) - a^(d+2)) := by
  have hb := ha.trans hab
  have sub : ball (0:E) a ⊆ closedBall 0 b := (ball_subset_ball hab.le).trans ball_subset_closedBall
  have hi : IntegrableOn (fun x : E => ‖x‖^2) (closedBall 0 b) volume :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hp : 0 < (ω).toReal := ENNReal.toReal_pos unit_volume_pos.ne' unit_volume_lt_top.ne
  rw [uniformOn,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    region ha hab,setIntegral_sdiff isOpen_ball.measurableSet hi sub,
    sphere_closedBall_restrict_eq_ball,ball_second hb,ball_second ha]
  field_simp
end ShellReduction
