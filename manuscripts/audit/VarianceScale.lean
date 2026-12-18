import VarianceScalar
open MeasureTheory Set Metric VarianceDGeFive DistanceVarianceSet VarianceCut
open scoped ENNReal
noncomputable section
namespace ShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "d" => Module.finrank ℝ E
local notation "ω" => (volume : Measure E) (ball 0 1)

omit [Nontrivial E] in
theorem dilated_minimum {c : ℝ≥0∞} {μ : Measure E} (hμ : CenteredCappedLaw c μ)
    (hm : ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν)
    {r : ℝ} (hr : 0 < r) :
    ∀ ν : Measure E, CenteredCappedLaw (c*(ENNReal.ofReal (r^d))⁻¹) ν →
      pairDistanceVariance (μ.map (fun x => r • x)) ≤ pairDistanceVariance ν := by
  intro ν hν
  let :=  hμ.probability
  let :=  hν.probability
  have h := ballLaw_dilate_centeredCap hν (inv_pos.mpr hr)
  rw [inv_pow,ENNReal.ofReal_inv_of_pos (pow_pos hr _),inv_inv,mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' ENNReal.ofReal_ne_top,
    mul_one] at h
  have hh := hm _ h
  rw [pairDistanceVariance_map_positive_smul _ (inv_pos.mpr hr), inv_pow] at hh
  rw [pairDistanceVariance_map_positive_smul _ hr]
  exact (le_inv_mul_iff₀ (sq_pos_of_pos hr)).mp hh

omit [Nontrivial E] in
theorem cap_to_region {v : ℝ≥0∞} (hv : v ≠ 0) (ht : v ≠ ∞)
    (hd : 5 ≤ d) {μ : Measure E} (hμ : CenteredCappedLaw v⁻¹ μ)
    (hm : ∀ ν : Measure E, CenteredCappedLaw v⁻¹ ν → pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    IsLeast {z : ℝ≥0∞ | ∃ S : Set E, MeasurableSet S ∧ (volume : Measure E) S = v ∧
      z = pairEvariance (uniformOn v S)} (ENNReal.ofReal (pairDistanceVariance μ)) := by
  obtain ⟨a,b,ha,hab,he⟩ := centered_minimizer_shell_positive_hole_dim_ge_five
    (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)) (ENNReal.inv_ne_zero.mpr ht) hμ hm hd
  have he' : μ = uniformOn v (shell a b) := he
  let :=  hμ.probability
  constructor
  · have hu := measure_univ (μ := μ)
    rw [he',uniformOn,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] at hu
    have h := congrArg (fun z : ℝ≥0∞ => v*z) hu
    simp only [← mul_assoc,ENNReal.mul_inv_cancel hv ht,one_mul,mul_one] at h
    refine ⟨shell a b,shell_measurable _ _,h,?_⟩
    rw [← he',pairEvariance_eq,if_pos ((second_iff_pair_second μ).mp hμ.h₂)]
    rfl
  · rintro z ⟨S,hS,hvS,rfl⟩
    obtain ⟨i,j,_,_,hB,hopt⟩ :=
      (prescribed_volume_dim_ge_five_positive_hole_evariance_minimizer_and_all_optima
        (E := E) v hv ht hd).1
    apply le_trans _ (hopt S hS hvS)
    have hb : CenteredCappedLaw v⁻¹ (uniformOn v (shell (E := E) i j)) := by
      apply symmetric_cap_restrict_feasible _ _ hB.1 (Real.sqrt j)
      · exact fun x hx => Real.le_sqrt_of_sq_le hx.2
      · intro x; simp [shell]
      · rw [Measure.smul_apply,smul_eq_mul,hB.2.1,ENNReal.inv_mul_cancel hv ht]
    let :=  hb.probability
    rw [pairEvariance_eq,if_pos hB.2.2]
    exact ENNReal.ofReal_le_ofReal (hm _ hb)

theorem sharp_at_volume (hd : 5 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : IsMinOn (objective E) (Ioo 0 1) t) (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    IsLeast {z : ℝ≥0∞ | ∃ S : Set E, MeasurableSet S ∧ (volume : Measure E) S = v ∧
      z = pairEvariance (uniformOn v S)}
      (ENNReal.ofReal ((ω).toReal ^ ((-2:ℝ)/d) * objective E t * v.toReal ^ ((2:ℝ)/d))) := by
  let r := (v.toReal/(ω).toReal)^((d:ℝ)⁻¹)
  have hp : 0 < (ω).toReal := ENNReal.toReal_pos unit_volume_pos.ne' unit_volume_lt_top.ne
  have vp := ENNReal.toReal_pos hv hvt
  have hr : 0 < r := by unfold r; positivity
  have hd0 : d ≠ 0 := by omega
  have hdil : unitCap E * (ENNReal.ofReal (r^d))⁻¹ = v⁻¹ := by
    rw [show r^d = v.toReal/(ω).toReal from Real.rpow_inv_natCast_pow (by positivity) hd0,
      ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_toReal hvt,ENNReal.ofReal_toReal unit_volume_lt_top.ne,
      unitCap,← ENNReal.mul_inv (.inl unit_volume_pos.ne') (.inl unit_volume_lt_top.ne),div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel unit_volume_pos.ne'
        unit_volume_lt_top.ne,mul_one]
  have hc := feasible_ratio (E := E) ht
  have hmin (ν : Measure E) (hν : CenteredCappedLaw (unitCap E) ν) :
      pairDistanceVariance (law E t) ≤ pairDistanceVariance ν := by
    obtain ⟨s,hs,_,h⟩ := scalar_minimum hd
    rw [scalar_identity ht]
    exact (hm hs).trans (h ν hν)
  have hc' := ballLaw_dilate_centeredCap hc hr
  have hm' := dilated_minimum hc hmin hr
  rw [hdil] at hc' hm'
  have h := cap_to_region hv hvt hd hc' hm'
  let :=  hc.probability
  rw [pairDistanceVariance_map_positive_smul _ hr,scalar_identity ht] at h
  have hval : r^2 = v.toReal ^ ((2:ℝ)/d) * (ω).toReal ^ ((-2:ℝ)/d) := by
    rw [show (-2:ℝ)/d = -(2/(d:ℝ)) by ring,Real.rpow_neg hp.le,
      ← div_eq_mul_inv,← Real.div_rpow vp.le hp.le]
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rwa [hval,mul_assoc,mul_comm (v.toReal ^ ((2:ℝ)/d))] at h
end ShellReduction
