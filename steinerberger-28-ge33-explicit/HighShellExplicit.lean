
import MiddleBorel
import UniqueDGe33Final

namespace VarianceHighExplicit
open Set Filter MeasureTheory Metric VarianceCut VarianceDGeFive DistanceVariancePolar
  VarianceRadialSeries VarianceShellSeries VarianceMiddleBorel DistanceVarianceSet
open scoped ENNReal Topology
noncomputable section

def highVarianceSeries (d : ℕ) (t : ℝ) : ℝ :=
  shellVarianceScalar d
    (GenericAngularODE.angularCoeff (VarianceAngularSeries.sphereExponent (d-1))) t

def highVolumeOfRatio (d : ℕ) (t : ℝ) : ℝ := t^d/(1-t^d)

theorem high_ratio_power_lt_one {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    t^d < 1 := by
  simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne'

theorem high_volumeOfRatio_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < highVolumeOfRatio d t :=
  div_pos (pow_pos ht.1 _) (sub_pos.mpr (high_ratio_power_lt_one hd ht))

theorem high_volumeOfRatio_leftInverse {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 < u) :
    highVolumeOfRatio d (normalizedRatio d u) = u := by
  unfold highVolumeOfRatio
  rw [normalizedRatio_pow hd hu.le]
  have hp : u+1 ≠ 0 := by positivity
  rw [show 1-u/(u+1)=1/(u+1) by field_simp [hp]; ring]
  field_simp [hp]

theorem high_volumeOfRatio_rightInverse {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    normalizedRatio d (highVolumeOfRatio d t) = t := by
  obtain ⟨u,hu,he⟩ := normalizedRatio_surjOn hd ht
  rw [← he,high_volumeOfRatio_leftInverse hd hu]

theorem high_volumeOfRatio_hasDerivAt {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (highVolumeOfRatio d) ((d:ℝ)*t^(d-1)/(1-t^d)^2) t := by
  have hQ : 1-t^d ≠ 0 := (sub_pos.mpr (high_ratio_power_lt_one hd ht)).ne'
  have hA := (hasDerivAt_id t).pow d
  have hB := (hasDerivAt_const t (1:ℝ)).sub hA
  have h := hA.div hB hQ
  convert h using 1 <;> try rfl
  simp only [id_eq,mul_one,zero_sub]
  congr 1
  change (d:ℝ)*t^(d-1) =
    (d:ℝ)*t^(d-1)*(1-t^d)-t^d*(-((d:ℝ)*t^(d-1)))
  ring

section Ambient
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem high_actual_shell_variance {d : ℕ} (hd : 3 ≤ d) (hdE : Module.finrank ℝ E=d)
    {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure E u (u+1)) =
      highVarianceSeries d (normalizedRatio d u) := by
  let n := d-1
  have hn : n+1=d := by dsimp [n]; omega
  have h := actual_shell_variance_explicit_ambient (E:=E) (n:=n) (by dsimp [n]; omega)
    (hdE.trans hn.symm) hu
  unfold highVarianceSeries
  rwa [hn] at h

theorem high_series_is_reparametrized {d : ℕ} (hd : 3 ≤ d) (hdE : Module.finrank ℝ E=d)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    highVarianceSeries d t = scalarShellVar E (highVolumeOfRatio d t) := by
  have h₀ : 0 < d := by omega
  have hu := high_volumeOfRatio_pos h₀ ht
  rw [← shell_variance_eq E hu.le,high_actual_shell_variance E hd hdE hu,
    high_volumeOfRatio_rightInverse h₀ ht]

theorem high_series_hasDerivAt {d : ℕ} (hd : 3 ≤ d) (hdE : Module.finrank ℝ E=d)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (highVarianceSeries d)
      (deriv (scalarShellVar E) (highVolumeOfRatio d t) *
        ((d:ℝ)*t^(d-1)/(1-t^d)^2)) t := by
  have h₀ : 0 < d := by omega
  have hEq : highVarianceSeries d =ᶠ[𝓝 t] (scalarShellVar E ∘ highVolumeOfRatio d) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact high_series_is_reparametrized E hd hdE hx
  have hS := (scalarShellVar_hasDerivAt E (highVolumeOfRatio d t)).differentiableAt.hasDerivAt
  exact (hS.comp t (high_volumeOfRatio_hasDerivAt h₀ ht)).congr_of_eventuallyEq hEq

theorem high_series_stationary_iff {d : ℕ} (hd : 3 ≤ d) (hdE : Module.finrank ℝ E=d)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (highVarianceSeries d) t=0 ↔ deriv (scalarShellVar E) (highVolumeOfRatio d t)=0 := by
  have h₀ : 0 < d := by omega
  have hd' : (0:ℝ)<d := by exact_mod_cast h₀
  have hpos : 0 < (d:ℝ)*t^(d-1)/(1-t^d)^2 :=
    div_pos (mul_pos hd' (pow_pos ht.1 _)) (sq_pos_of_pos (sub_pos.mpr (high_ratio_power_lt_one h₀ ht)))
  rw [(high_series_hasDerivAt E hd hdE ht).deriv,mul_eq_zero]
  exact or_iff_left hpos.ne'

theorem high_unique_stationary_ratio {d : ℕ} (hd : 33 ≤ d) (hdE : Module.finrank ℝ E=d) :
    ∃! t : ℝ, t ∈ Ioo 0 1 ∧ deriv (highVarianceSeries d) t=0 := by
  have h₀ : 0<d := by omega
  have h₃ : 3≤d := by omega
  have h_dim : 33 ≤ Module.finrank ℝ E := hdE.symm ▸ hd
  obtain ⟨u,⟨hu,huz,_⟩,_⟩ := unique_positive_stationary_shell_parameter_dim_ge33 E h_dim
  let t := normalizedRatio d u
  have ht : t ∈ Ioo 0 1 := normalizedRatio_mem h₀ hu
  have hleft : highVolumeOfRatio d t = u := high_volumeOfRatio_leftInverse h₀ hu
  have hz := (high_series_stationary_iff E h₃ hdE ht).mpr (hleft.symm ▸ huz)
  refine ⟨t,⟨ht,hz⟩,?_⟩
  intro s hs
  have hv := high_volumeOfRatio_pos h₀ hs.1
  have hs' := (high_series_stationary_iff E h₃ hdE hs.1).mp hs.2
  have heq : highVolumeOfRatio d s=u := uniqueStationary_of_eventual_strict E
    (fun w hw hz => shell_stationary_strict_local_dim_ge33 E hw h_dim hz) ⟨hv,hs'⟩ ⟨hu,huz⟩
  rw [← high_volumeOfRatio_rightInverse h₀ hs.1,heq]

theorem high_stationary_ratio_minimizes {d : ℕ} (hd : 33 ≤ d) (hdE : Module.finrank ℝ E=d)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hz : deriv (highVarianceSeries d) t=0) :
    IsMinOn (highVarianceSeries d) (Ioo 0 1) t := by
  have h₀ : 0<d := by omega
  have h₃ : 3≤d := by omega
  have h_dim : 33 ≤ Module.finrank ℝ E := hdE.symm ▸ hd
  obtain ⟨u,⟨hu,huz,hmin⟩,_⟩ := unique_positive_stationary_shell_parameter_dim_ge33 E h_dim
  have ht' : highVolumeOfRatio d t=u := uniqueStationary_of_eventual_strict E
    (fun w hw hz => shell_stationary_strict_local_dim_ge33 E hw h_dim hz)
    ⟨high_volumeOfRatio_pos h₀ ht,(high_series_stationary_iff E h₃ hdE ht).mp hz⟩ ⟨hu,huz⟩
  intro s hs
  change highVarianceSeries d t ≤ highVarianceSeries d s
  rw [high_series_is_reparametrized E h₃ hdE ht,high_series_is_reparametrized E h₃ hdE hs,ht']
  exact hmin _ (high_volumeOfRatio_pos h₀ hs).le

theorem high_normalized_benchmark {d : ℕ} (hd : 33 ≤ d) (hdE : Module.finrank ℝ E=d) :
    ∃ t ∈ Ioo 0 1, deriv (highVarianceSeries d) t=0 ∧
      (∃! μ : Measure E, NormalizedOpt μ) ∧ NormalizedBenchmark (E:=E) t (highVarianceSeries d t) := by
  have h₀ : 0<d := by omega
  have h₃ : 3≤d := by omega
  have h_dim : 33 ≤ Module.finrank ℝ E := hdE.symm ▸ hd
  obtain ⟨t,⟨ht,hz⟩,hu⟩ := high_unique_stationary_ratio E hd hdE
  refine ⟨t,ht,hz,unique_centered_normalized_minimizer_dim_ge33 E h_dim,?_⟩
  intro μ hμ
  obtain ⟨u,hu₀,he,hstation⟩ := centered_normalized_optimal_shell E hμ.1 hμ.2 (by omega)
  have hrs : normalizedRatio d u ∈ Ioo 0 1 := normalizedRatio_mem h₀ hu₀
  have h : deriv (highVarianceSeries d) (normalizedRatio d u)=0 := by
    apply (high_series_stationary_iff E h₃ hdE hrs).mpr
    rw [high_volumeOfRatio_leftInverse h₀ hu₀]
    exact hstation
  have hRatio := hu _ ⟨hrs,h⟩
  refine ⟨u,hu₀,he,by simpa only [hdE] using hRatio,?_⟩
  rw [he,high_actual_shell_variance E h₃ hdE hu₀,hRatio]

theorem prescribed_volume_high_canonical_shell_evariance_explicit {d : ℕ}
    (hd : 33 ≤ d) (hdE : Module.finrank ℝ E=d)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ t ∈ Ioo 0 1, deriv (highVarianceSeries d) t=0 ∧
      (∀ s ∈ Ioo 0 1, deriv (highVarianceSeries d) s=0 → s=t) ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = t ∧
        pairEvariance (uniformOn v (shell (E:=E) a b)) =
          ENNReal.ofReal (sharpConstant (E:=E) (highVarianceSeries d t) * v.toReal^(2/(d:ℝ))) ∧
        SetCompetitor v (shell (E:=E) a b) ∧
        (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
          pairEvariance (uniformOn v (shell (E:=E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
        (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
          (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
            pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
          (∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' shell a b) ∧
          ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨t,ht,hz,hU,hBench⟩ := high_normalized_benchmark E hd hdE
  obtain ⟨s,_,hUnique⟩ := high_unique_stationary_ratio E hd hdE
  refine ⟨t,ht,hz,fun x hx hzx => (hUnique x ⟨hx,hzx⟩).trans (hUnique t ⟨ht,hz⟩).symm,?_⟩
  simpa only [hdE] using
    (prescribed_volume_canonical_shell_evariance (by omega : 5 ≤ Module.finrank ℝ E) hU hBench v hv hvt)

end Ambient

#print axioms high_volumeOfRatio_hasDerivAt
#print axioms high_series_hasDerivAt
#print axioms high_unique_stationary_ratio
#print axioms high_stationary_ratio_minimizes
#print axioms prescribed_volume_high_canonical_shell_evariance_explicit
end
end VarianceHighExplicit
