import MiddleEvenErrors
import MiddleEvenHighCutoff

namespace VarianceShellSeries
open Set Filter MeasureTheory Metric VarianceCut VarianceDGeFive DistanceVariancePolar
  VarianceRadialSeries VarianceShellReduction VarianceMiddleBorel DistanceVarianceSet
  VarianceMiddleEvenCut
open scoped ENNReal
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def middleEvenLeftNumerator (d : ℕ) : ℕ := match d with
  | 10 => 700
  | 12 => 753
  | 14 => 789
  | 16 => 815
  | 18 => 835
  | 20 => 851
  | 22 => 864
  | 24 => 874
  | 26 => 883
  | 28 => 891
  | 30 => 897
  | 32 => 903
  | _ => 0
def middleEvenRightNumerator (d : ℕ) : ℕ := match d with
  | 10 => 728
  | 12 => 781
  | 14 => 818
  | 16 => 844
  | 18 => 864
  | 20 => 880
  | 22 => 893
  | 24 => 903
  | 26 => 912
  | 28 => 920
  | 30 => 926
  | 32 => 932
  | _ => 0

theorem even_actual_has_exact_row {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) :
    ∃ (p : List Int) (K : Int), MiddleZ.exactRow d p K := by
  obtain ⟨k,hk⟩ := he
  have hk' : d=2*k := by omega
  subst d
  have hl : 5 ≤ k := by omega
  have hh : k ≤ 16 := by omega
  interval_cases k
  · exact ⟨_,_,MiddleZ.poly10⟩
  · exact ⟨_,_,MiddleZ.poly12⟩
  · exact ⟨_,_,MiddleZ.poly14⟩
  · exact ⟨_,_,MiddleZ.poly16⟩
  · exact ⟨_,_,MiddleZ.poly18⟩
  · exact ⟨_,_,MiddleZ.poly20⟩
  · exact ⟨_,_,MiddleZ.poly22⟩
  · exact ⟨_,_,MiddleZ.poly24⟩
  · exact ⟨_,_,MiddleZ.poly26⟩
  · exact ⟨_,_,MiddleZ.poly28⟩
  · exact ⟨_,_,MiddleZ.poly30⟩
  · exact ⟨_,_,MiddleZ.poly32⟩

theorem even_actual_station_root {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) :
    (∃! t : ℝ, t ∈ Icc 0 ((middleEvenCutoffNumerator d:ℝ)/1000) ∧ actualEvenStation d t=0) ∧
    ∀ t ∈ Icc 0 ((middleEvenCutoffNumerator d:ℝ)/1000), actualEvenStation d t=0 →
      t ∈ Ioo ((middleEvenLeftNumerator d:ℝ)/1000) ((middleEvenRightNumerator d:ℝ)/1000) := by
  obtain ⟨p,K,hp⟩ := even_actual_has_exact_row hlo hhi he
  have hPoly := qev_fTrunc_eq_station (show 0<d by omega) he hp
  have hC := actualEvenStation_continuousOn hlo hhi he
  have hF (t : ℝ) (ht : t ∈ Icc 0 1) :
      |actualEvenStation d t-MiddleZ.qev (MiddleZ.fTrunc d) t| ≤ 1/1000 := by
    rw [hPoly]
    exact (even_station_series_bounds hlo hhi he ht).1
  have hD (t : ℝ) (ht : t ∈ Ioo 0 1) :
      |deriv (actualEvenStation d) t-deriv (MiddleZ.qev (MiddleZ.fTrunc d)) t| ≤ 1/1000 := by
    rw [hPoly]
    exact (even_station_series_bounds hlo hhi he ⟨ht.1.le,ht.2.le⟩).2 ht
  obtain ⟨k,hk⟩ := he
  have hk' : d=2*k := by omega
  subst d
  have hl : 5 ≤ k := by omega
  have hh : k ≤ 16 := by omega
  interval_cases k
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root10 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root12 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root14 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root16 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root18 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root20 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root22 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root24 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root26 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root28 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root30 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))
  · simpa only [middleEvenCutoffNumerator,middleEvenLeftNumerator,middleEvenRightNumerator,Nat.cast_ofNat] using
      MiddleZ.conditional_station_root32 _ (hC.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
        (fun t ht => hF t (Icc_subset_Icc le_rfl (by norm_num) ht))
        (fun t ht => hD t (Ioo_subset_Ioo (by norm_num) (by norm_num) ht))

theorem actual_even_shell_variance_scalar {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hd : 3 ≤ d) (hdE : Module.finrank ℝ E=d) {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure E u (u+1)) =
      shellVarianceScalar d (evenC d) (normalizedRatio d u) := by
  let n := d-1
  have hn : n+1=d := by dsimp [n]; omega
  have h := actual_shell_variance_explicit_ambient (E:=E) (n:=n) (by dsimp [n]; omega)
    (hdE.trans hn.symm) hu
  have hCoeff : evenC d = GenericAngularODE.angularCoeff (VarianceAngularSeries.sphereExponent n) := by
    funext j
    unfold evenC
    rw [← hn,cast_middle_coef_eq_angular]
  rw [← hCoeff,hn] at h
  exact h

theorem even_normalized_optimal_ratio {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) (hdE : Module.finrank ℝ E=d)
    {μ : Measure E} (hμ : NormalizedOpt μ) :
    ∃ u > 0, μ=volumeShellMeasure E u (u+1) ∧
      normalizedRatio d u ∈ Icc 0 ((middleEvenCutoffNumerator d:ℝ)/1000) ∧
      actualEvenStation d (normalizedRatio d u)=0 ∧
      pairDistanceVariance μ = shellVarianceScalar d (evenC d) (normalizedRatio d u) := by
  let F := shellVarianceScalar d (evenC d)
  obtain ⟨u,hu,heq,ht,hmin,hV⟩ := centered_minimizer_ratio_min E hdE F
    (actual_even_shell_variance_scalar (by omega) hdE) hμ.1 hμ.2 (by omega)
  have hsmall : normalizedRatio d u < (middleEvenCutoffNumerator d:ℝ)/1000 := by
    by_contra! h
    have hbad := even_middle_actual_shell_above_ball hdE he hlo hhi hu.le h
    have hμ₀ := hμ.2 _ (volumeShellMeasure_one_centered E (u:=0) le_rfl)
    rw [heq] at hμ₀
    exact (not_lt_of_ge hμ₀) (by simpa only [zero_add] using hbad)
  have hC := evenCoeffEnvelope_of_dim hlo hhi he
  have hW := seriesW_hasDerivAt (show 0<d by omega) (evenC d) hC.abs_summable
    (fun j _ => nonresonance_of_even he j) ht
  have hStation := shell_station_of_local_min (show 0 < d by omega) (evenC d) (seriesJ d (evenC d))
    ht hW (hmin.isLocalMin (isOpen_Ioo.mem_nhds ht))
  exact ⟨u,hu,heq,⟨ht.1.le,hsmall.le⟩,hStation,hV⟩

theorem middle_even_normalized_benchmark {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) (hdE : Module.finrank ℝ E=d) :
    ∃ t ∈ Ioo ((middleEvenLeftNumerator d:ℝ)/1000) ((middleEvenRightNumerator d:ℝ)/1000),
      actualEvenStation d t=0 ∧ (∃! μ : Measure E, NormalizedOpt μ) ∧
      NormalizedBenchmark (E:=E) t (shellVarianceScalar d (evenC d) t) := by
  have hd : 0 < d := by omega
  obtain ⟨⟨t,⟨ht,hFt⟩,hU⟩,hBracket⟩ := even_actual_station_root hlo hhi he
  obtain ⟨μ, hμ, hM⟩ := exists_centered_capped_minimizer (hdE.symm ▸ hd)
    (unitCap_lt_top (Space:=E)) (unitCap_ne_zero (Space:=E))
  have hμ' : NormalizedOpt μ := ⟨hμ,hM⟩
  have hBench : NormalizedBenchmark (E:=E) t (shellVarianceScalar d (evenC d) t) := by
    intro ν hν
    obtain ⟨u,hu,heq,ht',hF',hV⟩ := even_normalized_optimal_ratio hlo hhi he hdE hν
    have hRatio := hU _ ⟨ht',hF'⟩
    rw [hRatio] at hV
    exact ⟨u,hu,heq,by simpa only [hdE] using hRatio,hV⟩
  refine ⟨t,hBracket t ht hFt,hFt,⟨μ,hμ',?_⟩,hBench⟩
  intro ν hν
  obtain ⟨u,hu,hμu,hRu,_⟩ := hBench μ hμ'
  obtain ⟨v,hv,hνv,hRv,_⟩ := hBench ν hν
  have hEq := normalizedRatio_injOn (hdE.symm ▸ hd) hv hu (hRv.trans hRu.symm)
  rw [hνv,hμu,hEq]

theorem prescribed_volume_middle_even_canonical_shell_evariance {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) (hdE : Module.finrank ℝ E=d)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ t ∈ Ioo ((middleEvenLeftNumerator d:ℝ)/1000) ((middleEvenRightNumerator d:ℝ)/1000),
      actualEvenStation d t=0 ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = t ∧
        pairEvariance (uniformOn v (shell (E:=E) a b)) =
          ENNReal.ofReal (sharpConstant (E:=E) (shellVarianceScalar d (evenC d) t) * v.toReal^(2/(Module.finrank ℝ E:ℝ))) ∧
        SetCompetitor v (shell (E:=E) a b) ∧
        (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
          pairEvariance (uniformOn v (shell (E:=E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
        (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
          (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
            pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
          (∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' shell a b) ∧
          ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨t,ht,htr,hU,hBench⟩ := middle_even_normalized_benchmark (E:=E) hlo hhi he hdE
  exact ⟨t,ht,htr,prescribed_volume_canonical_shell_evariance (by omega) hU hBench v hv hvt⟩

#print axioms even_actual_station_root
#print axioms middle_even_normalized_benchmark
#print axioms prescribed_volume_middle_even_canonical_shell_evariance
end
end VarianceShellSeries
