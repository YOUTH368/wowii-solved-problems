import Dim9AngularMean
import Dim7Normalized
import Dim9Scalar
import GeFiveAll
open MeasureTheory Set Filter Metric intervalIntegral
open scoped ENNReal Interval
noncomputable section
set_option maxHeartbeats 1000000

namespace VarianceDNine
open DistanceVariancePolar VarianceCut

theorem shell_second_moment_nine {u : ℝ} (hu : 0 < u) :
    let R := (u+1)^((9:ℝ)⁻¹)
    let a := u^((9:ℝ)⁻¹)
    (∫ x : Space, ‖x‖^2 ∂volumeShellMeasure Space u (u+1)) = 9/11*(R^11-a^11) := by
  intro R a
  rw [integral_shell_volumeCoordinate_continuous Space hu.le (by linarith : u ≤ u+1)
    _ (by fun_prop),finrank_space]
  have hSphere := sphereLaw_probability Space
  let _ := hSphere
  have he : (∫ s : ℝ in u..u+1, ∫ ω : sphere (0:Space) 1,
        ‖s^((9:ℝ)⁻¹) • ω.1‖^2 ∂sphereLaw Space) =
      ∫ s : ℝ in u..u+1, s^(2/9:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : u≤u+1)] at hs
    have hs₀ := hu.le.trans hs.1
    have he' (ω : sphere (0:Space) 1) : ‖s^((9:ℝ)⁻¹) • ω.1‖^2 = s^(2/9:ℝ) := by
      rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hs₀ _),← Real.rpow_mul_natCast hs₀]
      congr 1
      norm_num
    simp only [he',MeasureTheory.integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ s : ℝ in u..u+1, ∫ ω : sphere (0:Space) 1,
    ‖s^((9:ℝ)⁻¹) • ω.1‖^2 ∂sphereLaw Space) = _
  rw [he,integral_rpow (Or.inl (by norm_num : (-1:ℝ)<2/9))]
  have h9 (x : ℝ) (hx : 0 ≤ x) : x^(2/9+1:ℝ)=(x^((9:ℝ)⁻¹))^11 := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    norm_num
  rw [h9 _ (by positivity),h9 _ hu.le]
  unfold R a
  ring

noncomputable def normalizedRadiusRatio (u : ℝ) : ℝ :=
  u^((9:ℝ)⁻¹)/(u+1)^((9:ℝ)⁻¹)

theorem normalizedRadiusRatio_mem {u : ℝ} (hu : 0 < u) : normalizedRadiusRatio u ∈ Ioo (0:ℝ) 1 := by
  unfold normalizedRadiusRatio
  have hR : 0 < (u+1)^((9:ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  exact ⟨div_pos (Real.rpow_pos_of_pos hu _) hR,
    (div_lt_one hR).mpr (Real.rpow_lt_rpow hu.le (by linarith) (by norm_num))⟩

theorem radiusRatio_pow {u : ℝ} (hu : 0 < u) :
    (normalizedRadiusRatio u)^9 = u/(u+1) := by
  unfold normalizedRadiusRatio
  have hu' : (u^((9:ℝ)⁻¹))^9=u := Real.rpow_inv_natCast_pow hu.le (by decide)
  have hU : ((u+1)^((9:ℝ)⁻¹))^9=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  rw [div_pow,hu',hU]

theorem normalizedRadiusRatio_surjOn {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ u > 0, normalizedRadiusRatio u=t := by
  have hq : 0 < 1-t^9 := by
    have h : t^9 < (1:ℝ)^9 := pow_lt_pow_left₀ ht.2 ht.1.le (by decide)
    simpa only [one_pow,sub_pos] using h
  let u := t^9/(1-t^9)
  have hu : 0 < u := div_pos (pow_pos ht.1 _) hq
  refine ⟨u,hu,?_⟩
  apply (pow_left_inj₀ (normalizedRadiusRatio_mem hu).1.le ht.1.le (by decide : (9:ℕ)≠0)).mp
  rw [radiusRatio_pow hu]
  unfold u
  field_simp [hq.ne']
  ring

theorem shell_variance_explicit_nine {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure Space u (u+1)) =
      shellVarianceScalarNine (normalizedRadiusRatio u) := by
  let μ := volumeShellMeasure Space u (u+1)
  let R := (u+1)^((9:ℝ)⁻¹)
  let a := u^((9:ℝ)⁻¹)
  let t := normalizedRadiusRatio u
  let Q := 1-t^9
  have ht : t ∈ Ioo (0:ℝ) 1 := normalizedRadiusRatio_mem hu
  have htR : t=a/R := rfl
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hQ : 0 < Q := by
    unfold Q
    apply sub_pos.mpr
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (9:ℕ) ≠ 0)
  have hR6 : R^9=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hQinv : Q*(u+1)=1 := by
    unfold Q t
    rw [radiusRatio_pow hu]
    field_simp
    ring
  have hRQ : R^9=Q⁻¹ := by
    rw [hR6,← one_div]
    exact (eq_div_iff hQ.ne').mpr (by linarith only [hQinv])
  have heMean : innerSpaceMean μ μ=R*meanNumeratorNine t/(Q^2) := by
    have h := shell_mean_explicit_nine hu
    change innerSpaceMean μ μ=R^19*meanNumeratorNine t at h
    rw [h,show R^19=R*(R^9)^2 by ring,hRQ,inv_pow]
    ring
  have hQ₂ : R^11-a^11=R^2*(1-t^11)/Q := by
    have H : R^11-a^11=R^2*R^9*(1-t^11) := by
      rw [htR]
      field_simp [hR.ne']
    rw [H,hRQ]
    ring
  have hRq : R^2=Q^(-(2/9):ℝ) := by
    have H : u+1=Q⁻¹ := hR6.symm.trans hRQ
    unfold R
    rw [H,← Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le),Real.inv_rpow hQ.le,← Real.rpow_neg hQ.le]
    congr 1
    norm_num
  have hfour : Q^(-4:ℝ)=(Q^(4:ℕ))⁻¹ := by
    rw [Real.rpow_neg hQ.le,show Q^(4:ℝ)=Q^(4:ℕ) from Real.rpow_natCast Q 4]
  have hpow : Q^(-38/9:ℝ)=Q^(-(2/9):ℝ)/(Q^4) := by
    rw [show (-38/9:ℝ)=-(2/9)+(-4) by norm_num,Real.rpow_add hQ,hfour]
    exact (div_eq_mul_inv _ _).symm
  have hSecond := shell_second_moment_nine hu
  change (∫ x : Space, ‖x‖^2 ∂μ)=9/11*(R^11-a^11) at hSecond
  have hLaw := volumeShellMeasure_one_centered Space hu.le
  rw [← hLaw.objective_eq]
  unfold shellVarianceScalarNine
  change 2*(∫ x : Space, ‖x‖^2 ∂μ)-(innerSpaceMean μ μ)^2 =
    shellVarianceNumeratorNine t * Q^(-38/9:ℝ)
  rw [hSecond,hQ₂,heMean,div_pow,mul_pow,hRq,hpow]
  unfold shellVarianceNumeratorNine
  change _ = ((18/11)*(1-t^11)*Q^3-(meanNumeratorNine t)^2)*(Q^(-(2/9):ℝ)/Q^4)
  field_simp [hQ.ne']
  ring


#print axioms shell_variance_explicit_nine
open VarianceDGeFive

noncomputable def optimalRatioNine : ℝ := Classical.choose shell_derivative_polynomial_unique_root_bracket

theorem optimalRatioNine_bracket :
    optimalRatioNine ∈ Ioo (67609820/100000000:ℝ) (67609821/100000000) :=
  (Classical.choose_spec shell_derivative_polynomial_unique_root_bracket).1

theorem optimalRatioNine_range : optimalRatioNine ∈ Ioo (0:ℝ) 1 :=
  ⟨(by norm_num : (0:ℝ)<67609820/100000000).trans optimalRatioNine_bracket.1,
    optimalRatioNine_bracket.2.trans (by norm_num)⟩

theorem radiusRatio_injOn : Set.InjOn normalizedRadiusRatio (Ioi (0:ℝ)) := by
  intro u hu v hv he
  have h := congrArg (fun x : ℝ => x^9) he
  rw [radiusRatio_pow (show 0 < u from hu),radiusRatio_pow (show 0 < v from hv)] at h
  have hu1 : 0 < u+1 := by change 0<u at hu; positivity
  have hv1 : 0 < v+1 := by change 0<v at hv; positivity
  have h' := (div_eq_div_iff hu1.ne' hv1.ne').mp h
  linarith only [h']

theorem nine_centered_minimizer_optimal_ratio {μ : Measure Space}
    (hμ : CenteredCappedLaw (unitCap Space) μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    ∃ u > 0, μ=volumeShellMeasure Space u (u+1) ∧ normalizedRadiusRatio u=optimalRatioNine ∧
      pairDistanceVariance μ=shellVarianceScalarNine optimalRatioNine := by
  obtain ⟨u,hu,he⟩ := VarianceDSeven.centered_normalized_shell_exists Space hμ hmin (by rw [finrank_space]; decide)
  have ht := normalizedRadiusRatio_mem hu
  have hmin' : IsMinOn shellVarianceScalarNine (Ioo (0:ℝ) 1) (normalizedRadiusRatio u) := by
    intro t ht'
    obtain ⟨v,hv,hv'⟩ := normalizedRadiusRatio_surjOn ht'
    change shellVarianceScalarNine (normalizedRadiusRatio u) ≤ shellVarianceScalarNine t
    rw [← hv',← shell_variance_explicit_nine hu,← shell_variance_explicit_nine hv,← he]
    exact hmin _ (volumeShellMeasure_one_centered Space hv.le)
  have hs : deriv shellVarianceScalarNine (normalizedRadiusRatio u)=0 :=
    (hmin'.isLocalMin (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
  have hp := (shellVarianceScalarNine_deriv_eq_zero_iff ht).mp hs
  have heR := (Classical.choose_spec shell_derivative_polynomial_unique_root_bracket).2.2 _ ht hp
  refine ⟨u,hu,he,heR,?_⟩
  change normalizedRadiusRatio u = optimalRatioNine at heR
  rw [he,shell_variance_explicit_nine hu,heR]

theorem unique_centered_normalized_minimizer_nine :
    ∃! μ : Measure Space, CenteredCappedLaw (unitCap Space) μ ∧
      ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨μ,hμ,hmin⟩ := exists_centered_capped_minimizer
    (show 0 < Module.finrank ℝ Space by rw [finrank_space]; decide)
    (unitCap_lt_top (Space:=Space)) (unitCap_ne_zero (Space:=Space))
  refine ⟨μ,⟨hμ,hmin⟩,?_⟩
  intro ν hν
  obtain ⟨u,hu,he,htu,_⟩ := nine_centered_minimizer_optimal_ratio hμ hmin
  obtain ⟨v,hv,hf,htv,_⟩ := nine_centered_minimizer_optimal_ratio hν.1 hν.2
  have huv : v=u := radiusRatio_injOn hv hu (htv.trans htu.symm)
  rw [hf,he,huv]

#print axioms nine_centered_minimizer_optimal_ratio
#print axioms unique_centered_normalized_minimizer_nine
end VarianceDNine

