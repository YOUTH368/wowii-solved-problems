import Dim7AngularMean
import Dim7Scalar
import GeFiveAll
open MeasureTheory Set Filter Metric intervalIntegral
open scoped ENNReal Interval
noncomputable section
set_option maxHeartbeats 1000000

namespace VarianceDSeven
open DistanceVariancePolar VarianceCut

theorem shell_second_moment_seven {u : ℝ} (hu : 0 < u) :
    let R := (u+1)^((7:ℝ)⁻¹)
    let a := u^((7:ℝ)⁻¹)
    (∫ x : Space, ‖x‖^2 ∂volumeShellMeasure Space u (u+1)) = 7/9*(R^9-a^9) := by
  intro R a
  rw [integral_shell_volumeCoordinate_continuous Space hu.le (by linarith : u ≤ u+1)
    _ (by fun_prop),finrank_space]
  have hSphere := sphereLaw_probability Space
  let _ := hSphere
  have he : (∫ s : ℝ in u..u+1, ∫ ω : sphere (0:Space) 1,
        ‖s^((7:ℝ)⁻¹) • ω.1‖^2 ∂sphereLaw Space) =
      ∫ s : ℝ in u..u+1, s^(2/7:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : u≤u+1)] at hs
    have hs₀ := hu.le.trans hs.1
    have he' (ω : sphere (0:Space) 1) : ‖s^((7:ℝ)⁻¹) • ω.1‖^2 = s^(2/7:ℝ) := by
      rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hs₀ _),← Real.rpow_mul_natCast hs₀]
      congr 1
      norm_num
    simp only [he',MeasureTheory.integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ s : ℝ in u..u+1, ∫ ω : sphere (0:Space) 1,
    ‖s^((7:ℝ)⁻¹) • ω.1‖^2 ∂sphereLaw Space) = _
  rw [he,integral_rpow (Or.inl (by norm_num : (-1:ℝ)<2/7))]
  have h9 (x : ℝ) (hx : 0 ≤ x) : x^(2/7+1:ℝ)=(x^((7:ℝ)⁻¹))^9 := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    norm_num
  rw [h9 _ (by positivity),h9 _ hu.le]
  unfold R a
  ring

noncomputable def normalizedRadiusRatio (u : ℝ) : ℝ :=
  u^((7:ℝ)⁻¹)/(u+1)^((7:ℝ)⁻¹)

theorem normalizedRadiusRatio_mem {u : ℝ} (hu : 0 < u) : normalizedRadiusRatio u ∈ Ioo (0:ℝ) 1 := by
  unfold normalizedRadiusRatio
  have hR : 0 < (u+1)^((7:ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  exact ⟨div_pos (Real.rpow_pos_of_pos hu _) hR,
    (div_lt_one hR).mpr (Real.rpow_lt_rpow hu.le (by linarith) (by norm_num))⟩

theorem radiusRatio_pow {u : ℝ} (hu : 0 < u) :
    (normalizedRadiusRatio u)^7 = u/(u+1) := by
  unfold normalizedRadiusRatio
  have hu' : (u^((7:ℝ)⁻¹))^7=u := Real.rpow_inv_natCast_pow hu.le (by decide)
  have hU : ((u+1)^((7:ℝ)⁻¹))^7=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  rw [div_pow,hu',hU]

theorem normalizedRadiusRatio_surjOn {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ u > 0, normalizedRadiusRatio u=t := by
  have hq : 0 < 1-t^7 := by
    have h : t^7 < (1:ℝ)^7 := pow_lt_pow_left₀ ht.2 ht.1.le (by decide)
    simpa only [one_pow,sub_pos] using h
  let u := t^7/(1-t^7)
  have hu : 0 < u := div_pos (pow_pos ht.1 _) hq
  refine ⟨u,hu,?_⟩
  apply (pow_left_inj₀ (normalizedRadiusRatio_mem hu).1.le ht.1.le (by decide : (7:ℕ)≠0)).mp
  rw [radiusRatio_pow hu]
  unfold u
  field_simp [hq.ne']
  ring

theorem shell_variance_explicit_seven {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure Space u (u+1)) =
      shellVarianceScalarSeven (normalizedRadiusRatio u) := by
  let μ := volumeShellMeasure Space u (u+1)
  let R := (u+1)^((7:ℝ)⁻¹)
  let a := u^((7:ℝ)⁻¹)
  let t := normalizedRadiusRatio u
  let Q := 1-t^7
  have ht := normalizedRadiusRatio_mem hu
  have htR : t=a/R := rfl
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hQ : 0 < Q := by
    unfold Q
    apply sub_pos.mpr
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (7:ℕ) ≠ 0)
  have hR7 : R^7=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hQinv : Q*(u+1)=1 := by
    unfold Q t
    rw [radiusRatio_pow hu]
    field_simp
    ring
  have hRQ : R^7=Q⁻¹ := by
    rw [hR7]
    rw [← one_div]
    apply (eq_div_iff hQ.ne').mpr
    linarith only [hQinv]
  have hMean := shell_mean_explicit_seven hu
  change innerSpaceMean μ μ =
      (6272*R^15-9009*a^7*R^8-4004*a^9*R^6+546*a^11*R^4-84*a^13*R^2+6279*a^15)/5148 at hMean
  have heMean : innerSpaceMean μ μ=R*meanNumeratorSeven t/(5148*Q^2) := by
    rw [hMean]
    unfold meanNumeratorSeven
    rw [htR]
    have H : R^15 = R*((R^7)^2) := by ring
    have Hr : R^15*(6272-9009*(a/R)^7-4004*(a/R)^9+546*(a/R)^11-84*(a/R)^13+6279*(a/R)^15)=
         6272*R^15-9009*a^7*R^8-4004*a^9*R^6+546*a^11*R^4-84*a^13*R^2+6279*a^15 := by
      field_simp [hR.ne']
    rw [← Hr,H,hRQ,inv_pow]
    ring
  have hQ₂ : R^9-a^9=R^2*(1-t^9)/Q := by
    have H : R^9-a^9=R^2*R^7*(1-t^9) := by
      rw [htR]
      field_simp [hR.ne']
    rw [H,hRQ]
    ring
  have hRq : R^2=Q^(-2/7:ℝ) := by
    have H : u+1=Q⁻¹ := hR7.symm.trans hRQ
    unfold R
    rw [H,← Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le),Real.inv_rpow hQ.le,← Real.rpow_neg hQ.le]
    congr 1
    norm_num
  have hpow : Q^(-30/7:ℝ)=Q^(-2/7:ℝ)/(Q^4) := by
    rw [show (-30/7:ℝ)=(-2/7)+(-4) by norm_num, Real.rpow_add hQ,
      Real.rpow_neg hQ.le]
    rw [show Q^(4:ℝ)=Q^(4:ℕ) from Real.rpow_natCast Q 4]
    exact (div_eq_mul_inv (Q ^ (-2/7:ℝ)) (Q ^ (4:ℕ))).symm
  have hLaw := volumeShellMeasure_one_centered Space hu.le
  rw [← hLaw.objective_eq]
  change 2*(∫ x : Space, ‖x‖^2 ∂μ)-(innerSpaceMean μ μ)^2=_
  rw [heMean]
  have hQmom := shell_second_moment_seven hu
  change (∫ x : Space, ‖x‖^2 ∂μ)=7/9*(R^9-a^9) at hQmom
  rw [hQmom,hQ₂]
  unfold shellVarianceScalarSeven shellVarianceNumeratorSeven
  change _ = (14*5148^2*(1-t^9)*Q^3-9*(meanNumeratorSeven t)^2)*Q^(-30/7:ℝ)/(9*5148^2)
  rw [hpow,show (-2/7:ℝ)=-(2/7) by norm_num,show R^2=Q^(-(2/7):ℝ) by convert hRq using 2; norm_num]
  -- Replace the squared mean before clearing its denominators.
  rw [div_pow,mul_pow]
  rw [show R^2=Q^(-(2/7):ℝ) by convert hRq using 2; norm_num]
  field_simp [hQ.ne']
  ring

#print axioms shell_second_moment_seven
#print axioms normalizedRadiusRatio_surjOn
#print axioms shell_variance_explicit_seven
end VarianceDSeven

namespace VarianceDSeven
open VarianceCut VarianceDGeFive DistanceVariancePolar Filter Set
open scoped Topology ENNReal

section Generic
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
omit [MeasurableSpace E] [BorelSpace E] in
theorem volumeShell_eq_squaredShell {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volumeShell E ((Real.sqrt a)^(Module.finrank ℝ E)) ((Real.sqrt b)^(Module.finrank ℝ E)) =
      {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  ext x
  change ((Real.sqrt a)^Module.finrank ℝ E≤‖x‖^Module.finrank ℝ E ∧
      ‖x‖^Module.finrank ℝ E≤(Real.sqrt b)^Module.finrank ℝ E) ↔ _
  rw [pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (norm_nonneg _) hd,
    pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) hd,
    ← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt ha,Real.sq_sqrt hb]
  rfl

theorem centered_normalized_shell_exists {μ : Measure E}
    (hμ : CenteredCappedLaw (unitCap E) μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 5 ≤ Module.finrank ℝ E) :
    ∃ u > 0, μ=volumeShellMeasure E u (u+1) := by
  obtain ⟨a,b,ha,hab,hm⟩ := centered_minimizer_shell_positive_hole_dim_ge_five
    (unitCap_lt_top (Space:=E)) (unitCap_ne_zero (Space:=E)) hμ hmin hd
  let u := (Real.sqrt a)^(Module.finrank ℝ E)
  let v := (Real.sqrt b)^(Module.finrank ℝ E)
  have hu : 0 < u := by unfold u; positivity
  have hv : u < v := pow_lt_pow_left₀ (Real.sqrt_lt_sqrt ha.le hab) (Real.sqrt_nonneg _) Module.finrank_pos.ne'
  have he : μ=volumeShellMeasure E u v := by
    unfold volumeShellMeasure u v
    rw [volumeShell_eq_squaredShell E ha.le (ha.trans hab).le]
    exact hm
  have hM := volumeShellMeasure_mass E (u:=u) (v:=v) hu.le
  have hMass : μ univ = 1 := hμ.probability.measure_univ
  rw [← he,hMass] at hM
  have hU := congrArg ENNReal.toReal hM
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (sub_nonneg.mpr hv.le)] at hU
  have hV : v=u+1 := by linarith
  rw [hV] at he
  exact ⟨u,hu,he⟩

end Generic

noncomputable def optimalRatioSeven : ℝ := Classical.choose shell_derivative_polynomial_unique_root_bracket

theorem optimalRatioSeven_bracket :
    optimalRatioSeven ∈ Ioo (556684400/1000000000:ℝ) (556684401/1000000000) :=
  (Classical.choose_spec shell_derivative_polynomial_unique_root_bracket).1

theorem optimalRatioSeven_range : optimalRatioSeven ∈ Ioo (0:ℝ) 1 :=
  ⟨(by norm_num : (0:ℝ)<556684400/1000000000).trans optimalRatioSeven_bracket.1,
    optimalRatioSeven_bracket.2.trans (by norm_num)⟩

theorem radiusRatio_injOn : Set.InjOn normalizedRadiusRatio (Ioi (0:ℝ)) := by
  intro u hu v hv he
  have h := congrArg (fun x : ℝ => x^7) he
  rw [radiusRatio_pow (show 0 < u from hu),radiusRatio_pow (show 0 < v from hv)] at h
  have hu1 : 0 < u+1 := by change 0<u at hu; positivity
  have hv1 : 0 < v+1 := by change 0<v at hv; positivity
  have h' := (div_eq_div_iff hu1.ne' hv1.ne').mp h
  linarith only [h']

theorem seven_centered_minimizer_optimal_ratio {μ : Measure Space}
    (hμ : CenteredCappedLaw (unitCap Space) μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    ∃ u > 0, μ=volumeShellMeasure Space u (u+1) ∧ normalizedRadiusRatio u=optimalRatioSeven ∧
      pairDistanceVariance μ=shellVarianceScalarSeven optimalRatioSeven := by
  obtain ⟨u,hu,he⟩ := centered_normalized_shell_exists Space hμ hmin (by rw [finrank_space]; decide)
  have ht := normalizedRadiusRatio_mem hu
  have hmin' : IsMinOn shellVarianceScalarSeven (Ioo (0:ℝ) 1) (normalizedRadiusRatio u) := by
    intro t ht'
    obtain ⟨v,hv,hv'⟩ := normalizedRadiusRatio_surjOn ht'
    change shellVarianceScalarSeven (normalizedRadiusRatio u) ≤ shellVarianceScalarSeven t
    rw [← hv',← shell_variance_explicit_seven hu,← shell_variance_explicit_seven hv,← he]
    exact hmin _ (volumeShellMeasure_one_centered Space hv.le)
  have hs : deriv shellVarianceScalarSeven (normalizedRadiusRatio u)=0 :=
    (hmin'.isLocalMin (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
  have hp := (shellVarianceScalarSeven_deriv_eq_zero_iff ht).mp hs
  have heR := (Classical.choose_spec shell_derivative_polynomial_unique_root_bracket).2.2 _ ht hp
  refine ⟨u,hu,he,heR,?_⟩
  change normalizedRadiusRatio u = optimalRatioSeven at heR
  rw [he,shell_variance_explicit_seven hu,heR]

theorem unique_centered_normalized_minimizer_seven :
    ∃! μ : Measure Space, CenteredCappedLaw (unitCap Space) μ ∧
      ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨μ,hμ,hmin⟩ := exists_centered_capped_minimizer
    (show 0 < Module.finrank ℝ Space by rw [finrank_space]; decide)
    (unitCap_lt_top (Space:=Space)) (unitCap_ne_zero (Space:=Space))
  refine ⟨μ,⟨hμ,hmin⟩,?_⟩
  intro ν hν
  obtain ⟨u,hu,he,htu,_⟩ := seven_centered_minimizer_optimal_ratio hμ hmin
  obtain ⟨v,hv,hf,htv,_⟩ := seven_centered_minimizer_optimal_ratio hν.1 hν.2
  have huv : v=u := radiusRatio_injOn hv hu (htv.trans htu.symm)
  rw [hf,he,huv]

#print axioms seven_centered_minimizer_optimal_ratio
#print axioms unique_centered_normalized_minimizer_seven
end VarianceDSeven

