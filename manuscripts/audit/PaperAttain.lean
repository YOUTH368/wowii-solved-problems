/- SPDX-License-Identifier: MIT
Moment estimates adapted from YOUTH368, Steinerberger28Shell.lean. -/
import PaperCompact
open MeasureTheory Metric Filter Set VarianceCut DistanceVarianceTight PaperCompact
open scoped Topology ENNReal NNReal
noncomputable section
namespace PaperAttain
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem expand_cost (P : ProbabilityMeasure E)
    (h2 : Integrable (fun x : E => ‖x‖^2) (P : Measure E)) (a : ℝ) :
    cost P a = ENNReal.ofReal (pairDistanceVariance (P : Measure E) + (innerSpaceMean (P : Measure E) (P : Measure E)-a)^2) := by
  let μ : Measure E := P
  let _ : IsProbabilityMeasure μ := P.prop
  have h1 : Integrable (fun z : E => ‖z‖) μ := by
    apply ((integrable_const (1:ℝ) (μ:=μ)).add h2).mono' (by fun_prop)
    filter_upwards [] with z
    change ‖‖z‖‖ ≤ 1+‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  change Integrable (fun x : E => ‖x‖^2) μ at h2
  have hd : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) := by
    apply ((h1.comp_fst μ).add (h1.comp_snd μ)).mono' (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact norm_sub_le _ _
  have hd2 : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) (μ.prod μ) := by
    apply (((h2.comp_fst μ).const_mul 2).add ((h2.comp_snd μ).const_mul 2)).mono'
      (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2 ^ 2‖ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le p.1 p.2
    rw [← dist_eq_norm] at h
    nlinarith [dist_nonneg (x := p.1) (y := p.2), norm_nonneg p.1, norm_nonneg p.2,
      sq_nonneg (‖p.1‖ - ‖p.2‖)]

  have he (p : E × E) : (dist p.1 p.2-a)^2 =
      (dist p.1 p.2 ^ 2 - (2*a) * dist p.1 p.2) + a^2 := by ring
  have hi := (hd2.sub (hd.const_mul (2*a))).add (integrable_const (a^2))
  have hv : Integrable (fun p : E × E ↦ (dist p.1 p.2-a)^2) (μ.prod μ) :=
    hi.congr (Filter.Eventually.of_forall fun p ↦ (he p).symm)
  change (∫⁻ p : E × E, ENNReal.ofReal ((dist p.1 p.2-a)^2) ∂μ.prod μ) =
    ENNReal.ofReal (pairDistanceVariance μ + (innerSpaceMean μ μ-a)^2)
  rw [← ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall fun _ => sq_nonneg _)]
  simp_rw [he]
  have HI := integral_add (hd2.sub (hd.const_mul (2*a))) (integrable_const (a^2))
  simp only [Pi.sub_apply] at HI
  rw [HI, integral_sub hd2 (hd.const_mul (2*a)), MeasureTheory.integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, pairDistanceVariance,innerSpaceMean,dist_eq_norm]
  congr 1
  ring

theorem direct_method (hd : 0 < Module.finrank ℝ E) {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃ μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨R,_,hmass⟩ := VarianceTail.exists_capped_unit_ball_radius (E:=E) hd hc hc₀
  let cap : Measure E := c • (volume : Measure E)
  let _ : Measure.OuterRegular cap := Measure.OuterRegular.smul volume hc.ne
  have htr (a : E) : cap.map (fun x => x+a) = cap := by
    unfold cap
    rw [Measure.map_smul,map_add_right_eq_self]
  let K := closedBall (0:E) R
  let ref : ProbabilityMeasure E := ⟨cap.restrict K, ⟨by rwa [Measure.restrict_apply_univ]⟩⟩
  have href : (ref : Measure E) ≤ cap := Measure.restrict_le_self
  have hz : (ref : Measure E) Kᶜ = 0 := by
    change cap.restrict K Kᶜ = 0
    rw [Measure.restrict_apply' isClosed_closedBall.measurableSet, compl_inter_self, measure_empty]
  obtain ⟨ρ,hρ,hρ₂,hρ₀,_⟩ := recenter_capped_variance cap htr ref href
    (secondMoment_of_compact_support (isCompact_closedBall _ _) ref hz)
  let S : Set ℝ := {v | ∃ P : ProbabilityMeasure E, CenteredCappedLaw c (P : Measure E) ∧ pairDistanceVariance (P : Measure E) = v}
  have hn : S.Nonempty := ⟨_,ρ,⟨ρ.prop,hρ,hρ₂,hρ₀⟩,rfl⟩
  obtain ⟨κ,hκ,hco⟩ := uniform_centered_mean_coercivity (E:=E)
  have hlow : (0:ℝ) ∈ lowerBounds S := by
    rintro _ ⟨P,hP,rfl⟩
    exact (mul_nonneg hκ.le (sq_nonneg _)).trans (hco hP)
  obtain ⟨u,hu,ht,hs⟩ := exists_seq_tendsto_sInf hn ⟨0,hlow⟩
  change ∀ n, ∃ P : ProbabilityMeasure E, CenteredCappedLaw c (P : Measure E) ∧ pairDistanceVariance (P : Measure E) = u n at hs
  choose P hp he using hs
  let a := fun n => innerSpaceMean (P n : Measure E) (P n : Measure E)
  let C := Real.sqrt (u 0 / κ)
  have hsq (n : ℕ) : a n ^ 2 ≤ u 0 / κ := by
    rw [le_div_iff₀ hκ,mul_comm]
    exact (hco (hp n)).trans ((he n).trans_le (hu (Nat.zero_le n)))
  have ha (n : ℕ) : a n ∈ Icc 0 C :=
    ⟨integral_nonneg (fun _ => norm_nonneg _),Real.le_sqrt_of_sq_le (hsq n)⟩
  let B := Real.toNNReal (u 0 + u 0 / κ)
  have hb (n : ℕ) : (∫⁻ x : E, ENNReal.ofReal (‖x‖^2) ∂(P n : Measure E)) ≤ (B:ℝ≥0∞) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hp n).h₂ (Eventually.of_forall fun _ => sq_nonneg _)]
    change _ ≤ ENNReal.ofReal (u 0 + u 0 / κ)
    apply ENNReal.ofReal_le_ofReal
    have hv := he n
    rw [pairDistanceVariance,centered_pair_square _ (hp n).firstMoment (hp n).h₂ (hp n).centered] at hv
    have h := hsq n
    unfold a at h
    linarith [hu (Nat.zero_le n),hlow (show u 0 ∈ S from ⟨P 0,hp 0,he 0⟩),sq_nonneg (innerSpaceMean (P n : Measure E) (P n : Measure E))]
  obtain ⟨μ,hμ,hbμ,b,_,φ,hφ,_,_,hlim⟩ := extract P B hb cap (fun n => (hp n).cap) a C ha
  have h2 : Integrable (fun x : E => ‖x‖^2) (μ : Measure E) := by
    refine ⟨by fun_prop,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbμ.trans_lt ENNReal.coe_lt_top
  have ht' : Tendsto (fun n => cost (P (φ n)) (a (φ n))) atTop (𝓝 (ENNReal.ofReal (sInf S))) := by
    have hh (n : ℕ) : cost (P n) (a n) = ENNReal.ofReal (u n) := by
      rw [expand_cost _ (hp n).h₂,he]
      simp [a]
    simp_rw [hh]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.comp hφ.tendsto_atTop)
  rw [ht'.liminf_eq,expand_cost μ h2] at hlim
  obtain ⟨ν,hν,hν₂,hν₀,heq⟩ := recenter_capped_variance cap htr μ hμ h2
  rw [pairDistVariance_agrees,pairDistVariance_agrees] at heq
  refine ⟨ν,⟨ν.prop,hν,hν₂,hν₀⟩,?_⟩
  intro ξ hξ
  rw [heq]
  have hi := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ sInf S from le_csInf hn hlow)).mp hlim
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hi.trans
    (csInf_le ⟨0,hlow⟩ (show pairDistanceVariance ξ ∈ S from ⟨⟨ξ,hξ.probability⟩,hξ,rfl⟩)))

#print axioms expand_cost
#print axioms direct_method
end PaperAttain

