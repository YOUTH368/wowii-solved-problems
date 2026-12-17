import UniqueDGe33Final

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 600000

namespace VarianceCut
open VarianceDGeFive DistanceVariancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem map_positive_smul_measure_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (fun μ : Measure E => μ.map (fun x : E => r • x)) := by
  intro μ ν h
  let g (x : E) := r • x
  let f (x : E) := r⁻¹ • x
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have he : f ∘ g = id := by
    funext x
    change r⁻¹ • (r • x) = x
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  change μ.map g=ν.map g at h
  have hh := congrArg (fun α : Measure E => α.map f) h
  simpa only [Measure.map_map hf hg,he,Measure.map_id] using hh

omit [Nontrivial E] in
theorem centered_minimizer_unique_transport {c C : ℝ≥0∞}
    {r : ℝ} (hr : 0 < r) (hcap : c=C*ENNReal.ofReal (r^(Module.finrank ℝ E)))
    (hn : ( {μ : Measure E | CenteredCappedLaw C μ ∧
      ∀ ν : Measure E, CenteredCappedLaw C ν → pairDistanceVariance μ ≤ pairDistanceVariance ν}).Subsingleton)
    {μ ν : Measure E} (hm : CenteredCappedLaw c μ) (hv : CenteredCappedLaw c ν)
    (hμ : ∀ η : Measure E, CenteredCappedLaw c η → pairDistanceVariance μ ≤ pairDistanceVariance η)
    (hν : ∀ η : Measure E, CenteredCappedLaw c η → pairDistanceVariance ν ≤ pairDistanceVariance η) : μ=ν := by
  let g (x : E) := r • x
  let f (x : E) := r⁻¹ • x
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hfg : g ∘ f = id := by
    funext x
    change r • (r⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hinv : (r⁻¹:ℝ) > 0 := inv_pos.mpr hr
  have hwp : 0 < r^(Module.finrank ℝ E) := pow_pos hr _
  have hcancel : c*(ENNReal.ofReal (r^(Module.finrank ℝ E)))⁻¹=C := by
    rw [hcap,mul_assoc,← ENNReal.ofReal_inv_of_pos hwp,← ENNReal.ofReal_mul hwp.le,
      mul_inv_cancel₀ hwp.ne',ENNReal.ofReal_one,mul_one]
  have hcap' : C*(ENNReal.ofReal ((r⁻¹)^(Module.finrank ℝ E)))⁻¹=c := by
    rw [inv_pow,ENNReal.ofReal_inv_of_pos hwp,inv_inv,hcap]
  have hmap (η : Measure E) (hη : CenteredCappedLaw c η) :
      CenteredCappedLaw C (η.map g) := by
    have hp := ballLaw_dilate_centeredCap (Space:=E) hη hr
    rwa [hcancel] at hp
  have hback (η : Measure E) (hη : CenteredCappedLaw C η) :
      CenteredCappedLaw c (η.map f) := by
    have hp := ballLaw_dilate_centeredCap (Space:=E) hη hinv
    rwa [hcap'] at hp
  have hLift (η : Measure E) (hη : CenteredCappedLaw c η)
      (he : ∀ ζ : Measure E, CenteredCappedLaw c ζ → pairDistanceVariance η ≤ pairDistanceVariance ζ) :
      ∀ ζ : Measure E, CenteredCappedLaw C ζ → pairDistanceVariance (η.map g) ≤ pairDistanceVariance ζ := by
    intro ζ hζ
    let _ := hη.probability
    let _ := (hback ζ hζ).probability
    have hh := mul_le_mul_of_nonneg_left (he (ζ.map f) (hback ζ hζ)) (sq_nonneg r)
    rw [← pairDistanceVariance_map_positive_smul η hr,← pairDistanceVariance_map_positive_smul (ζ.map f) hr] at hh
    change pairDistanceVariance (η.map g) ≤ pairDistanceVariance ((ζ.map f).map g) at hh
    rwa [Measure.map_map hg hf,hfg,Measure.map_id] at hh
  apply map_positive_smul_measure_injective hr
  exact hn ⟨hmap μ hm,hLift μ hm hμ⟩ ⟨hmap ν hv,hLift ν hv hν⟩

theorem density_cap_scaling_radius {c C : ℝ≥0∞} (hc₀ : c ≠ 0) (hct : c ≠ ∞)
    (hC₀ : C ≠ 0) (hCt : C ≠ ∞) {d : ℕ} (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ c = C*ENNReal.ofReal (r^d) := by
  let w := c/C
  let r := w.toReal^((d:ℝ)⁻¹)
  have hw₀ : w ≠ 0 := (ENNReal.div_ne_zero).mpr ⟨hc₀,hCt⟩
  have hwt : w ≠ ∞ := ENNReal.div_ne_top hct hC₀
  have hw : 0 < w.toReal := ENNReal.toReal_pos hw₀ hwt
  have hr : 0 < r := Real.rpow_pos_of_pos hw _
  refine ⟨r,hr,?_⟩
  rw [show r^d=w.toReal from Real.rpow_inv_natCast_pow hw.le hd.ne',
    ENNReal.ofReal_toReal hwt, mul_comm]
  exact (ENNReal.div_mul_cancel hC₀ hCt).symm

theorem unique_centered_cap_minimizer_dim_ge33 (hd : 33 ≤ Module.finrank ℝ E)
    {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃! μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  have hC₀ : unitCap E ≠ 0 := unitCap_ne_zero
  have hCt : unitCap E ≠ ∞ := (unitCap_lt_top (Space:=E)).ne
  have hdim : 0 < Module.finrank ℝ E := by omega
  obtain ⟨r,hr,hcap⟩ := density_cap_scaling_radius hc₀ hc.ne hC₀ hCt hdim
  obtain ⟨α,hα,hh⟩ := unique_centered_normalized_minimizer_dim_ge33 E hd
  have hsub : ({μ : Measure E | CenteredCappedLaw (unitCap E) μ ∧
      ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν}).Subsingleton :=
    fun x hx y hy => (hh x hx).trans (hh y hy).symm
  obtain ⟨μ,hμ,hm⟩ := exists_centered_capped_minimizer hdim hc hc₀
  refine ⟨μ,⟨hμ,hm⟩,?_⟩
  intro ν hν
  exact centered_minimizer_unique_transport hr hcap hsub hν.1 hμ hν.2 hm

#print axioms centered_minimizer_unique_transport
#print axioms unique_centered_cap_minimizer_dim_ge33
end VarianceCut

namespace DistanceVarianceSet
open VarianceCut VarianceDGeFive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The centered-law uniqueness promotes the previous all-optimizer
shell theorem to one common shell with fixed radii. -/
theorem canonical_shell_finite_variance_dim_ge33
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) (hd : 33 ≤ Module.finrank ℝ E) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E:=E) a b) ∧
      (∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E:=E) a b)) ≤ pairVariance (uniformOn v S)) ∧
      (∀ S : Set E, SetCompetitor v S →
        (∀ T : Set E, SetCompetitor v T →
          pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
        ∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' shell a b) := by
  have hcapTop : v⁻¹ < ∞ := lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)
  have hcap₀ : v⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hvt
  obtain ⟨μ,hμ,huniq⟩ := unique_centered_cap_minimizer_dim_ge33 (E:=E) hd hcapTop hcap₀
  obtain ⟨a,b,ha,hab,hEq⟩ := centered_minimizer_shell_positive_hole_dim_ge_five
    hcapTop hcap₀ hμ.1 hμ.2 (by omega)
  let S₀ : Set E := shell a b
  have hμS : μ = uniformOn v S₀ := hEq
  let : IsProbabilityMeasure μ := hμ.1.probability
  have hV : (volume : Measure E) S₀ = v := by
    have e := measure_univ (μ := μ)
    rw [hμS,uniformOn,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] at e
    have e' := congrArg (fun u : ℝ≥0∞ => v*u) e
    simpa only [← mul_assoc,ENNReal.mul_inv_cancel hv hvt,one_mul,mul_one] using e'
  have hS₀ : SetCompetitor v S₀ := by
    refine ⟨shell_measurable a b,hV,?_⟩
    rw [← hμS]
    exact (second_iff_pair_second μ).mp hμ.1.h₂
  have comp : ∀ S : Set E, SetCompetitor v S →
      ∃ z : E, ∃ ν : Measure E, CenteredCappedLaw v⁻¹ ν ∧
        ν = uniformOn v ((fun x : E => x-z) ⁻¹' S) ∧
          pairVariance ν = pairVariance (uniformOn v S) := by
    intro S h
    let σ := uniformOn v S
    let z := ∫ x : E, x ∂σ
    let : IsProbabilityMeasure σ := uniformOn_probability v S hv hvt h.2.1
    refine ⟨-z,σ.map (fun x : E => x + -z),?_,uniformOn_translate v S (-z),
      variance_map_add σ (-z)⟩
    have hν := recenter_cap v⁻¹ σ (uniformOn_cap v S) ((second_iff_pair_second σ).mpr h.2.2)
    exact ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
  refine ⟨a,b,ha,hab,hS₀,?_,?_⟩
  · intro S hS
    obtain ⟨z,ν,hν,_,hvar⟩ := comp S hS
    rw [← show μ=uniformOn v (shell a b) from hμS,← hvar]
    exact hμ.2 ν hν
  · intro S hS hsmin
    obtain ⟨z,ν,hν,hνS,hvar⟩ := comp S hS
    have hνmin : ∀ ξ : Measure E, CenteredCappedLaw v⁻¹ ξ → pairDistanceVariance ν ≤ pairDistanceVariance ξ := by
      intro ξ hξ
      change pairVariance ν ≤ pairVariance ξ
      rw [hvar]
      exact (hsmin S₀ hS₀).trans (hμS ▸ hμ.2 ξ hξ)
    have hνμ := huniq ν ⟨hν,hνmin⟩
    have hae : ((fun x : E => x-z) ⁻¹' S) =ᵐ[(volume : Measure E)] S₀ :=
      uniformOn_same_law_ae v hvt ((by fun_prop : Measurable (fun x : E => x-z)) hS.1)
        (shell_measurable a b) (hνS.symm.trans (hνμ.trans hμS))
    have hp : MeasurePreserving (fun x : E => x+z) volume volume := measurePreserving_add_right volume z
    have he := hp.quasiMeasurePreserving.tendsto_ae.eventually hae
    refine ⟨-z,?_⟩
    filter_upwards [he] with x hx
    change (x+z-z ∈ S) = (x+z ∈ S₀) at hx
    change (x ∈ S) = (x-(-z) ∈ S₀)
    simpa only [add_sub_cancel_right,sub_neg_eq_add] using hx

/-- Among Borel sets of any given positive finite volume, a single
canonical pair of shell radii attains the optimum. Every optimizer is
a translate of the same shell up to Lebesgue-null sets. -/
theorem prescribed_volume_dim_ge33_canonical_shell_evariance
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) (hd : 33 ≤ Module.finrank ℝ E) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E:=E) a b) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairEvariance (uniformOn v (shell (E:=E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
          pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
        (∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' shell a b) ∧
        ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨a,b,ha,hab,hB,hmin,hclass⟩ := canonical_shell_finite_variance_dim_ge33 (E:=E) v hv hvt hd
  let B := shell (E:=E) a b
  have probability (S : Set E) (hvol : (volume : Measure E) S = v) :
      IsProbabilityMeasure (uniformOn v S) := uniformOn_probability v S hv hvt hvol
  let _ := probability B hB.2.1
  have hbeq : pairEvariance (uniformOn v B) = ENNReal.ofReal (pairVariance (uniformOn v B)) := by
    rw [pairEvariance_eq,if_pos hB.2.2]
  refine ⟨a,b,ha,hab,hB,?_,?_⟩
  · intro S hS hvol
    let _ := probability S hvol
    rw [show shell a b = B from rfl,hbeq,pairEvariance_eq]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (hmin S ⟨hS,hvol,h⟩)
    · exact le_top
  · intro S hS hvol hopt
    let _ := probability S hvol
    have hfin : Integrable (fun p : E × E => ‖p.1 - p.2‖^2)
        ((uniformOn v S).prod (uniformOn v S)) := by
      by_contra hn
      have hh := hopt B hB.1 hB.2.1
      rw [hbeq,pairEvariance_eq,if_neg hn] at hh
      exact ENNReal.ofReal_ne_top (top_unique hh)
    have hSC : SetCompetitor v S := ⟨hS,hvol,hfin⟩
    have hopt' : ∀ T : Set E, SetCompetitor v T →
        pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T) := by
      intro T hT
      let _ := probability T hT.2.1
      have hh := hopt T hT.1 hT.2.1
      rw [pairEvariance_eq,pairEvariance_eq,if_pos hfin,if_pos hT.2.2] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (pairVariance_nonneg _ hT.2.2)).mp hh
    exact ⟨hclass S hSC hopt',fun _ hK =>
      optimizer_dim_ge_five_no_convex_representative v hv hvt (by omega) hSC hopt' hK⟩

#print axioms canonical_shell_finite_variance_dim_ge33
#print axioms prescribed_volume_dim_ge33_canonical_shell_evariance
end DistanceVarianceSet
