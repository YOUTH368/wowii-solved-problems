import Dim7Normalized
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace VarianceDSeven
open VarianceCut
open VarianceDGeFive DistanceVariancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem map_positive_smul_measure_injective_seven {r : ℝ} (hr : 0 < r) :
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
theorem centered_minimizer_unique_transport_seven {c C : ℝ≥0∞}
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
  apply map_positive_smul_measure_injective_seven hr
  exact hn ⟨hmap μ hm,hLift μ hm hμ⟩ ⟨hmap ν hv,hLift ν hv hν⟩


end VarianceDSeven

namespace VarianceDSeven
open VarianceCut VarianceDGeFive DistanceVarianceSet DistanceVariancePolar
open scoped ENNReal Topology

/-- A capped optimizer dilates to a capped optimizer whenever the cap
scales by the exactly compensated Jacobian. -/
theorem centered_optimal_map_scale {c C : ℝ≥0∞} {μ : Measure Space} {r : ℝ}
    (hr : 0 < r) (hcap : c=C*ENNReal.ofReal (r^7))
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    CenteredCappedLaw C (μ.map (fun x : Space => r • x)) ∧
      (∀ ν : Measure Space, CenteredCappedLaw C ν →
        pairDistanceVariance (μ.map (fun x : Space => r • x)) ≤ pairDistanceVariance ν) := by
  let g (x : Space) := r • x
  let f (x : Space) := r⁻¹ • x
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hfg : g ∘ f = id := by
    funext x
    change r • (r⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hinv : (r⁻¹:ℝ)>0 := inv_pos.mpr hr
  have hwp : 0 < r^7 := pow_pos hr _
  have hcancel : c*(ENNReal.ofReal (r^7))⁻¹=C := by
    rw [hcap,mul_assoc,← ENNReal.ofReal_inv_of_pos hwp,← ENNReal.ofReal_mul hwp.le,
      mul_inv_cancel₀ hwp.ne',ENNReal.ofReal_one,mul_one]
  have hcap' : C*(ENNReal.ofReal ((r⁻¹)^7))⁻¹=c := by
    rw [inv_pow,ENNReal.ofReal_inv_of_pos hwp,inv_inv,hcap]
  have hM := ballLaw_dilate_centeredCap (Space:=Space) hμ hr
  rw [finrank_space,hcancel] at hM
  refine ⟨hM,?_⟩
  intro ζ hζ
  have hζ' := ballLaw_dilate_centeredCap (Space:=Space) hζ hinv
  rw [finrank_space,hcap'] at hζ'
  let _ := hμ.probability
  let _ := hζ'.probability
  have hh := mul_le_mul_of_nonneg_left (hmin _ hζ') (sq_nonneg r)
  rw [← pairDistanceVariance_map_positive_smul μ hr,
    ← pairDistanceVariance_map_positive_smul (ζ.map f) hr] at hh
  change pairDistanceVariance (μ.map g)≤pairDistanceVariance ((ζ.map f).map g) at hh
  rwa [Measure.map_map hg hf,hfg,Measure.map_id] at hh

theorem map_scaled_shell {c : ℝ≥0∞} {a b r : ℝ} (hr : 0 < r) :
    (((c • (volume : Measure Space)).restrict (shell a b)).map (fun x : Space => r • x)) =
      ((c*(ENNReal.ofReal (r^7))⁻¹) • (volume : Measure Space)).restrict (shell (r^2*a) (r^2*b)) := by
  let g (x : Space) := r • x
  let C : Measure Space := c • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' (shell (r^2*a) (r^2*b)) = shell a b := by
    ext x
    change (r^2*a≤ ‖r•x‖^2 ∧ ‖r•x‖^2 ≤ r^2*b) ↔ (a≤ ‖x‖^2 ∧ ‖x‖^2≤b)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,
      mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr),mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr)]
  have hscale : C.map g = (c*(ENNReal.ofReal (r^7))⁻¹) • (volume : Measure Space) := by
    unfold C g
    rw [Measure.map_smul,Measure.map_addHaar_smul volume hr.ne',finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)),ENNReal.ofReal_inv_of_pos (pow_pos hr _),smul_smul]
  change (C.restrict _).map g=_
  rw [← hscale]
  ext U hU
  rw [Measure.map_apply hg hU,Measure.restrict_apply (hg hU),Measure.restrict_apply hU,
    ← hpre,← preimage_inter,Measure.map_apply hg (hU.inter (shell_measurable _ _))]

noncomputable def unitVolumeSeven : ℝ := 16*Real.pi^3/105

noncomputable def sharpConstantSeven : ℝ :=
  shellVarianceScalarSeven optimalRatioSeven * unitVolumeSeven^(-2/7:ℝ)

theorem dimensionSeven_volume_scale_cap {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    let r := (v.toReal/unitVolumeSeven)^((7:ℝ)⁻¹)
    0 < r ∧ unitCap Space=v⁻¹*ENNReal.ofReal (r^7) ∧
      r^2 * shellVarianceScalarSeven optimalRatioSeven =
        sharpConstantSeven * v.toReal^(2/7:ℝ) := by
  intro r
  have hW : 0 < unitVolumeSeven := by unfold unitVolumeSeven; positivity
  have hvR : 0 < v.toReal := ENNReal.toReal_pos hv hvt
  have hRV : 0 < v.toReal/unitVolumeSeven := div_pos hvR hW
  have hV₀ : ENNReal.ofReal unitVolumeSeven ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hW
  have hpow : ENNReal.ofReal (r^7)=v/ENNReal.ofReal unitVolumeSeven := by
    have hr7 : r^7=v.toReal/unitVolumeSeven := Real.rpow_inv_natCast_pow hRV.le (by decide)
    rw [hr7, ← show (ENNReal.ofReal unitVolumeSeven).toReal=unitVolumeSeven from ENNReal.toReal_ofReal hW.le,
      ← ENNReal.toReal_div, ENNReal.ofReal_toReal (ENNReal.div_ne_top hvt hV₀)]
    rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  refine ⟨Real.rpow_pos_of_pos hRV _,?_,?_⟩
  · rw [hpow,unitCap,volume_ball_seven_unit]
    change (ENNReal.ofReal unitVolumeSeven)⁻¹ = _
    rw [show v / ENNReal.ofReal unitVolumeSeven = v * (ENNReal.ofReal unitVolumeSeven)⁻¹ from
      div_eq_mul_inv _ _, ← mul_assoc, ENNReal.inv_mul_cancel hv hvt,one_mul]
  · unfold r sharpConstantSeven
    rw [← Real.rpow_mul_natCast hRV.le,show ((7:ℝ)⁻¹)*(2:ℕ)=2/7 by norm_num,
      Real.div_rpow hvR.le hW.le,show (-2/7:ℝ)=-(2/7) by norm_num,Real.rpow_neg hW.le]
    ring

#print axioms centered_optimal_map_scale
#print axioms map_scaled_shell
#print axioms dimensionSeven_volume_scale_cap
end VarianceDSeven

namespace VarianceDSeven
open VarianceCut VarianceDGeFive DistanceVariancePolar DistanceVarianceSet

theorem exact_shell_benchmark_seven (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = optimalRatioSeven ∧
      CenteredCappedLaw v⁻¹ (uniformOn v (shell (E:=Space) a b)) ∧
      (∀ ν : Measure Space, CenteredCappedLaw v⁻¹ ν →
        pairDistanceVariance (uniformOn v (shell (E:=Space) a b)) ≤ pairDistanceVariance ν) ∧
      pairDistanceVariance (uniformOn v (shell (E:=Space) a b)) =
        sharpConstantSeven * v.toReal^(2/7:ℝ) := by
  obtain ⟨μ,hμ,_⟩ := unique_centered_normalized_minimizer_seven
  obtain ⟨u,hu,he,hRatio,hVar⟩ := seven_centered_minimizer_optimal_ratio hμ.1 hμ.2
  let r := (v.toReal/unitVolumeSeven)^((7:ℝ)⁻¹)
  obtain ⟨hr,hcap,hVal⟩ := dimensionSeven_volume_scale_cap hv hvt
  change 0 < r at hr
  change unitCap Space=v⁻¹*ENNReal.ofReal (r^7) at hcap
  change r^2 * shellVarianceScalarSeven optimalRatioSeven =
    sharpConstantSeven * v.toReal^(2/7:ℝ) at hVal
  let a := u^((7:ℝ)⁻¹)
  let b := (u+1)^((7:ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hab : a < b := Real.rpow_lt_rpow hu.le (by linarith) (by norm_num)
  have hShell : μ = ((unitCap Space) • (volume : Measure Space)).restrict (shell (a^2) (b^2)) := by
    rw [he,volumeShellMeasure]
    congr 1
    unfold shell
    rw [← volumeShell_eq_squaredShell Space (sq_nonneg a) (sq_nonneg b),
      Real.sqrt_sq ha.le,Real.sqrt_sq hb.le,finrank_space,
      show a^7=u from Real.rpow_inv_natCast_pow hu.le (by decide),
      show b^7=u+1 from Real.rpow_inv_natCast_pow (by positivity) (by decide)]
  have hμ' := centered_optimal_map_scale hr hcap hμ.1 hμ.2
  let x := r^2*a^2
  let y := r^2*b^2
  have hMap : μ.map (fun z : Space => r • z)=uniformOn v (shell x y) := by
    rw [hShell,map_scaled_shell hr,uniformOn]
    have hp : 0 < r^7 := pow_pos hr _
    rw [hcap,mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top,mul_one]
  have hRat : Real.sqrt x / Real.sqrt y = optimalRatioSeven := by
    unfold x y
    rw [← mul_pow,← mul_pow,Real.sqrt_sq (mul_nonneg hr.le ha.le),
      Real.sqrt_sq (mul_nonneg hr.le hb.le)]
    change a/b=optimalRatioSeven at hRatio
    rwa [mul_div_mul_left _ _ hr.ne']
  have hVal' : pairDistanceVariance (uniformOn v (shell (E:=Space) x y)) =
      sharpConstantSeven * v.toReal^(2/7:ℝ) := by
    let _ := hμ.1.probability
    rw [← hMap,pairDistanceVariance_map_positive_smul μ hr,hVar,hVal]
  rw [hMap] at hμ'
  exact ⟨x,y,by unfold x; positivity,
    mul_lt_mul_of_pos_left ((sq_lt_sq₀ ha.le hb.le).mpr hab) (sq_pos_of_pos hr),
    hRat,hμ'.1,hμ'.2,hVal'⟩

#print axioms exact_shell_benchmark_seven
end VarianceDSeven

namespace VarianceDSeven
open VarianceCut VarianceDGeFive DistanceVariancePolar DistanceVarianceSet

theorem canonical_shell_finite_variance_seven
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = optimalRatioSeven ∧
      pairDistanceVariance (uniformOn v (shell (E:=Space) a b)) =
        sharpConstantSeven * v.toReal^(2/7:ℝ) ∧
      SetCompetitor v (shell (E:=Space) a b) ∧
      (∀ S : Set Space, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E:=Space) a b)) ≤ pairVariance (uniformOn v S)) ∧
      (∀ S : Set Space, SetCompetitor v S →
        (∀ T : Set Space, SetCompetitor v T →
          pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
        ∃ z : Space, S =ᵐ[(volume : Measure Space)] (fun x : Space => x-z) ⁻¹' shell a b) := by
  obtain ⟨a,b,ha,hab,hRatio,hm,hmin,hVal⟩ := exact_shell_benchmark_seven v hv hvt
  let μ := uniformOn v (shell (E:=Space) a b)
  have hμ := And.intro hm hmin
  have huniq (ν : Measure Space) (hν : CenteredCappedLaw v⁻¹ ν ∧
      (∀ ξ : Measure Space, CenteredCappedLaw v⁻¹ ξ → pairDistanceVariance ν ≤ pairDistanceVariance ξ)) :
      ν = μ := by
    let r := ((v.toReal/unitVolumeSeven)^((7:ℝ)⁻¹))⁻¹
    obtain ⟨hr₀,hcap,_⟩ := dimensionSeven_volume_scale_cap hv hvt
    have hr : 0 < r := inv_pos.mpr hr₀
    have hcap' : v⁻¹=unitCap Space*ENNReal.ofReal (r^(Module.finrank ℝ Space)) := by
      rw [finrank_space,hcap]
      unfold r
      rw [inv_pow,mul_assoc,← ENNReal.ofReal_mul (pow_pos hr₀ _).le,
        mul_inv_cancel₀ (pow_pos hr₀ _).ne',ENNReal.ofReal_one,mul_one]
    have hs : ({ξ : Measure Space | CenteredCappedLaw (unitCap Space) ξ ∧
        ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
          pairDistanceVariance ξ ≤ pairDistanceVariance ν}).Subsingleton := by
      obtain ⟨ξ,_,hu⟩ := unique_centered_normalized_minimizer_seven
      intro x hx y hy
      exact (hu x hx).trans (hu y hy).symm
    exact centered_minimizer_unique_transport_seven hr hcap' hs hν.1 hm hν.2 hmin
  let S₀ : Set Space := shell a b
  have hμS : μ = uniformOn v S₀ := rfl
  let : IsProbabilityMeasure μ := hμ.1.probability
  have hV : (volume : Measure Space) S₀ = v := by
    have e := measure_univ (μ := μ)
    rw [hμS,uniformOn,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] at e
    have e' := congrArg (fun u : ℝ≥0∞ => v*u) e
    simpa only [← mul_assoc,ENNReal.mul_inv_cancel hv hvt,one_mul,mul_one] using e'
  have hS₀ : SetCompetitor v S₀ := by
    refine ⟨shell_measurable a b,hV,?_⟩
    rw [← hμS]
    exact (second_iff_pair_second μ).mp hμ.1.h₂
  have comp : ∀ S : Set Space, SetCompetitor v S →
      ∃ z : Space, ∃ ν : Measure Space, CenteredCappedLaw v⁻¹ ν ∧
        ν = uniformOn v ((fun x : Space => x-z) ⁻¹' S) ∧
          pairVariance ν = pairVariance (uniformOn v S) := by
    intro S h
    let σ := uniformOn v S
    let z := ∫ x : Space, x ∂σ
    let : IsProbabilityMeasure σ := uniformOn_probability v S hv hvt h.2.1
    refine ⟨-z,σ.map (fun x : Space => x + -z),?_,uniformOn_translate v S (-z),
      variance_map_add σ (-z)⟩
    have hν := recenter_cap v⁻¹ σ (uniformOn_cap v S) ((second_iff_pair_second σ).mpr h.2.2)
    exact ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
  refine ⟨a,b,ha,hab,hRatio,hVal,hS₀,?_,?_⟩
  · intro S hS
    obtain ⟨z,ν,hν,_,hvar⟩ := comp S hS
    rw [← show μ=uniformOn v (shell (E:=Space) a b) from hμS,← hvar]
    exact hμ.2 ν hν
  · intro S hS hsmin
    obtain ⟨z,ν,hν,hνS,hvar⟩ := comp S hS
    have hνmin : ∀ ξ : Measure Space, CenteredCappedLaw v⁻¹ ξ → pairDistanceVariance ν ≤ pairDistanceVariance ξ := by
      intro ξ hξ
      change pairVariance ν ≤ pairVariance ξ
      rw [hvar]
      exact (hsmin S₀ hS₀).trans (hμS ▸ hμ.2 ξ hξ)
    have hνμ := huniq ν ⟨hν,hνmin⟩
    have hae : ((fun x : Space => x-z) ⁻¹' S) =ᵐ[(volume : Measure Space)] S₀ :=
      uniformOn_same_law_ae v hvt ((by fun_prop : Measurable (fun x : Space => x-z)) hS.1)
        (shell_measurable a b) (hνS.symm.trans (hνμ.trans hμS))
    have hp : MeasurePreserving (fun x : Space => x+z) volume volume := measurePreserving_add_right volume z
    have he := hp.quasiMeasurePreserving.tendsto_ae.eventually hae
    refine ⟨-z,?_⟩
    filter_upwards [he] with x hx
    change (x+z-z ∈ S) = (x+z ∈ S₀) at hx
    change (x ∈ S) = (x-(-z) ∈ S₀)
    simpa only [add_sub_cancel_right,sub_neg_eq_add] using hx



theorem prescribed_volume_dim_seven_canonical_shell_evariance
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = optimalRatioSeven ∧
      pairEvariance (uniformOn v (shell (E:=Space) a b)) = ENNReal.ofReal (sharpConstantSeven * v.toReal^(2/7:ℝ)) ∧ SetCompetitor v (shell (E:=Space) a b) ∧
      (∀ S : Set Space, MeasurableSet S → (volume : Measure Space) S = v →
        pairEvariance (uniformOn v (shell (E:=Space) a b)) ≤ pairEvariance (uniformOn v S)) ∧
      (∀ S : Set Space, MeasurableSet S → (volume : Measure Space) S = v →
        (∀ T : Set Space, MeasurableSet T → (volume : Measure Space) T = v →
          pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
        (∃ z : Space, S =ᵐ[(volume : Measure Space)] (fun x : Space => x-z) ⁻¹' shell a b) ∧
        ∀ K : Set Space, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure Space)] S)) := by
  obtain ⟨a,b,ha,hab,hRatio,hVal,hB,hmin,hclass⟩ := canonical_shell_finite_variance_seven v hv hvt
  let B := shell (E:=Space) a b
  have probability (S : Set Space) (hvol : (volume : Measure Space) S = v) :
      IsProbabilityMeasure (uniformOn v S) := uniformOn_probability v S hv hvt hvol
  let _ := probability B hB.2.1
  have hbeq : pairEvariance (uniformOn v B) = ENNReal.ofReal (pairVariance (uniformOn v B)) := by
    rw [pairEvariance_eq,if_pos hB.2.2]
  refine ⟨a,b,ha,hab,hRatio,?_,hB,?_,?_⟩
  · rw [show shell a b = B from rfl,hbeq]
    exact congrArg ENNReal.ofReal hVal
  · intro S hS hvol
    let _ := probability S hvol
    rw [show shell a b = B from rfl,hbeq,pairEvariance_eq]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (hmin S ⟨hS,hvol,h⟩)
    · exact le_top
  · intro S hS hvol hopt
    let _ := probability S hvol
    have hfin : Integrable (fun p : Space × Space => ‖p.1 - p.2‖^2)
        ((uniformOn v S).prod (uniformOn v S)) := by
      by_contra hn
      have hh := hopt B hB.1 hB.2.1
      rw [hbeq,pairEvariance_eq,if_neg hn] at hh
      exact ENNReal.ofReal_ne_top (top_unique hh)
    have hSC : SetCompetitor v S := ⟨hS,hvol,hfin⟩
    have hopt' : ∀ T : Set Space, SetCompetitor v T →
        pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T) := by
      intro T hT
      let _ := probability T hT.2.1
      have hh := hopt T hT.1 hT.2.1
      rw [pairEvariance_eq,pairEvariance_eq,if_pos hfin,if_pos hT.2.2] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (pairVariance_nonneg _ hT.2.2)).mp hh
    exact ⟨hclass S hSC hopt',fun _ hK =>
      optimizer_dim_ge_five_no_convex_representative v hv hvt (by rw [finrank_space]; decide) hSC hopt' hK⟩

#print axioms canonical_shell_finite_variance_seven
#print axioms prescribed_volume_dim_seven_canonical_shell_evariance
end VarianceDSeven

