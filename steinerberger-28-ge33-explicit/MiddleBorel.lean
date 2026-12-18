import MiddleShellGeometry
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace VarianceMiddleBorel
open VarianceCut VarianceDGeFive DistanceVarianceSet DistanceVariancePolar
open scoped ENNReal Topology
open VarianceRadialSeries VarianceShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "D" => Module.finrank ℝ E

omit [Nontrivial E] in
theorem centered_optimal_map_scale {c C : ℝ≥0∞} {μ : Measure E} {r : ℝ}
    (hr : 0 < r) (hcap : c=C*ENNReal.ofReal (r^D))
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    CenteredCappedLaw C (μ.map (fun x : E => r • x)) ∧
      (∀ ν : Measure E, CenteredCappedLaw C ν →
        pairDistanceVariance (μ.map (fun x : E => r • x)) ≤ pairDistanceVariance ν) := by
  let g (x : E) := r • x
  let f (x : E) := r⁻¹ • x
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hfg : g ∘ f = id := by
    funext x
    change r • (r⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hinv : (r⁻¹:ℝ)>0 := inv_pos.mpr hr
  have hwp : 0 < r^D := pow_pos hr _
  have hcancel : c*(ENNReal.ofReal (r^D))⁻¹=C := by
    rw [hcap,mul_assoc,← ENNReal.ofReal_inv_of_pos hwp,← ENNReal.ofReal_mul hwp.le,
      mul_inv_cancel₀ hwp.ne',ENNReal.ofReal_one,mul_one]
  have hcap' : C*(ENNReal.ofReal ((r⁻¹)^D))⁻¹=c := by
    rw [inv_pow,ENNReal.ofReal_inv_of_pos hwp,inv_inv,hcap]
  have hM := ballLaw_dilate_centeredCap (Space:=E) hμ hr
  rw [hcancel] at hM
  refine ⟨hM,?_⟩
  intro ζ hζ
  have hζ' := ballLaw_dilate_centeredCap (Space:=E) hζ hinv
  rw [hcap'] at hζ'
  let _ := hμ.probability
  let _ := hζ'.probability
  have hh := mul_le_mul_of_nonneg_left (hmin _ hζ') (sq_nonneg r)
  rw [← pairDistanceVariance_map_positive_smul μ hr,
    ← pairDistanceVariance_map_positive_smul (ζ.map f) hr] at hh
  change pairDistanceVariance (μ.map g)≤pairDistanceVariance ((ζ.map f).map g) at hh
  rwa [Measure.map_map hg hf,hfg,Measure.map_id] at hh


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
    change r⁻¹ • (r • x)=x
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  change μ.map g=ν.map g at h
  have hh := congrArg (fun α : Measure E => α.map f) h
  simpa only [Measure.map_map hf hg,he,Measure.map_id] using hh

omit [Nontrivial E] in
theorem centered_minimizer_unique_transport {c C : ℝ≥0∞}
    {r : ℝ} (hr : 0 < r) (hcap : c=C*ENNReal.ofReal (r^D))
    (hn : ({μ : Measure E | CenteredCappedLaw C μ ∧
      ∀ ν : Measure E, CenteredCappedLaw C ν → pairDistanceVariance μ ≤ pairDistanceVariance ν}).Subsingleton)
    {μ ν : Measure E} (hm : CenteredCappedLaw c μ) (hv : CenteredCappedLaw c ν)
    (hμ : ∀ ζ : Measure E, CenteredCappedLaw c ζ → pairDistanceVariance μ ≤ pairDistanceVariance ζ)
    (hν : ∀ ζ : Measure E, CenteredCappedLaw c ζ → pairDistanceVariance ν ≤ pairDistanceVariance ζ) :
    μ=ν := by
  apply map_positive_smul_measure_injective hr
  exact hn (centered_optimal_map_scale hr hcap hm hμ)
    (centered_optimal_map_scale hr hcap hv hν)

omit [Nontrivial E] in
theorem map_scaled_shell {c : ℝ≥0∞} {a b r : ℝ} (hr : 0 < r) :
    (((c • (volume : Measure E)).restrict (shell a b)).map (fun x : E => r • x)) =
      ((c*(ENNReal.ofReal (r^D))⁻¹) • (volume : Measure E)).restrict (shell (r^2*a) (r^2*b)) := by
  let g (x : E) := r • x
  let C : Measure E := c • (volume : Measure E)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' (shell (r^2*a) (r^2*b)) = shell a b := by
    ext x
    change (r^2*a≤ ‖r•x‖^2 ∧ ‖r•x‖^2 ≤ r^2*b) ↔ (a≤ ‖x‖^2 ∧ ‖x‖^2≤b)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,
      mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr),mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr)]
  have hscale : C.map g = (c*(ENNReal.ofReal (r^D))⁻¹) • (volume : Measure E) := by
    unfold C g
    rw [Measure.map_smul,Measure.map_addHaar_smul volume hr.ne',
      abs_of_pos (inv_pos.mpr (pow_pos hr _)),ENNReal.ofReal_inv_of_pos (pow_pos hr _),smul_smul]
  change (C.restrict _).map g=_
  rw [← hscale]
  ext U hU
  rw [Measure.map_apply hg hU,Measure.restrict_apply (hg hU),Measure.restrict_apply hU,
    ← hpre,← preimage_inter,Measure.map_apply hg (hU.inter (shell_measurable _ _))]

noncomputable def unitVolume (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  ((volume : Measure E) (ball (0:E) 1)).toReal

noncomputable def sharpConstant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℝ) : ℝ :=
  m * unitVolume (E:=E)^(-2/(Module.finrank ℝ E:ℕ):ℝ)

omit [Nontrivial E] in
theorem unitVolume_pos : 0 < unitVolume (E:=E) :=
  ENNReal.toReal_pos (unit_volume_pos (Space:=E)).ne' (unit_volume_lt_top (Space:=E)).ne

omit [Nontrivial E] in
theorem unitVolume_eq : ((volume : Measure E) (ball (0:E) 1)) =
    ENNReal.ofReal (unitVolume (E:=E)) :=
  (ENNReal.ofReal_toReal unit_volume_lt_top.ne).symm

def NormalizedOpt (μ : Measure E) : Prop :=
  CenteredCappedLaw (unitCap E) μ ∧
    ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → pairDistanceVariance μ ≤ pairDistanceVariance ν

def NormalizedBenchmark (t m : ℝ) : Prop :=
  ∀ μ : Measure E, NormalizedOpt μ → ∃ u > 0,
    μ = volumeShellMeasure E u (u+1) ∧ normalizedRatio D u = t ∧ pairDistanceVariance μ = m

theorem volume_scale_cap (m : ℝ) {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    let r := (v.toReal/unitVolume (E:=E))^((D:ℝ)⁻¹)
    0 < r ∧ unitCap E=v⁻¹*ENNReal.ofReal (r^D) ∧
      r^2 * m =
        (sharpConstant (E:=E) m) * v.toReal^(2/(D:ℝ)) := by
  intro r
  have hW : 0 < unitVolume (E:=E) := unitVolume_pos
  have hvR : 0 < v.toReal := ENNReal.toReal_pos hv hvt
  have hRV : 0 < v.toReal/unitVolume (E:=E) := div_pos hvR hW
  have hV₀ : ENNReal.ofReal (unitVolume (E:=E)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hW
  have hpow : ENNReal.ofReal (r^D)=v/ENNReal.ofReal (unitVolume (E:=E)) := by
    have hr6 : r^D=v.toReal/unitVolume (E:=E) := Real.rpow_inv_natCast_pow hRV.le (Module.finrank_pos.ne' : D≠0)
    rw [hr6, ← show (ENNReal.ofReal (unitVolume (E:=E))).toReal=unitVolume (E:=E) from ENNReal.toReal_ofReal hW.le,
      ← ENNReal.toReal_div, ENNReal.ofReal_toReal (ENNReal.div_ne_top hvt hV₀)]
    rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  refine ⟨Real.rpow_pos_of_pos hRV _,?_,?_⟩
  · rw [hpow,unitCap,unitVolume_eq]
    rw [show v / ENNReal.ofReal (unitVolume (E:=E)) = v * (ENNReal.ofReal (unitVolume (E:=E)))⁻¹ from
      div_eq_mul_inv _ _, ← mul_assoc, ENNReal.inv_mul_cancel hv hvt,one_mul]
  · unfold r sharpConstant
    rw [← Real.rpow_mul_natCast hRV.le,show ((D:ℝ)⁻¹)*(2:ℕ)=2/(D:ℝ) by ring,
      Real.div_rpow hvR.le hW.le,show (-2/(D:ℝ))=-(2/(D:ℝ)) by ring,Real.rpow_neg hW.le]
    ring

#print axioms centered_optimal_map_scale
#print axioms map_scaled_shell
#print axioms volume_scale_cap


theorem exact_shell_benchmark {t m : ℝ} (hU : ∃! μ : Measure E, NormalizedOpt μ)
    (hBench : NormalizedBenchmark (E:=E) t m)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = t ∧
      CenteredCappedLaw v⁻¹ (uniformOn v (shell (E:=E) a b)) ∧
      (∀ ν : Measure E, CenteredCappedLaw v⁻¹ ν →
        pairDistanceVariance (uniformOn v (shell (E:=E) a b)) ≤ pairDistanceVariance ν) ∧
      pairDistanceVariance (uniformOn v (shell (E:=E) a b)) =
        (sharpConstant (E:=E) m) * v.toReal^(2/(D:ℝ)) := by
  obtain ⟨μ,hμ,_⟩ := hU
  obtain ⟨u,hu,he,hRatio,hVar⟩ := hBench μ hμ
  let r := (v.toReal/unitVolume (E:=E))^((D:ℝ)⁻¹)
  obtain ⟨hr,hcap,hVal⟩ := volume_scale_cap (E:=E) m hv hvt
  change 0 < r at hr
  change unitCap E=v⁻¹*ENNReal.ofReal (r^D) at hcap
  change r^2 * m =
    (sharpConstant (E:=E) m) * v.toReal^(2/(D:ℝ)) at hVal
  let a := u^((D:ℝ)⁻¹)
  let b := (u+1)^((D:ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hDnat : 0 < D := Module.finrank_pos
  have hD : (0:ℝ) < D := by exact_mod_cast hDnat
  have hab : a < b := Real.rpow_lt_rpow hu.le (by linarith) (inv_pos.mpr hD)
  have hShell : μ = ((unitCap E) • (volume : Measure E)).restrict (shell (a^2) (b^2)) := by
    rw [he,volumeShellMeasure]
    congr 1
    unfold shell
    rw [← volumeShell_eq_squaredShell E (sq_nonneg a) (sq_nonneg b),
      Real.sqrt_sq ha.le,Real.sqrt_sq hb.le,
      show a^D=u from Real.rpow_inv_natCast_pow hu.le (Module.finrank_pos.ne' : D≠0),
      show b^D=u+1 from Real.rpow_inv_natCast_pow (by positivity) (Module.finrank_pos.ne' : D≠0)]
  have hμ' := centered_optimal_map_scale hr hcap hμ.1 hμ.2
  let x := r^2*a^2
  let y := r^2*b^2
  have hMap : μ.map (fun z : E => r • z)=uniformOn v (shell x y) := by
    rw [hShell,map_scaled_shell hr,uniformOn]
    have hp : 0 < r^D := pow_pos hr _
    rw [hcap,mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top,mul_one]
  have hRat : Real.sqrt x / Real.sqrt y = t := by
    unfold x y
    rw [← mul_pow,← mul_pow,Real.sqrt_sq (mul_nonneg hr.le ha.le),
      Real.sqrt_sq (mul_nonneg hr.le hb.le)]
    change a/b=t at hRatio
    rwa [mul_div_mul_left _ _ hr.ne']
  have hVal' : pairDistanceVariance (uniformOn v (shell (E:=E) x y)) =
      (sharpConstant (E:=E) m) * v.toReal^(2/(D:ℝ)) := by
    let _ := hμ.1.probability
    rw [← hMap,pairDistanceVariance_map_positive_smul μ hr,hVar,hVal]
  rw [hMap] at hμ'
  exact ⟨x,y,by unfold x; positivity,
    mul_lt_mul_of_pos_left ((sq_lt_sq₀ ha.le hb.le).mpr hab) (sq_pos_of_pos hr),
    hRat,hμ'.1,hμ'.2,hVal'⟩

#print axioms exact_shell_benchmark


theorem canonical_shell_finite_variance {t m : ℝ} (hU : ∃! μ : Measure E, NormalizedOpt μ)
    (hBench : NormalizedBenchmark (E:=E) t m)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = t ∧
      pairDistanceVariance (uniformOn v (shell (E:=E) a b)) =
        (sharpConstant (E:=E) m) * v.toReal^(2/(D:ℝ)) ∧
      SetCompetitor v (shell (E:=E) a b) ∧
      (∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E:=E) a b)) ≤ pairVariance (uniformOn v S)) ∧
      (∀ S : Set E, SetCompetitor v S →
        (∀ T : Set E, SetCompetitor v T →
          pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
        ∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' shell a b) := by
  obtain ⟨a,b,ha,hab,hRatio,hm,hmin,hVal⟩ := exact_shell_benchmark hU hBench v hv hvt
  let μ := uniformOn v (shell (E:=E) a b)
  have hμ := And.intro hm hmin
  have huniq (ν : Measure E) (hν : CenteredCappedLaw v⁻¹ ν ∧
      (∀ ξ : Measure E, CenteredCappedLaw v⁻¹ ξ → pairDistanceVariance ν ≤ pairDistanceVariance ξ)) :
      ν = μ := by
    let r := ((v.toReal/unitVolume (E:=E))^((D:ℝ)⁻¹))⁻¹
    obtain ⟨hr₀,hcap,_⟩ := volume_scale_cap (E:=E) m hv hvt
    have hr : 0 < r := inv_pos.mpr hr₀
    have hcap' : v⁻¹=unitCap E*ENNReal.ofReal (r^(Module.finrank ℝ E)) := by
      rw [hcap]
      unfold r
      rw [inv_pow,mul_assoc,← ENNReal.ofReal_mul (pow_pos hr₀ _).le,
        mul_inv_cancel₀ (pow_pos hr₀ _).ne',ENNReal.ofReal_one,mul_one]
    have hs : ({ξ : Measure E | CenteredCappedLaw (unitCap E) ξ ∧
        ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν →
          pairDistanceVariance ξ ≤ pairDistanceVariance ν}).Subsingleton := by
      obtain ⟨ξ,_,hu⟩ := hU
      intro x hx y hy
      exact (hu x hx).trans (hu y hy).symm
    exact centered_minimizer_unique_transport hr hcap' hs hν.1 hm hν.2 hmin
  let S₀ : Set E := shell a b
  have hμS : μ = uniformOn v S₀ := rfl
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
  refine ⟨a,b,ha,hab,hRatio,hVal,hS₀,?_,?_⟩
  · intro S hS
    obtain ⟨z,ν,hν,_,hvar⟩ := comp S hS
    rw [← show μ=uniformOn v (shell (E:=E) a b) from hμS,← hvar]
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



theorem prescribed_volume_canonical_shell_evariance {t m : ℝ} (hd : 5 ≤ D) (hU : ∃! μ : Measure E, NormalizedOpt μ)
    (hBench : NormalizedBenchmark (E:=E) t m)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = t ∧
      pairEvariance (uniformOn v (shell (E:=E) a b)) = ENNReal.ofReal ((sharpConstant (E:=E) m) * v.toReal^(2/(D:ℝ))) ∧ SetCompetitor v (shell (E:=E) a b) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairEvariance (uniformOn v (shell (E:=E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
          pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
        (∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' shell a b) ∧
        ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨a,b,ha,hab,hRatio,hVal,hB,hmin,hclass⟩ := canonical_shell_finite_variance hU hBench v hv hvt
  let B := shell (E:=E) a b
  have probability (S : Set E) (hvol : (volume : Measure E) S = v) :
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
      optimizer_dim_ge_five_no_convex_representative v hv hvt (hd) hSC hopt' hK⟩

#print axioms canonical_shell_finite_variance
#print axioms prescribed_volume_canonical_shell_evariance
end VarianceMiddleBorel

