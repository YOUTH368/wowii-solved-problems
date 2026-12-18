import MiddleShellGeometry
import OddMiddleDerivative
import OddMiddleWrappers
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




open Set Filter MeasureTheory Metric DistanceVariancePolar VarianceCut
  VarianceRadialSeries GenericAngularODE VarianceAngularSeries VarianceDGeFive

namespace VarianceShellSeries
noncomputable section

theorem cast_middle_coef_eq_angular (n j : ℕ) :
    (MiddleZ.coef (n+1) j : ℝ)=angularCoeff (sphereExponent n) j := by
  induction j with
  | zero => simp [MiddleZ.coef,angularCoeff]
  | succ j ih =>
    rw [MiddleZ.coef,angularCoeff]
    push_cast
    rw [ih]
    unfold angularRatio sphereExponent
    have H : (0:ℝ) < (2*(j:ℝ)+(n:ℝ)+1) := by positivity
    have H' : (0:ℝ) < (j:ℝ)+1 := by positivity
    have e1 : ((j:ℝ)-1/2)*((j:ℝ)-((n:ℝ)/2-1+1)) =
        ((2*(j:ℝ)-1)*(2*(j:ℝ)-(n:ℝ)))/4 := by ring
    have e2 : (j:ℝ)+((n:ℝ)/2-1+3/2) = (2*(j:ℝ)+(n:ℝ)+1)/2 := by ring
    rw [e1,e2]
    rw [show 2*(j:ℝ)+((n:ℝ)+1)=2*(j:ℝ)+(n:ℝ)+1 by ring]
    field_simp [H.ne',H'.ne']
    ring

theorem odd_volume_coeff_zero (k j : ℕ) (hj : k < j) :
    angularCoeff (sphereExponent (2*k)) j=0 := by
  apply angSequence_finite (c:=(k:ℝ)+1/2) (k:=k) _ j hj
  intro m
  change angularCoeff (sphereExponent (2*k)) m * angularRatio (sphereExponent (2*k)) m = _
  simp only [angularRatio,sphereExponent,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

theorem odd_eval_wTerm (d j : ℕ) (t : ℝ) :
    MiddleZ.qev (MiddleZ.wTerm d j) t =
      (MiddleZ.coef d j : ℝ)*radialWTerm d j t := by
  unfold MiddleZ.wTerm
  simp only [MiddleZ.Odd.qev_add,MiddleZ.Odd.qev_mono,pow_zero]
  push_cast
  unfold radialWTerm
  push_cast
  ring

theorem qev_odd_foldl (d : ℕ) (l : List ℕ) (a : List ℚ) (t : ℝ) :
    MiddleZ.qev (l.foldl (fun acc j => MiddleZ.ratAdd acc (MiddleZ.wTerm d j)) a) t =
      MiddleZ.qev a t + (l.map (fun j => (MiddleZ.coef d j : ℝ)*radialWTerm d j t)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons,ih,MiddleZ.Odd.qev_add,odd_eval_wTerm,List.map_cons,List.sum_cons]
    ring

theorem odd_seriesW_eq_eval (k : ℕ) (t : ℝ) :
    seriesW (2*k+1) (angularCoeff (sphereExponent (2*k))) t =
      MiddleZ.qev (MiddleZ.Odd.wExact (2*k+1)) t := by
  unfold seriesW MiddleZ.Odd.wExact
  rw [qev_odd_foldl]
  have hm : (2*k+1+1)/2=k+1 := by omega
  rw [hm]
  simp only [MiddleZ.qev,zero_add,Rat.cast_zero,mul_zero]
  rw [tsum_eq_sum (s:=Finset.range (k+1))]
  · rw [← List.toFinset_range, List.sum_toFinset _ (List.nodup_range)]
    simp_rw [cast_middle_coef_eq_angular]
  · intro j hj
    have h : k < j := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj
    rw [odd_volume_coeff_zero k j h,zero_mul]

theorem odd_shell_variance_scalar (k : ℕ) (t : ℝ) :
    shellVarianceScalar (2*k+1) (angularCoeff (sphereExponent (2*k))) t =
      MiddleZ.Odd.objective (2*k+1) t := by
  unfold shellVarianceScalar MiddleZ.Odd.objective MiddleZ.Odd.nExact
  rw [odd_seriesW_eq_eval]
  simp only [MiddleZ.Odd.qev_add,MiddleZ.Odd.qev_sc,MiddleZ.Odd.qev_mul,MiddleZ.Odd.qev_mono,
    MiddleZ.qev,Rat.cast_one,Rat.cast_neg,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat,neg_mul,one_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem actual_odd_shell_variance_objective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {k : ℕ} (hk : 1 ≤ k) (hd : Module.finrank ℝ E=2*k+1) {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure E u (u+1)) =
      MiddleZ.Odd.objective (2*k+1) (normalizedRatio (2*k+1) u) := by
  rw [actual_shell_variance_explicit_ambient (E:=E) (n:=2*k) (by omega) hd hu,
    odd_shell_variance_scalar]

theorem actual_odd_unique_centered_of_certificate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {k : ℕ} (hk : 2 ≤ k) (hd : Module.finrank ℝ E=2*k+1)
    (p : List Int) (D : Int) (h : MiddleZ.Odd.exactOddRow (2*k+1) p D)
    (hr : ∃! t : ℝ, t ∈ Ioo 0 1 ∧ MiddleZ.qev (MiddleZ.Odd.fExact (2*k+1)) t=0) :
    ∃! μ : Measure E, CenteredCappedLaw (unitCap E) μ ∧
      ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨t,ht,htuniq⟩ := MiddleZ.Odd.objective_unique_stationary (2*k+1)
    (by omega) p D h hr
  apply VarianceShellReduction.unique_centered_minimizer_of_unique_stationary E hd
    (MiddleZ.Odd.objective (2*k+1)) (actual_odd_shell_variance_objective (by omega) hd)
    (by omega)
  intro x y hx hy hxs hys
  exact (htuniq x ⟨hx,hxs⟩).trans (htuniq y ⟨hy,hys⟩).symm

#print axioms actual_odd_shell_variance_objective
#print axioms actual_odd_unique_centered_of_certificate
end
end VarianceShellSeries


namespace VarianceShellSeries
open VarianceMiddleBorel MiddleZ.Odd DistanceVarianceSet
open scoped ENNReal
noncomputable section

def midOddLowerNumerator (k : ℕ) : ℕ := match k with
  | 6 => 78659715
  | 7 => 81731501
  | 8 => 84021818
  | 9 => 85797683
  | 10 => 87216046
  | 11 => 88375542
  | 12 => 89341412
  | 13 => 90158587
  | 14 => 90859051
  | 15 => 91466202
  | _ => 0

theorem middle_odd_checked_bracket {k : ℕ} (h₁ : 6 ≤ k) (h₂ : k ≤ 15)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (htz : MiddleZ.qev (fExact (2*k+1)) t=0) :
    t ∈ Ioo ((midOddLowerNumerator k:ℝ)/100000000)
      (((midOddLowerNumerator k:ℝ)+1)/100000000) := by
  interval_cases k
  · convert scalar_root13.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root15.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root17.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root19.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root21.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root23.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root25.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root27.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root29.2 t ht htz using 1; norm_num [midOddLowerNumerator]
  · convert scalar_root31.2 t ht htz using 1; norm_num [midOddLowerNumerator]

theorem certify_middle_odd {k : ℕ} (h₁ : 6 ≤ k) (h₂ : k ≤ 15) :
    ∃ (p : List Int) (D : Int), exactOddRow (2*k+1) p D ∧
      (∃! t : ℝ, t ∈ Ioo 0 1 ∧ MiddleZ.qev (fExact (2*k+1)) t = 0) := by
  interval_cases k
  · exact ⟨_,_,norm13,scalar_root13.1⟩
  · exact ⟨_,_,norm15,scalar_root15.1⟩
  · exact ⟨_,_,norm17,scalar_root17.1⟩
  · exact ⟨_,_,norm19,scalar_root19.1⟩
  · exact ⟨_,_,norm21,scalar_root21.1⟩
  · exact ⟨_,_,norm23,scalar_root23.1⟩
  · exact ⟨_,_,norm25,scalar_root25.1⟩
  · exact ⟨_,_,norm27,scalar_root27.1⟩
  · exact ⟨_,_,norm29,scalar_root29.1⟩
  · exact ⟨_,_,norm31,scalar_root31.1⟩

theorem middle_odd_normalized_benchmark {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {k : ℕ} (h₁ : 6 ≤ k) (h₂ : k ≤ 15) (hd : Module.finrank ℝ E = 2*k+1) :
    ∃ t ∈ Ioo (0:ℝ) 1, MiddleZ.qev (fExact (2*k+1)) t=0 ∧
      (∃! μ : Measure E, NormalizedOpt μ) ∧
      NormalizedBenchmark (E:=E) t (objective (2*k+1) t) := by
  obtain ⟨p,D,h,r⟩ := certify_middle_odd h₁ h₂
  obtain ⟨t,⟨ht,htr⟩,hu⟩ := r
  have huniq := actual_odd_unique_centered_of_certificate (E:=E) (by omega) hd p D h
    ⟨t,⟨ht,htr⟩,hu⟩
  refine ⟨t,ht,htr,huniq,?_⟩
  intro μ hμ
  let F := objective (2*k+1)
  obtain ⟨u,hu₀,he,hI,hstat,hv⟩ :=
    VarianceShellReduction.centered_minimizer_ratio_stationary E hd F
      (actual_odd_shell_variance_objective (by omega) hd) hμ.1 hμ.2 (by omega)
  have hzero := (objective_stationary (2*k+1) (by omega) p D h _ hI).mp hstat
  have heq := hu _ ⟨hI,hzero⟩
  rw [heq] at hv
  exact ⟨u,hu₀,he,by simpa only [hd] using heq,hv⟩

theorem prescribed_volume_middle_odd_canonical_shell_evariance {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {k : ℕ} (h₁ : 6 ≤ k) (h₂ : k ≤ 15) (hd : Module.finrank ℝ E = 2*k+1)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ t ∈ Ioo (0:ℝ) 1, MiddleZ.qev (fExact (2*k+1)) t=0 ∧
      t ∈ Ioo ((midOddLowerNumerator k:ℝ)/100000000)
        (((midOddLowerNumerator k:ℝ)+1)/100000000) ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ Real.sqrt a / Real.sqrt b = t ∧
        pairEvariance (uniformOn v (shell (E:=E) a b)) =
          ENNReal.ofReal (sharpConstant (E:=E) (objective (2*k+1) t) * v.toReal^(2/(Module.finrank ℝ E:ℝ))) ∧
        SetCompetitor v (shell (E:=E) a b) ∧
        (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
          pairEvariance (uniformOn v (shell (E:=E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
        (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
          (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
            pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
          (∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' shell a b) ∧
          ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨t,ht,htr,hU,hBench⟩ := middle_odd_normalized_benchmark (E:=E) h₁ h₂ hd
  exact ⟨t,ht,htr,middle_odd_checked_bracket h₁ h₂ ht htr,prescribed_volume_canonical_shell_evariance (by omega) hU hBench v hv hvt⟩

#print axioms middle_odd_normalized_benchmark
#print axioms prescribed_volume_middle_odd_canonical_shell_evariance
end
end VarianceShellSeries
