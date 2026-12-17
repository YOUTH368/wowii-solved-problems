import Dim8SphereHeight
import Dim6HighCutoff
import UniqueSphereIsotropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open Set Metric Filter MeasureTheory DistanceVariancePolar
open scoped ENNReal InnerProductSpace
namespace VarianceDEight

theorem gammaMean_eight : Steinerberger28.gammaMean 8 = 134217728/(34459425*Real.pi) := by
  have h2 := Steinerberger28.gammaMean_step 2 (by decide)
  have h4 := Steinerberger28.gammaMean_step 4 (by decide)
  have h6 := Steinerberger28.gammaMean_step 6 (by decide)
  norm_num [Steinerberger28.meanRatio] at h2 h4 h6
  rw [h6,h4,h2,Steinerberger28.gammaMean_two]
  field_simp [Real.pi_ne_zero]
  norm_num

theorem unit_ball_mean_eight :
    VarianceCut.innerSpaceMean (VarianceDGeFive.unitBallLaw Space)
      (VarianceDGeFive.unitBallLaw Space) = 134217728/(34459425*Real.pi) := by
  let _ := VarianceDGeFive.unit_ball_law_probability (Space:=Space)
  rw [VarianceDGeFive.unit_ball_mean_gamma (by rw [finrank_space]; decide),finrank_space,gammaMean_eight]

theorem eight_sphere_chord_scalar :
    (∫ t in (-1:ℝ)..1, (1-t^2)^(5/2:ℝ)*Real.sqrt (2-2*t)) = 4096/3003 := by
  let F (v : ℝ) := (2-v)^3 * v^(5/2:ℝ)
  have hpt (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      (1-t^2)^(5/2:ℝ)*Real.sqrt (2-2*t) = Real.sqrt 2*F (1+t) := by
    have h₁ : 0 ≤ 1-t := by linarith [ht.2]
    have h₂ : 0 ≤ 1+t := by linarith [ht.1]
    rw [show 1-t^2 = (1-t)*(1+t) by ring, Real.mul_rpow h₁ h₂,
      show 2-2*t=2*(1-t) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_eq_rpow (1-t)]
    unfold F
    rw [show 2-(1+t)=1-t by ring, ← Real.rpow_natCast (1-t) 3,
      show ((3:ℕ):ℝ)=(5/2:ℝ)+1/2 by norm_num,
      Real.rpow_add_of_nonneg h₁ (by norm_num) (by norm_num)]
    ring
  rw [intervalIntegral.integral_congr (fun t ht => hpt t (by simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using ht)),
    intervalIntegral.integral_const_mul]
  have hSh : (∫ t in (-1:ℝ)..1, F (1+t)) = ∫ v in (0:ℝ)..2, F v := by
    simpa only [Int.reduceNeg, add_neg_cancel, one_add_one_eq_two] using
      (intervalIntegral.integral_comp_add_left (a:=(-1:ℝ)) (b:=1) F 1)
  rw [hSh]
  have hExpand (v : ℝ) (hv : v ∈ Icc (0:ℝ) 2) :
      F v = 8*v^(5/2:ℝ)-12*v^(7/2:ℝ)+6*v^(9/2:ℝ)-v^(11/2:ℝ) := by
    unfold F
    rw [show (7/2:ℝ) = 5/2+1 by norm_num, show (9/2:ℝ) = 5/2+2 by norm_num,
      show (11/2:ℝ) = 5/2+3 by norm_num,
      Real.rpow_add_of_nonneg hv.1 (by norm_num) (by norm_num),
      Real.rpow_add_of_nonneg hv.1 (by norm_num) (by norm_num),
      Real.rpow_add_of_nonneg hv.1 (by norm_num) (by norm_num),
      Real.rpow_one]
    norm_num
    ring
  rw [intervalIntegral.integral_congr (fun t ht => hExpand t (by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] using ht))]
  have hi (b : ℝ) (hb : 0 ≤ b) :
      IntervalIntegrable (fun v : ℝ => v^b) volume 0 2 :=
    (Real.continuous_rpow_const hb).intervalIntegrable 0 2
  have h₁ := hi (5/2) (by norm_num)
  have h₂ := hi (7/2) (by norm_num)
  have h₃ := hi (9/2) (by norm_num)
  have h₄ := hi (11/2) (by norm_num)
  rw [intervalIntegral.integral_sub (((h₁.const_mul 8).sub (h₂.const_mul 12)).add (h₃.const_mul 6)) h₄,
    intervalIntegral.integral_add ((h₁.const_mul 8).sub (h₂.const_mul 12)) (h₃.const_mul 6),
    intervalIntegral.integral_sub (h₁.const_mul 8) (h₂.const_mul 12),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 5/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 7/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 9/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 11/2))]
  have hpow (k : ℕ) : (2:ℝ) ^ ((k:ℝ)+1/2) = (2:ℝ)^k*Real.sqrt 2 := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.sqrt_eq_rpow]
  rw [show (5/2:ℝ)+1 = ((3:ℕ):ℝ)+1/2 by norm_num,
    show (7/2:ℝ)+1 = ((4:ℕ):ℝ)+1/2 by norm_num,
    show (9/2:ℝ)+1 = ((5:ℕ):ℝ)+1/2 by norm_num,
    show (11/2:ℝ)+1 = ((6:ℕ):ℝ)+1/2 by norm_num,hpow,hpow,hpow,hpow]
  norm_num [Real.zero_rpow]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem sphere_eight_unit_distance_mean :
    VarianceCut.innerSpaceMean (sphereAmbientLaw Space) (sphereAmbientLaw Space) =
      65536/(15015*Real.pi) := by
  let σ := sphereAmbientLaw Space
  let _ := sphereAmbientLaw_probability Space
  let e : Space := toSpace (0,1)
  have he : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0:Transverse)‖^2+‖(1:ℝ)‖^2=1^2
    norm_num
  have hunit := sphereAmbientLaw_ae_unit Space
  have hI : Integrable (fun p : Space×Space => ‖p.1-p.2‖) (σ.prod σ) := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hunit,
      measurePreserving_snd.quasiMeasurePreserving.ae hunit] with p h₁ h₂
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [h₁,h₂]; norm_num)
  have hEq {x : Space} (hx : ‖x‖=1) :
      (∫ z : Space, ‖x-z‖ ∂σ) = ∫ z : Space, ‖e-z‖ ∂σ := by
    let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({x-e} : Set Space)).orthogonal.reflection
    have hL : L x = e := Submodule.reflection_sub (hx.trans he.symm)
    have hh := integral_map (μ := σ) L.continuous.measurable.aemeasurable
      (f := fun z => ‖L x-z‖) ((by fun_prop : Continuous (fun z => ‖L x-z‖)).aestronglyMeasurable)
    rw [show σ.map L = σ from sphereAmbientLaw_rotation Space L] at hh
    simp_rw [← L.map_sub,L.norm_map] at hh
    rw [hL] at hh
    exact hh.symm
  change (∫ p : Space×Space, ‖p.1-p.2‖ ∂σ.prod σ) = _
  rw [integral_prod _ hI]
  have hAE : (fun x : Space => ∫ z : Space, ‖x-z‖ ∂σ) =ᵐ[σ]
      fun _ => ∫ z : Space, ‖e-z‖ ∂σ := by
    filter_upwards [hunit] with x hx
    exact hEq hx
  rw [integral_congr_ae hAE]
  simp only [integral_const,probReal_univ,one_smul]
  have ha : (fun x : Space => ‖e-x‖) =ᵐ[σ] fun x => Real.sqrt (2-2*x.snd) := by
    filter_upwards [hunit] with x hx
    have hinner : ⟪e,x⟫_ℝ = x.snd := by
      rw [WithLp.prod_inner_apply]
      change ⟪(0:Transverse),x.fst⟫_ℝ+ ⟪(1:ℝ),x.snd⟫_ℝ = x.snd
      simp [RCLike.inner_apply]
    have hs : ‖e-x‖^2 = 2-2*x.snd := by
      rw [norm_sub_sq_real,he,hx,hinner]
      ring
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  rw [integral_congr_ae ha]
  change (∫ x : Space, Real.sqrt (2-2*x.snd) ∂sphereAmbientLaw Space) = _
  rw [sphere_eight_height_integral (fun t : ℝ => Real.sqrt (2-2*t)) (by fun_prop),eight_sphere_chord_scalar]
  field_simp [Real.pi_ne_zero]
  norm_num

#print axioms sphere_eight_unit_distance_mean

#print axioms unit_ball_mean_eight
#print axioms eight_sphere_chord_scalar
end VarianceDEight

namespace VarianceDEight
open VarianceCut VarianceKernelAverage
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem fixed_second_moment_sphere_bound_eight (μ : Measure Space)
    [IsProbabilityMeasure μ] (h₂ : Integrable (fun x : Space => ‖x‖^2) μ)
    (q : ℝ) (hq : 0 < q) (hq₀ : (∫ x : Space, ‖x‖^2 ∂μ) = q) :
    innerSpaceMean μ μ ≤ Real.sqrt q*(65536/(15015*Real.pi)) := by
  let σ := sphereAmbientLaw Space
  let _ := sphereAmbientLaw_probability Space
  let r := Real.sqrt q
  let f (x : Space) := r⁻¹ • x
  let ν := μ.map f
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hf : Measurable f := by unfold f; fun_prop
  let _ : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hf.aemeasurable
  have hν₂ : Integrable (fun x : Space => ‖x‖^2) ν :=
    finite_second_moment_map_positive_smul μ (inv_pos.mpr hr) h₂
  have hν₁ : Integrable (fun x : Space => ‖x‖) ν := by
    apply ((integrable_const (1:ℝ)).add hν₂).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (show ‖x‖ ≤ 1+‖x‖^2 by nlinarith [sq_nonneg (‖x‖-1/2)])
  have hνq : (∫ x : Space, ‖x‖^2 ∂ν) = 1 := by
    change (∫ x : Space, ‖x‖^2 ∂μ.map f) = _
    rw [integral_map hf.aemeasurable (by fun_prop)]
    simp_rw [f, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,mul_pow]
    rw [integral_const_mul,hq₀,inv_pow,show r^2=q from Real.sq_sqrt hq.le]
    field_simp
  have h := VarianceDSix.spherical_mean_dominates_unit_second_moment (by rw [finrank_space]; decide)
    ν σ hν₁ hν₂ hνq (sphereAmbientLaw_rotation Space) (sphereAmbientLaw_ae_unit Space)
  change innerSpaceMean (μ.map (fun x : Space => r⁻¹ • x))
    (μ.map (fun x : Space => r⁻¹ • x)) ≤ innerSpaceMean (sphereAmbientLaw Space) (sphereAmbientLaw Space) at h
  rw [VarianceDGeFive.innerSpaceMean_smul_dilation μ (inv_pos.mpr hr),sphere_eight_unit_distance_mean] at h
  rw [← div_eq_inv_mul] at h
  exact ((div_le_iff₀ hr).mp h).trans_eq (mul_comm _ _)

theorem pair_variance_lower_eight (μ : Measure Space) (c : ℝ≥0∞)
    (hμ : CenteredCappedLaw c μ) (q : ℝ) (hq : 0 < q)
    (hq₀ : (∫ x : Space, ‖x‖^2 ∂μ) = q) :
    (2-(65536/(15015*Real.pi))^2)*q ≤ pairDistanceVariance μ := by
  let _ := hμ.probability
  have hm := fixed_second_moment_sphere_bound_eight μ hμ.h₂ q hq hq₀
  have hm₀ : 0 ≤ innerSpaceMean μ μ := integral_nonneg fun _ => norm_nonneg _
  have hs := pow_le_pow_left₀ hm₀ hm 2
  rw [mul_pow,Real.sq_sqrt hq.le] at hs
  unfold pairDistanceVariance
  rw [centered_pair_square μ hμ.firstMoment hμ.h₂ hμ.centered,hq₀]
  nlinarith only [hs]

#print axioms fixed_second_moment_sphere_bound_eight
#print axioms pair_variance_lower_eight
end VarianceDEight

namespace VarianceDEight
open VarianceCut DistanceVariancePolar
open scoped Interval

def eightSecond (u : ℝ) : ℝ :=
  ∫ x : Space, ‖x‖^2 ∂volumeShellMeasure Space u (u+1)

theorem eightSecond_coord {u : ℝ} (hu : 0 ≤ u) :
    eightSecond u = ∫ t in u..u+1, t^(1/4:ℝ) := by
  unfold eightSecond
  rw [integral_shell_volumeCoordinate_continuous Space hu (by linarith) _ (by fun_prop)]
  simp only [finrank_space, Nat.cast_ofNat]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht₀ : 0 ≤ t := hu.trans (by
    have hlo : u ≤ u+1 := by linarith
    rw [uIcc_of_le hlo] at ht
    exact ht.1)
  let _ := sphereLaw_probability Space
  have hpt (p : sphere (0:Space) 1) :
      ‖t^((8:ℝ)⁻¹) • p.1‖^2 = t^(1/4:ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht₀ _),
      mem_sphere_zero_iff_norm.mp p.2,mul_one,← Real.rpow_natCast _ 2,
      ← Real.rpow_mul ht₀]
    norm_num
  simp_rw [hpt, integral_const,probReal_univ,one_smul]

theorem eightSecond_formula {u : ℝ} (hu : 0 ≤ u) :
    eightSecond u = (4/5:ℝ)*((u+1)^(5/4:ℝ)-u^(5/4:ℝ)) := by
  rw [eightSecond_coord hu, integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/4))]
  ring_nf

theorem eightSecond_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    eightSecond u ≤ eightSecond v := by
  rw [eightSecond_coord hu, eightSecond_coord (hu.trans huv)]
  have h (z : ℝ) : (∫ t in (0:ℝ)..1, (z+t)^(1/4:ℝ)) = ∫ t in z..z+1, t^(1/4:ℝ) := by
    simpa only [add_zero] using
      (intervalIntegral.integral_comp_add_left (a:=0) (b:=1) (fun t : ℝ => t^(1/4:ℝ)) z)
  rw [← h u,← h v]
  have hc (z : ℝ) : Continuous (fun t : ℝ => (z+t)^(1/4:ℝ)) := by
    exact (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).comp (by fun_prop)
  exact intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) zero_le_one
    ((hc u).intervalIntegrable 0 1) ((hc v).intervalIntegrable 0 1)
    (fun t ht => Real.rpow_le_rpow (add_nonneg hu ht.1) (add_le_add_left huv t) (by norm_num))

def eightUcut : ℝ := (17/20)^8/(1-(17/20)^8)

theorem eightSecond_cut_fourth :
    (eightSecond eightUcut)^4 * (1-(17/20:ℝ)^8)^5 =
      ((4/5:ℝ)*(1-(17/20)^10))^4 := by
  let t : ℝ := 17/20
  let D : ℝ := 1-t^8
  have hD : 0 < D := by norm_num [D,t]
  have hU : 0 ≤ eightUcut := by norm_num [eightUcut]
  have hU1 : eightUcut+1=1/D := by
    change t^8/D+1=1/D
    field_simp
    dsimp [D]
    ring
  have ht : 0 ≤ t := by norm_num [t]
  have hpow : (t^8)^(5/4:ℝ) = t^10 := by
    rw [← Real.rpow_natCast t 8,← Real.rpow_mul ht,show ((8:ℕ):ℝ)*(5/4)=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hDc : (D^(5/4:ℝ))^4=D^5 := by
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul hD.le,
      show (5/4:ℝ)*((4:ℕ):ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  change (eightSecond eightUcut)^4*D^5=((4/5:ℝ)*(1-t^10))^4
  rw [eightSecond_formula hU, hU1, Real.div_rpow zero_le_one hD.le, Real.one_rpow,
    show eightUcut = t^8/D from rfl, Real.div_rpow (pow_nonneg ht _) hD.le, hpow]
  rw [← sub_div, ← mul_div_assoc, div_pow, hDc]
  field_simp

#print axioms eightSecond_formula
#print axioms eightSecond_mono
#print axioms eightSecond_cut_fourth
end VarianceDEight

namespace VarianceDEight
open VarianceCut DistanceVariancePolar
open scoped Interval

theorem eightShell_pairVariance_zero :
    let μ := volumeShellMeasure Space 0 1
    pairDistanceVariance μ = 8/5-(134217728/(34459425*Real.pi))^2 := by
  have hμ := volumeShellMeasure_one_centered Space (show (0:ℝ)≤0 by rfl)
  simp only [zero_add] at hμ
  let μ := volumeShellMeasure Space 0 1
  let _ := hμ.probability
  change pairDistanceVariance μ = _
  have hq : (∫ x : Space, ‖x‖^2 ∂μ) = 4/5 := by
    have hh := eightSecond_formula (by norm_num : (0:ℝ)≤0)
    norm_num [eightSecond,Real.zero_rpow] at hh
    simpa [μ] using hh
  have hb : innerSpaceMean μ μ = 134217728/(34459425*Real.pi) := by
    unfold μ
    rw [volumeShellMeasure_zero_one Space]
    exact unit_ball_mean_eight
  rw [pairDistanceVariance,centered_pair_square μ hμ.firstMoment hμ.h₂ hμ.centered,hq,hb]
  ring

theorem eightUcut_le_of_ratio {u : ℝ} (hu : 0 ≤ u)
    (ht : (17/20:ℝ) ≤ u^((1:ℝ)/8)/(u+1)^((1:ℝ)/8)) :
    eightUcut ≤ u := by
  have hp (x : ℝ) (hx : 0 ≤ x) : (x^((1:ℝ)/8))^8=x := by
    rw [← Real.rpow_natCast _ 8,← Real.rpow_mul hx,
      show (1/8:ℝ)*((8:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/20) ht 8
  simp only [div_pow,hp u hu,hp (u+1) (by linarith)] at hpow
  have hh := (le_div_iff₀ (show 0 < u+1 by linarith)).mp hpow
  unfold eightUcut
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<1-(17/20)^8)).2
  linarith

theorem eight_shell_high_ratio_cutoff {u : ℝ} (hu : 0 ≤ u)
    (ht : (17/20:ℝ) ≤ u^((1:ℝ)/8)/(u+1)^((1:ℝ)/8)) :
    let μ := volumeShellMeasure Space u (u+1)
    let C := 65536/(15015*Real.pi)
    ((1-C^2/2)*(8/5)*(1-(17/20)^10))^4 ≤
      (pairDistanceVariance μ)^4*(1-(17/20)^8)^5 := by
  let μ := volumeShellMeasure Space u (u+1)
  let C : ℝ := 65536/(15015*Real.pi)
  let A : ℝ := 2-C^2
  let D : ℝ := (1-(17/20:ℝ)^8)^5
  let S : ℝ := (4/5)*(1-(17/20)^10)
  have hD : 0 < D := by norm_num [D]
  have hS : 0 < S := by norm_num [S]
  have hu₀ : 0 ≤ eightUcut := by norm_num [eightUcut]
  have hQcut₀ : 0 ≤ eightSecond eightUcut := by
    rw [eightSecond_coord hu₀]
    exact intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      Real.rpow_nonneg (hu₀.trans ht.1) _
  have hQfourth : (eightSecond eightUcut)^4*D=S^4 := eightSecond_cut_fourth
  have hQcut : 0 < eightSecond eightUcut := by
    by_contra h
    have he : eightSecond eightUcut = 0 := le_antisymm (le_of_not_gt h) hQcut₀
    rw [he,zero_pow (by decide : (4:ℕ) ≠ 0),zero_mul] at hQfourth
    exact (pow_pos hS 4).ne' hQfourth.symm
  have hQQ := eightSecond_mono hu₀ (eightUcut_le_of_ratio hu ht)
  have hQ : 0 < eightSecond u := hQcut.trans_le hQQ
  have hA : 0 ≤ A := by
    have hp : (3.1415:ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have hb : C ≤ 65536/(15015*(3.1415:ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul_of_nonneg_left hp (by norm_num))
    have hcb := pow_le_pow_left₀ (by dsimp [C]; positivity : 0 ≤ C) hb 2
    have hcr : ((65536:ℝ)/(15015*3.1415))^2 ≤ 2 := by norm_num
    exact sub_nonneg.mpr (hcb.trans hcr)
  have hμ := volumeShellMeasure_one_centered Space hu
  have hV : A*eightSecond u ≤ pairDistanceVariance μ :=
    pair_variance_lower_eight μ _ hμ (eightSecond u) hQ rfl
  have hh := (mul_le_mul_of_nonneg_left hQQ hA).trans hV
  have hp := pow_le_pow_left₀ (mul_nonneg hA hQcut.le) hh 4
  have hprod := mul_le_mul_of_nonneg_right hp hD.le
  rw [mul_pow, mul_assoc,hQfourth] at hprod
  change ((1-C^2/2)*(8/5)*(1-(17/20)^10))^4 ≤ (pairDistanceVariance μ)^4*D
  have he : (1-C^2/2)*(8/5)*(1-(17/20)^10)=A*S := by unfold A S; ring
  rw [he,mul_pow]
  exact hprod

#print axioms eightShell_pairVariance_zero
#print axioms eight_shell_high_ratio_cutoff
end VarianceDEight
