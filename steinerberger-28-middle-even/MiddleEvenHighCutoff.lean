import MiddleShellGeometry
import Dim6HighCutoff
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
open Set Metric Filter MeasureTheory DistanceVariancePolar VarianceSphereHeight
open scoped ENNReal InnerProductSpace Interval

namespace VarianceMiddleEvenCut

theorem realBetaScaled {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∫ x in (0:ℝ)..2, x^p*(2-x)^q) =
      (2:ℝ)^(p+q+1) * (Real.Gamma (p+1) * Real.Gamma (q+1) / Real.Gamma (p+q+2)) := by
  have h := Complex.betaIntegral_scaled ((p+1:ℝ):ℂ) ((q+1:ℝ):ℂ) (show (0:ℝ)<2 by norm_num)
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; positivity) (by simp; positivity)] at h
  have hf (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 2) :
      ((x^p*(2-x)^q:ℝ):ℂ) = (x:ℂ)^(((p+1:ℝ):ℂ)-1) *
        ((2:ℂ)-(x:ℂ))^(((q+1:ℝ):ℂ)-1) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤2)] at hx
    push_cast
    rw [Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast
    ring_nf
  have hh : (∫ x in (0:ℝ)..2, ((x^p*(2-x)^q:ℝ):ℂ)) =
      ((2:ℝ):ℂ)^((p+q+1:ℝ):ℂ) *
        (Complex.Gamma ((p+1:ℝ):ℂ)*Complex.Gamma ((q+1:ℝ):ℂ) /
          Complex.Gamma ((p+q+2:ℝ):ℂ)) := by
    rw [intervalIntegral.integral_congr hf]
    convert h using 1 <;> push_cast <;> ring_nf
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simpa only [Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_cpow (by norm_num : 0 ≤ (2:ℝ))] using hh

private theorem beta_shift (f : ℝ → ℝ) :
    (∫ t in (-1:ℝ)..1, f (t+1)) = ∫ x in (0:ℝ)..2, f x := by
  simpa only [neg_add_cancel,one_add_one_eq_two] using intervalIntegral.integral_comp_add_right (a:=(-1:ℝ)) (b:=1) f 1

theorem A_zero_beta {p : ℝ} (hp : 0 ≤ p) :
    GenericAngularODE.A p 0 =
      (2:ℝ)^(p+p+1) * (Real.Gamma (p+1)*Real.Gamma (p+1)/Real.Gamma (p+p+2)) := by
  have he (z : ℝ) (hz : z ∈ uIcc (-1:ℝ) 1) :
      GenericAngularODE.ka p 0 z = (z+1)^p*(2-(z+1))^p := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hz
    have hl : 0 ≤ z+1 := by linarith [hz.1]
    have hr : 0 ≤ 2-(z+1) := by linarith [hz.2]
    unfold GenericAngularODE.ka GenericAngularODE.q GenericAngularODE.w
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,zero_mul,sub_zero,Real.one_rpow,mul_one]
    rw [show 1-z^2=(z+1)*(2-(z+1)) by ring, Real.mul_rpow hl hr]
  rw [GenericAngularODE.A, intervalIntegral.integral_congr he,
    beta_shift (fun y : ℝ => y^p*(2-y)^p), realBetaScaled hp hp]

theorem A_one_beta {p : ℝ} (hp : 0 ≤ p) :
    GenericAngularODE.A p 1 =
      (2:ℝ)^((p+p+1)+1) * (Real.Gamma (p+1)*Real.Gamma (p+3/2)/Real.Gamma (p+p+5/2)) := by
  let F (x : ℝ) := x^p*(2-x)^(p+1/2:ℝ)
  have he (z : ℝ) (hz : z ∈ uIcc (-1:ℝ) 1) :
      GenericAngularODE.ka p 1 z = (2:ℝ)^(1/2:ℝ)*F (z+1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hz
    have hl : 0 ≤ z+1 := by linarith [hz.1]
    have hr : 0 ≤ 2-(z+1) := by linarith [hz.2]
    unfold GenericAngularODE.ka GenericAngularODE.q GenericAngularODE.w F
    rw [show 1-z^2=(z+1)*(2-(z+1)) by ring, Real.mul_rpow hl hr,
      show 1+1^2-2*1*z=2*(2-(z+1)) by ring, Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr,
      Real.rpow_add_of_nonneg hr hp (by norm_num : (0:ℝ)≤1/2)]
    ring
  rw [GenericAngularODE.A, intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    beta_shift]
  unfold F
  rw [realBetaScaled hp (by positivity),←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  ring_nf

/-- Exact unit-sphere pair-distance mean as a ratio of real Gamma values. -/
def sphereGammaMean (d : ℕ) : ℝ :=
  2 * Real.Gamma ((d:ℝ)/2) * Real.Gamma ((d:ℝ)-1) /
    (Real.Gamma (((d:ℝ)-1)/2) * Real.Gamma ((d:ℝ)-1/2))

theorem sphereMean_gamma {n : ℕ} (hn : 2 ≤ n) :
    VarianceCut.innerSpaceMean (sphereAmbientLaw (Space n)) (sphereAmbientLaw (Space n)) =
      sphereGammaMean (n+1) := by
  let σ := sphereAmbientLaw (Space n)
  let _ := sphereAmbientLaw_probability (Space n)
  have hunit := sphereAmbientLaw_ae_unit (Space n)
  have hI : Integrable (fun p : Space n × Space n => ‖p.1-p.2‖) (σ.prod σ) := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hunit,
      measurePreserving_snd.quasiMeasurePreserving.ae hunit] with p h₁ h₂
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [h₁,h₂]; norm_num)
  change (∫ p : Space n × Space n, ‖p.1-p.2‖ ∂σ.prod σ) = _
  rw [integral_prod _ hI]
  let p : ℝ := VarianceAngularSeries.sphereExponent n
  have hp : 0 ≤ p := by
    dsimp [p,VarianceAngularSeries.sphereExponent]
    have h : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hae : (fun x : Space n => ∫ z : Space n, ‖x-z‖ ∂σ) =ᵐ[σ]
      fun _ => GenericAngularODE.A p 1 / GenericAngularODE.A p 0 := by
    filter_upwards [hunit] with x hx
    have h := VarianceSphereHeight.sphere_average_chord hn x (by norm_num : (0:ℝ)≤1)
    rw [hx] at h
    simp only [one_smul,VarianceSphereHeight.chordSq,one_pow,mul_one] at h
    exact h.trans (by simpa only [one_pow,mul_one] using VarianceAngularSeries.normalized_weighted_angular hn 1)
  rw [integral_congr_ae hae,integral_const,probReal_univ,one_smul,A_one_beta hp,A_zero_beta hp]
  have hG₁ : Real.Gamma (p+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG₂ : Real.Gamma (p+p+2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG₃ : Real.Gamma (p+p+5/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  have hc₁ : ((n+1:ℕ):ℝ)/2 = p+3/2 := by push_cast; dsimp [p,VarianceAngularSeries.sphereExponent]; ring
  have hc₂ : ((n+1:ℕ):ℝ)-1 = p+p+2 := by push_cast; dsimp [p,VarianceAngularSeries.sphereExponent]; ring
  have hc₃ : (((n+1:ℕ):ℝ)-1)/2 = p+1 := by push_cast; dsimp [p,VarianceAngularSeries.sphereExponent]; ring
  have hc₄ : ((n+1:ℕ):ℝ)-1/2 = p+p+5/2 := by push_cast; dsimp [p,VarianceAngularSeries.sphereExponent]; ring
  unfold sphereGammaMean
  rw [hc₁,hc₃,hc₂,hc₄]
  field_simp [hG₁,hG₂,hG₃,(Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (p+p+1)).ne']

theorem sphereGammaMean_step (d : ℕ) (hd : 2 ≤ d) :
    sphereGammaMean (d+2) = ((d:ℝ)^2 / (((d:ℝ)-1/2)*((d:ℝ)+1/2))) * sphereGammaMean d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : Real.Gamma (((d:ℝ)+2)/2) = (d:ℝ)/2 * Real.Gamma ((d:ℝ)/2) := by
    rw [show ((d:ℝ)+2)/2=(d:ℝ)/2+1 by ring,Real.Gamma_add_one (by linarith)]
  have h₂ : Real.Gamma ((d:ℝ)+2-1) = (d:ℝ)*((d:ℝ)-1)*Real.Gamma ((d:ℝ)-1) := by
    rw [show (d:ℝ)+2-1=((d:ℝ)-1+1)+1 by ring,
      Real.Gamma_add_one (by linarith),Real.Gamma_add_one (by linarith)]
    ring
  have h₃ : Real.Gamma (((d:ℝ)+2-1)/2) =
      ((d:ℝ)-1)/2 * Real.Gamma (((d:ℝ)-1)/2) := by
    rw [show ((d:ℝ)+2-1)/2=((d:ℝ)-1)/2+1 by ring,Real.Gamma_add_one (by linarith)]
  have h₄ : Real.Gamma ((d:ℝ)+2-1/2) = ((d:ℝ)+1/2)*((d:ℝ)-1/2)*Real.Gamma ((d:ℝ)-1/2) := by
    rw [show (d:ℝ)+2-1/2=((d:ℝ)-1/2+1)+1 by ring,
      Real.Gamma_add_one (by linarith),Real.Gamma_add_one (by linarith)]
    ring
  have hG₃ : Real.Gamma (((d:ℝ)-1)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG₄ : Real.Gamma ((d:ℝ)-1/2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold sphereGammaMean
  push_cast
  rw [h₁,h₂,h₃,h₄]
  field_simp [hG₃,hG₄,show (d:ℝ)-1 ≠ 0 by linarith,
    show (d:ℝ)-1/2 ≠ 0 by linarith,show (d:ℝ)+1/2 ≠ 0 by linarith]

theorem sphereGammaMean_two : sphereGammaMean 2 = 4 / Real.pi := by
  have h : Real.Gamma (3/2:ℝ) = (1/2)*Real.sqrt Real.pi := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  have hs := Real.sq_sqrt Real.pi_pos.le
  norm_num [sphereGammaMean,Real.Gamma_one_half_eq,h]
  field_simp [Real.pi_ne_zero,Real.sqrt_ne_zero'.2 Real.pi_pos]
  nlinarith

#print axioms sphereMean_gamma
#print axioms sphereGammaMean_step
#print axioms sphereGammaMean_two

end VarianceMiddleEvenCut

namespace VarianceMiddleEvenCut
open VarianceCut VarianceKernelAverage VarianceRadialSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def shellSecond (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (u : ℝ) : ℝ :=
  ∫ x : E, ‖x‖^2 ∂volumeShellMeasure E u (u+1)

theorem shellSecond_coord {d : ℕ} (_hd : 0 < d) (hdE : Module.finrank ℝ E = d)
    {u : ℝ} (hu : 0 ≤ u) :
    shellSecond E u = ∫ s in u..u+1, s^(2/(d:ℝ)) := by
  unfold shellSecond
  rw [integral_shell_volumeCoordinate_continuous E hu (by linarith : u≤u+1) _ (by fun_prop),hdE]
  let _ := sphereLaw_probability E
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith : u≤u+1)] at hs
  have hs₀ := hu.trans hs.1
  have he (ω : sphere (0:E) 1) : ‖s^((d:ℝ)⁻¹) • ω.1‖^2 = s^(2/(d:ℝ)) := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hs₀ _),← Real.rpow_mul_natCast hs₀]
    congr 1
    push_cast
    ring
  simp only [he,MeasureTheory.integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

theorem shellSecond_mono {d : ℕ} (hd : 0 < d) (hdE : Module.finrank ℝ E = d)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    shellSecond E u ≤ shellSecond E v := by
  rw [shellSecond_coord hd hdE hu,shellSecond_coord hd hdE (hu.trans huv)]
  have h (z : ℝ) : (∫ t in (0:ℝ)..1, (z+t)^(2/(d:ℝ))) = ∫ t in z..z+1, t^(2/(d:ℝ)) := by
    simpa only [add_zero] using
      (intervalIntegral.integral_comp_add_left (a:=0) (b:=1) (fun t : ℝ => t^(2/(d:ℝ))) z)
  rw [← h u,← h v]
  have hExp : (0:ℝ) ≤ 2/d := by positivity
  have hc (z : ℝ) : Continuous (fun t : ℝ => (z+t)^(2/(d:ℝ))) :=
    (Real.continuous_rpow_const hExp).comp (by fun_prop)
  exact intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) zero_le_one
    ((hc u).intervalIntegrable 0 1) ((hc v).intervalIntegrable 0 1)
    (fun t ht => Real.rpow_le_rpow (add_nonneg hu ht.1) (add_le_add_left huv t) hExp)

theorem shellSecond_formula {d : ℕ} (hd : 0 < d) (hdE : Module.finrank ℝ E = d)
    {u : ℝ} (hu : 0 ≤ u) :
    shellSecond E u = (d:ℝ)/((d:ℝ)+2)*((u+1)^(1+2/(d:ℝ))-u^(1+2/(d:ℝ))) := by
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh : (-1:ℝ)<2/(d:ℝ) := by linarith [show (0:ℝ)≤2/d by positivity]
  rw [shellSecond_coord hd hdE hu,integral_rpow (Or.inl hh),add_comm (1:ℝ)]
  have hb : 2/(d:ℝ)+1 ≠ 0 := by positivity
  have hc : (d:ℝ)+2 ≠ 0 := by positivity
  field_simp [hd₀.ne',hb,hc]
  ring

theorem shellSecond_zero {d : ℕ} (hd : 0 < d) (hdE : Module.finrank ℝ E = d) :
    shellSecond E 0 = (d:ℝ)/((d:ℝ)+2) := by
  rw [shellSecond_formula hd hdE le_rfl]
  have he : (1:ℝ)+2/(d:ℝ) ≠ 0 := by positivity
  simp [Real.zero_rpow he]

theorem shellSecond_pos {d : ℕ} (hd : 0 < d) (hdE : Module.finrank ℝ E = d)
    {u : ℝ} (hu : 0 ≤ u) :
    0 < shellSecond E u := by
  apply lt_of_lt_of_le _ (shellSecond_mono hd hdE le_rfl hu)
  rw [shellSecond_zero hd hdE]
  positivity

def cutoffVolume (d : ℕ) (c : ℝ) : ℝ := c^d/(1-c^d)

theorem cutoffVolume_le {d : ℕ} (hd : 0 < d) {c u : ℝ} (hc₀ : 0≤c) (hc₁ : c<1)
    (hu : 0≤u) (hc : c ≤ normalizedRatio d u) :
    cutoffVolume d c ≤ u := by
  have hQ : 0 < 1-c^d := sub_pos.mpr (by
    simpa using pow_lt_pow_left₀ hc₁ hc₀ hd.ne')
  have hh := pow_le_pow_left₀ hc₀ hc d
  rw [normalizedRatio_pow hd hu] at hh
  have hU : 0 < u+1 := by linarith
  have hh' := (le_div_iff₀ hU).mp hh
  exact (div_le_iff₀ hQ).2 (by linarith [hh'])

theorem shellSecond_cut_pow {d k : ℕ} (hd : 0 < d) (hk : d = 2*k)
    (hdE : Module.finrank ℝ E = d) {c : ℝ} (hc₀ : 0≤c) (hc₁ : c<1) :
    (shellSecond E (cutoffVolume d c))^k * (1-c^d)^(k+1) =
      ((d:ℝ)/((d:ℝ)+2)*(1-c^(d+2)))^k := by
  let Q : ℝ := 1-c^d
  have hQ : 0 < Q := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hc₁ hc₀ hd.ne')
  have hU : 0 ≤ cutoffVolume d c := div_nonneg (pow_nonneg hc₀ _) hQ.le
  have hU₁ : cutoffVolume d c + 1 = 1/Q := by
    change c^d/Q+1=1/Q
    field_simp [hQ.ne']
    dsimp [Q]
    ring
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hK : (d:ℝ)=2*(k:ℝ) := by exact_mod_cast hk
  have hK₀ : (k:ℝ) ≠ 0 := by linarith [hd₀,hK]
  have hcP : (c^d)^(1+2/(d:ℝ)) = c^(d+2) := by
    rw [← Real.rpow_natCast c d,← Real.rpow_mul hc₀,← Real.rpow_natCast c (d+2)]
    congr 1
    push_cast
    field_simp [hd₀.ne']
  have hQP : (Q^(1+2/(d:ℝ)))^k = Q^(k+1) := by
    rw [← Real.rpow_mul_natCast hQ.le,← Real.rpow_natCast Q (k+1)]
    congr 1
    push_cast
    field_simp [hd₀.ne']
    nlinarith only [hK]
  have hqpow : 0 < Q^(k+1) := pow_pos hQ _
  change (shellSecond E (cutoffVolume d c))^k * Q^(k+1) =
    ((d:ℝ)/((d:ℝ)+2)*(1-c^(d+2)))^k
  rw [shellSecond_formula hd hdE hU,hU₁,Real.div_rpow zero_le_one hQ.le,Real.one_rpow,
    show cutoffVolume d c=c^d/Q from rfl,Real.div_rpow (pow_nonneg hc₀ _) hQ.le,hcP,←sub_div,
    ←mul_div_assoc,div_pow,hQP]
  exact div_mul_cancel₀ _ hqpow.ne'

theorem fixed_second_moment_sphere_bound {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Space n)) [IsProbabilityMeasure μ] (h₂ : Integrable (fun x : Space n => ‖x‖^2) μ)
    (q : ℝ) (hq : 0 < q) (hq₀ : (∫ x : Space n, ‖x‖^2 ∂μ) = q) :
    innerSpaceMean μ μ ≤ Real.sqrt q * sphereGammaMean (n+1) := by
  let σ := sphereAmbientLaw (Space n)
  let _ := sphereAmbientLaw_probability (Space n)
  let r := Real.sqrt q
  let f (x : Space n) := r⁻¹ • x
  let ν := μ.map f
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hf : Measurable f := by unfold f; fun_prop
  let _ : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hf.aemeasurable
  have hν₂ : Integrable (fun x : Space n => ‖x‖^2) ν :=
    finite_second_moment_map_positive_smul μ (inv_pos.mpr hr) h₂
  have hν₁ : Integrable (fun x : Space n => ‖x‖) ν := by
    apply ((integrable_const (1:ℝ)).add hν₂).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (show ‖x‖ ≤ 1+‖x‖^2 by nlinarith [sq_nonneg (‖x‖-1/2)])
  have hνq : (∫ x : Space n, ‖x‖^2 ∂ν) = 1 := by
    change (∫ x : Space n, ‖x‖^2 ∂μ.map f) = _
    rw [integral_map hf.aemeasurable (by fun_prop)]
    simp_rw [f, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,mul_pow]
    rw [integral_const_mul,hq₀,inv_pow,show r^2=q from Real.sq_sqrt hq.le]
    field_simp
  have hd : 4 ≤ Module.finrank ℝ (Space n) := by rw [finrank_space]; omega
  have h := VarianceDSix.spherical_mean_dominates_unit_second_moment hd
    ν σ hν₁ hν₂ hνq (sphereAmbientLaw_rotation (Space n)) (sphereAmbientLaw_ae_unit (Space n))
  change innerSpaceMean (μ.map (fun x : Space n => r⁻¹ • x))
    (μ.map (fun x : Space n => r⁻¹ • x)) ≤ innerSpaceMean (sphereAmbientLaw (Space n)) (sphereAmbientLaw (Space n)) at h
  rw [VarianceDGeFive.innerSpaceMean_smul_dilation μ (inv_pos.mpr hr),sphereMean_gamma (by omega : 2≤n)] at h
  rw [← div_eq_inv_mul] at h
  exact ((div_le_iff₀ hr).mp h).trans_eq (mul_comm _ _)

theorem pairVariance_lower {n : ℕ} (hn : 3 ≤ n) (μ : Measure (Space n)) (c : ℝ≥0∞)
    (hμ : CenteredCappedLaw c μ) (q : ℝ) (hq : 0 < q)
    (hq₀ : (∫ x : Space n, ‖x‖^2 ∂μ) = q)
    (C : ℝ) (hC : sphereGammaMean (n+1) ≤ C) :
    (2-C^2)*q ≤ pairDistanceVariance μ := by
  let _ := hμ.probability
  have hm := (fixed_second_moment_sphere_bound hn μ hμ.h₂ q hq hq₀).trans
    (mul_le_mul_of_nonneg_left hC (Real.sqrt_nonneg _))
  have hm₀ : 0 ≤ innerSpaceMean μ μ := integral_nonneg fun _ => norm_nonneg _
  have hs := pow_le_pow_left₀ hm₀ hm 2
  rw [mul_pow,Real.sq_sqrt hq.le] at hs
  unfold pairDistanceVariance
  rw [centered_pair_square μ hμ.firstMoment hμ.h₂ hμ.centered,hq₀]
  nlinarith only [hs]

theorem shellVariance_ball_eq {d : ℕ} (hd : 2 ≤ d) (hdE : Module.finrank ℝ E = d) :
    pairDistanceVariance (volumeShellMeasure E 0 1) =
      2*((d:ℝ)/((d:ℝ)+2))-(Steinerberger28.gammaMean d)^2 := by
  let μ := volumeShellMeasure E 0 1
  have hμ := volumeShellMeasure_one_centered E (show (0:ℝ)≤0 by rfl)
  simp only [zero_add] at hμ
  let _ := hμ.probability
  have hq : (∫ x : E, ‖x‖^2 ∂μ) = (d:ℝ)/((d:ℝ)+2) := by
    simpa [shellSecond,μ] using (shellSecond_zero (by omega : 0<d) hdE)
  have hB : innerSpaceMean μ μ = Steinerberger28.gammaMean d := by
    unfold μ
    rw [volumeShellMeasure_zero_one E,
      VarianceDGeFive.unit_ball_mean_gamma (hdE ▸ hd),hdE]
  rw [show volumeShellMeasure E 0 1=μ from rfl,pairDistanceVariance,
    centered_pair_square μ hμ.firstMoment hμ.h₂ hμ.centered,hq,hB]

#print axioms shellSecond_cut_pow
#print axioms shellVariance_ball_eq
#print axioms pairVariance_lower

end VarianceMiddleEvenCut

namespace VarianceMiddleEvenCut
open VarianceCut VarianceRadialSeries

def middleEvenCutoffNumerator : ℕ → ℕ
  | 10 => 860
  | 12 => 895
  | 14 => 915
  | 16 => 930
  | 18 => 940
  | 20 => 950
  | 22 => 960
  | 24 => 965
  | 26 => 970
  | 28 => 975
  | 30 => 975
  | 32 => 980
  | _ => 0

def middleEvenSphereNum : ℕ → ℝ
  | 10 => 16777216/3828825
  | 12 => 268435456/61108047
  | 14 => 17179869184/3904125225
  | 16 => 274877906944/62386327575
  | 18 => 281474976710656/63821213109225
  | 20 => 4503599627370496/1020351493536375
  | 22 => 288230376151711744/65261681526586545
  | 24 => 4611686018427387904/1043647551685495575
  | 26 => 1180591620717411303424/267057812392410701025
  | 28 => 18889465931478580854784/4271344774536604289175
  | 30 => 1208925819614629174706176/273278895268821519317625
  | 32 => 19342813113834066795298816/4371247751433282880107255
  | _ => 0

def middleEvenBallNum : ℕ → ℝ
  | 10 => 2684354560/672188517
  | 12 => 68719476736/16917875975
  | 14 => 3848290697216/935794913625
  | 16 => 4503599627370496/1084960622856825
  | 18 => 27021597764222976/6462226125730375
  | 20 => 1152921504606846976/274099062411663489
  | 22 => 101457092405402533888/24003893688766398225
  | 24 => 9444732965739290427392/2225481769936755841875
  | 26 => 491126114218443102224384/115326308912488315807725
  | 28 => 4835703278458516698824704/1132155423256546294315875
  | 30 => 38685626227668133590597632/9033912019628784618888327
  | 32 => 2535301200456458802993406410752/590708564889936682003293904425
  | _ => 0

def middleEvenCutoff (d : ℕ) : ℝ := (middleEvenCutoffNumerator d : ℝ)/1000

def middleEvenSphereUpper (d : ℕ) : ℝ := middleEvenSphereNum d / (314159/100000)

def middleEvenBallLower (d : ℕ) : ℝ := middleEvenBallNum d / (314160/100000)

def middleEvenBallVarUpper (d : ℕ) : ℝ :=
  2*((d:ℝ)/((d:ℝ)+2)) - (middleEvenBallLower d)^2

private theorem sphereGammaMean_eq_4 : sphereGammaMean 4 = (64:ℝ)/15/Real.pi := by
  rw [sphereGammaMean_step 2 (by decide),sphereGammaMean_two]
  ring

private theorem ballGammaMean_eq_4 : Steinerberger28.gammaMean 4 = (16384:ℝ)/4725/Real.pi := by
  rw [Steinerberger28.gammaMean_step 2 (by decide),Steinerberger28.gammaMean_two]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_6 : sphereGammaMean 6 = (4096:ℝ)/945/Real.pi := by
  rw [sphereGammaMean_step 4 (by decide),sphereGammaMean_eq_4]
  ring

private theorem ballGammaMean_eq_6 : Steinerberger28.gammaMean 6 = (131072:ℝ)/35035/Real.pi := by
  rw [Steinerberger28.gammaMean_step 4 (by decide),ballGammaMean_eq_4]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_8 : sphereGammaMean 8 = (65536:ℝ)/15015/Real.pi := by
  rw [sphereGammaMean_step 6 (by decide),sphereGammaMean_eq_6]
  ring

private theorem ballGammaMean_eq_8 : Steinerberger28.gammaMean 8 = (134217728:ℝ)/34459425/Real.pi := by
  rw [Steinerberger28.gammaMean_step 6 (by decide),ballGammaMean_eq_6]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_10 : sphereGammaMean 10 = (16777216:ℝ)/3828825/Real.pi := by
  rw [sphereGammaMean_step 8 (by decide),sphereGammaMean_eq_8]
  ring

private theorem ballGammaMean_eq_10 : Steinerberger28.gammaMean 10 = (2684354560:ℝ)/672188517/Real.pi := by
  rw [Steinerberger28.gammaMean_step 8 (by decide),ballGammaMean_eq_8]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_12 : sphereGammaMean 12 = (268435456:ℝ)/61108047/Real.pi := by
  rw [sphereGammaMean_step 10 (by decide),sphereGammaMean_eq_10]
  ring

private theorem ballGammaMean_eq_12 : Steinerberger28.gammaMean 12 = (68719476736:ℝ)/16917875975/Real.pi := by
  rw [Steinerberger28.gammaMean_step 10 (by decide),ballGammaMean_eq_10]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_14 : sphereGammaMean 14 = (17179869184:ℝ)/3904125225/Real.pi := by
  rw [sphereGammaMean_step 12 (by decide),sphereGammaMean_eq_12]
  ring

private theorem ballGammaMean_eq_14 : Steinerberger28.gammaMean 14 = (3848290697216:ℝ)/935794913625/Real.pi := by
  rw [Steinerberger28.gammaMean_step 12 (by decide),ballGammaMean_eq_12]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_16 : sphereGammaMean 16 = (274877906944:ℝ)/62386327575/Real.pi := by
  rw [sphereGammaMean_step 14 (by decide),sphereGammaMean_eq_14]
  ring

private theorem ballGammaMean_eq_16 : Steinerberger28.gammaMean 16 = (4503599627370496:ℝ)/1084960622856825/Real.pi := by
  rw [Steinerberger28.gammaMean_step 14 (by decide),ballGammaMean_eq_14]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_18 : sphereGammaMean 18 = (281474976710656:ℝ)/63821213109225/Real.pi := by
  rw [sphereGammaMean_step 16 (by decide),sphereGammaMean_eq_16]
  ring

private theorem ballGammaMean_eq_18 : Steinerberger28.gammaMean 18 = (27021597764222976:ℝ)/6462226125730375/Real.pi := by
  rw [Steinerberger28.gammaMean_step 16 (by decide),ballGammaMean_eq_16]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_20 : sphereGammaMean 20 = (4503599627370496:ℝ)/1020351493536375/Real.pi := by
  rw [sphereGammaMean_step 18 (by decide),sphereGammaMean_eq_18]
  ring

private theorem ballGammaMean_eq_20 : Steinerberger28.gammaMean 20 = (1152921504606846976:ℝ)/274099062411663489/Real.pi := by
  rw [Steinerberger28.gammaMean_step 18 (by decide),ballGammaMean_eq_18]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_22 : sphereGammaMean 22 = (288230376151711744:ℝ)/65261681526586545/Real.pi := by
  rw [sphereGammaMean_step 20 (by decide),sphereGammaMean_eq_20]
  ring

private theorem ballGammaMean_eq_22 : Steinerberger28.gammaMean 22 = (101457092405402533888:ℝ)/24003893688766398225/Real.pi := by
  rw [Steinerberger28.gammaMean_step 20 (by decide),ballGammaMean_eq_20]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_24 : sphereGammaMean 24 = (4611686018427387904:ℝ)/1043647551685495575/Real.pi := by
  rw [sphereGammaMean_step 22 (by decide),sphereGammaMean_eq_22]
  ring

private theorem ballGammaMean_eq_24 : Steinerberger28.gammaMean 24 = (9444732965739290427392:ℝ)/2225481769936755841875/Real.pi := by
  rw [Steinerberger28.gammaMean_step 22 (by decide),ballGammaMean_eq_22]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_26 : sphereGammaMean 26 = (1180591620717411303424:ℝ)/267057812392410701025/Real.pi := by
  rw [sphereGammaMean_step 24 (by decide),sphereGammaMean_eq_24]
  ring

private theorem ballGammaMean_eq_26 : Steinerberger28.gammaMean 26 = (491126114218443102224384:ℝ)/115326308912488315807725/Real.pi := by
  rw [Steinerberger28.gammaMean_step 24 (by decide),ballGammaMean_eq_24]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_28 : sphereGammaMean 28 = (18889465931478580854784:ℝ)/4271344774536604289175/Real.pi := by
  rw [sphereGammaMean_step 26 (by decide),sphereGammaMean_eq_26]
  ring

private theorem ballGammaMean_eq_28 : Steinerberger28.gammaMean 28 = (4835703278458516698824704:ℝ)/1132155423256546294315875/Real.pi := by
  rw [Steinerberger28.gammaMean_step 26 (by decide),ballGammaMean_eq_26]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_30 : sphereGammaMean 30 = (1208925819614629174706176:ℝ)/273278895268821519317625/Real.pi := by
  rw [sphereGammaMean_step 28 (by decide),sphereGammaMean_eq_28]
  ring

private theorem ballGammaMean_eq_30 : Steinerberger28.gammaMean 30 = (38685626227668133590597632:ℝ)/9033912019628784618888327/Real.pi := by
  rw [Steinerberger28.gammaMean_step 28 (by decide),ballGammaMean_eq_28]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_eq_32 : sphereGammaMean 32 = (19342813113834066795298816:ℝ)/4371247751433282880107255/Real.pi := by
  rw [sphereGammaMean_step 30 (by decide),sphereGammaMean_eq_30]
  ring

private theorem ballGammaMean_eq_32 : Steinerberger28.gammaMean 32 = (2535301200456458802993406410752:ℝ)/590708564889936682003293904425/Real.pi := by
  rw [Steinerberger28.gammaMean_step 30 (by decide),ballGammaMean_eq_30]
  norm_num [Steinerberger28.meanRatio]
  ring

theorem middleEven_gamma_exact {k : ℕ} (hlo : 5 ≤ k) (hhi : k ≤ 16) :
    sphereGammaMean (2*k) = middleEvenSphereNum (2*k)/Real.pi ∧
    Steinerberger28.gammaMean (2*k) = middleEvenBallNum (2*k)/Real.pi := by
  interval_cases k <;> constructor
  · exact sphereGammaMean_eq_10
  · exact ballGammaMean_eq_10
  · exact sphereGammaMean_eq_12
  · exact ballGammaMean_eq_12
  · exact sphereGammaMean_eq_14
  · exact ballGammaMean_eq_14
  · exact sphereGammaMean_eq_16
  · exact ballGammaMean_eq_16
  · exact sphereGammaMean_eq_18
  · exact ballGammaMean_eq_18
  · exact sphereGammaMean_eq_20
  · exact ballGammaMean_eq_20
  · exact sphereGammaMean_eq_22
  · exact ballGammaMean_eq_22
  · exact sphereGammaMean_eq_24
  · exact ballGammaMean_eq_24
  · exact sphereGammaMean_eq_26
  · exact ballGammaMean_eq_26
  · exact sphereGammaMean_eq_28
  · exact ballGammaMean_eq_28
  · exact sphereGammaMean_eq_30
  · exact ballGammaMean_eq_30
  · exact sphereGammaMean_eq_32
  · exact ballGammaMean_eq_32

theorem middleEven_cutoff_certificate {k : ℕ} (hlo : 5 ≤ k) (hhi : k ≤ 16) :
    let d := 2*k
    let c := middleEvenCutoff d
    let V := middleEvenBallVarUpper d
    let A := 2-(middleEvenSphereUpper d)^2
    0 < c ∧ c < 1 ∧ 0 < middleEvenSphereNum d ∧ 0 < middleEvenBallNum d ∧
      0 < A ∧ 0 < V ∧
        V^k*(1-c^d)^(k+1) < (A*((d:ℝ)/((d:ℝ)+2))*(1-c^(d+2)))^k := by
  dsimp only
  interval_cases k <;>
    norm_num [middleEvenCutoff,middleEvenCutoffNumerator,middleEvenSphereUpper,
      middleEvenSphereNum,middleEvenBallVarUpper,middleEvenBallLower,middleEvenBallNum]

#print axioms middleEven_gamma_exact
#print axioms middleEven_cutoff_certificate
end VarianceMiddleEvenCut

namespace VarianceMiddleEvenCut
open VarianceCut VarianceRadialSeries

theorem even_middle_actual_shell_above_ball_space {n d k : ℕ}
    (hdn : n+1=d) (hdk : d=2*k)
    (hlo : 5 ≤ k) (hhi : k ≤ 16) {u : ℝ} (hu : 0 ≤ u)
    (ht : middleEvenCutoff d ≤ normalizedRatio d u) :
    pairDistanceVariance (volumeShellMeasure (Space n) 0 1) <
      pairDistanceVariance (volumeShellMeasure (Space n) u (u+1)) := by
  let c := middleEvenCutoff d
  let C := middleEvenSphereUpper d
  let V := middleEvenBallVarUpper d
  let A := 2-C^2
  let Q := 1-c^d
  let S := ((d:ℝ)/((d:ℝ)+2))*(1-c^(d+2))
  have hd : 0<d := by omega
  have hdE : Module.finrank ℝ (Space n) = d := (finrank_space n).trans hdn
  have hcert := middleEven_cutoff_certificate hlo hhi
  rw [← hdk] at hcert
  obtain ⟨hc,hc₁,hCN,hBN,hA,hVp,hCompare⟩ := hcert
  have hπlo : (314159/100000:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hπhi : Real.pi ≤ (314160/100000:ℝ) := by linarith [Real.pi_lt_d4]
  obtain ⟨hG,hB⟩ := middleEven_gamma_exact hlo hhi
  rw [← hdk] at hG hB
  have hCbound : sphereGammaMean (n+1) ≤ C := by
    rw [hdn,hG]
    exact div_le_div_of_nonneg_left hCN.le (by norm_num) hπlo
  have hBbound : middleEvenBallLower d ≤ Steinerberger28.gammaMean d := by
    rw [hB]
    exact div_le_div_of_nonneg_left hBN.le Real.pi_pos hπhi
  have hBl₀ : 0 ≤ middleEvenBallLower d := by unfold middleEvenBallLower; positivity
  have hbSq := pow_le_pow_left₀ hBl₀ hBbound 2
  have hVupper : pairDistanceVariance (volumeShellMeasure (Space n) 0 1) ≤ V := by
    rw [shellVariance_ball_eq (by omega : 2 ≤ d) hdE]
    exact sub_le_sub_left hbSq _
  have hQ : 0 < Q := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hc₁ hc.le hd.ne')
  have hU₀ : 0 ≤ cutoffVolume d c := div_nonneg (pow_nonneg hc.le _) hQ.le
  have hU_le := cutoffVolume_le hd hc.le hc₁ hu ht
  have hQcut := shellSecond_pos hd hdE hU₀
  have hQmon := shellSecond_mono hd hdE hU₀ hU_le
  have hPow : (shellSecond (Space n) (cutoffVolume d c))^k * Q^(k+1) = S^k := by
    exact shellSecond_cut_pow hd hdk hdE hc.le hc₁
  have hPowLt : V^k * Q^(k+1) <
      (A * shellSecond (Space n) (cutoffVolume d c))^k * Q^(k+1) := by
    rw [mul_pow,mul_assoc,hPow,← mul_pow]
    simpa only [A,S,← mul_assoc] using hCompare
  have hLess : V < A * shellSecond (Space n) (cutoffVolume d c) := by
    by_contra hn
    have hle := pow_le_pow_left₀ (mul_nonneg hA.le hQcut.le) (le_of_not_gt hn) k
    exact (not_le_of_gt hPowLt) (mul_le_mul_of_nonneg_right hle (pow_nonneg hQ.le _))
  have hμ := volumeShellMeasure_one_centered (Space n) hu
  have hBound : A * shellSecond (Space n) u ≤
      pairDistanceVariance (volumeShellMeasure (Space n) u (u+1)) :=
    pairVariance_lower (by omega : 3 ≤ n) _ _ hμ (shellSecond (Space n) u)
      (hQcut.trans_le hQmon) rfl C hCbound
  exact (hVupper.trans_lt hLess).trans_le ((mul_le_mul_of_nonneg_left hQmon hA.le).trans hBound)

/-- Above the exact published cutoff, an actual mass-one shell is strictly worse
than the ball. Covers all even dimensions 10 through 32, including those whose
low-ratio stationary equation is certified separately. -/
theorem even_middle_actual_shell_above_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hdE : Module.finrank ℝ E = d) (hde : Even d)
    (hlo : 10 ≤ d) (hhi : d ≤ 32) {u : ℝ} (hu : 0 ≤ u)
    (ht : (middleEvenCutoffNumerator d : ℝ)/1000 ≤ normalizedRatio d u) :
    pairDistanceVariance (volumeShellMeasure E 0 1) <
      pairDistanceVariance (volumeShellMeasure E u (u+1)) := by
  obtain ⟨k,hk⟩ := hde
  let n := d-1
  have hdn : n+1=d := by dsimp [n]; omega
  let L := VarianceShellSeries.ambientShapeEquiv n (hdE.trans hdn.symm)
  have hi (v : ℝ) (hv : 0 ≤ v) :
      pairDistanceVariance (volumeShellMeasure (Space n) v (v+1)) =
        pairDistanceVariance (volumeShellMeasure E v (v+1)) := by
    let _ := (volumeShellMeasure_one_centered E hv).probability
    rw [← VarianceShellSeries.volumeShellMeasure_map_isometry L v (v+1)]
    exact VarianceShellSeries.pairDistanceVariance_map_isometry L _
  have h := even_middle_actual_shell_above_ball_space hdn
    (by omega : d=2*k) (by omega : 5≤k) (by omega : k≤16) hu ht
  rw [hi u hu,show (1:ℝ)=0+1 by norm_num,hi 0 le_rfl] at h
  simpa only [zero_add] using h

#print axioms even_middle_actual_shell_above_ball_space
#print axioms even_middle_actual_shell_above_ball
end VarianceMiddleEvenCut
