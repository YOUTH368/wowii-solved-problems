import UniqueVerifiedCoupledGamma
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Interval
noncomputable section
set_option maxHeartbeats 600000

namespace DistanceVariancePolar
open VarianceCut
open scoped Interval

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

noncomputable def squaredRadius (s : ℝ) : ℝ :=
  (s^((Module.finrank ℝ E : ℝ)⁻¹))^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_squaredRadius : Continuous (squaredRadius E) := by
  exact (Real.continuous_rpow_const (by positivity : 0 ≤ ((Module.finrank ℝ E : ℝ)⁻¹))).pow 2

theorem shell_second_moment {u : ℝ} (hu : 0 ≤ u) :
    (∫ x : E, ‖x‖^2 ∂volumeShellMeasure E u (u+1)) = unitWindow (squaredRadius E) u := by
  let _ := sphereLaw_probability E
  rw [integral_shell_volumeCoordinate_continuous E hu (by linarith : u ≤ u+1) _ (by fun_prop)]
  unfold unitWindow squaredRadius
  apply intervalIntegral.integral_congr
  intro s hs
  have he (η : sphere (0:E) 1) : ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • η.1‖^2 =
      (s^((Module.finrank ℝ E : ℝ)⁻¹))^2 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp η.2, mul_one, Real.norm_eq_abs, sq_abs]
  simp [he]

noncomputable def scalarShellMean (u : ℝ) : ℝ :=
  kernelWindow (fun p => angularVolumeKernel E p.1 p.2) u u

noncomputable def scalarShellVar (u : ℝ) : ℝ :=
  2*unitWindow (squaredRadius E) u-(scalarShellMean E u)^2

theorem shell_variance_eq {u : ℝ} (hu : 0 ≤ u) :
    pairDistanceVariance (volumeShellMeasure E u (u+1)) = scalarShellVar E u := by
  rw [← (volumeShellMeasure_one_centered E hu).objective_eq]
  unfold centeredVarianceObj scalarShellVar scalarShellMean kernelWindow unitWindow
  rw [shell_second_moment E hu, shell_pair_mean_volume_coordinates E hu]
  rfl

theorem scalarShellVar_hasDerivAt (u : ℝ) :
    HasDerivAt (scalarShellVar E)
      (2*(squaredRadius E (u+1)-squaredRadius E u)-
        4*scalarShellMean E u*
          (unitWindow (angularVolumeKernel E (u+1)) u-unitWindow (angularVolumeKernel E u) u)) u := by
  have hm := kernelWindow_diagonal_hasDerivAt (continuous_angularVolumeKernel E)
    (angularVolumeKernel_symmetric (E:=E)) u
  have hq := moving_interval_hasDerivAt (squaredRadius E) (continuous_squaredRadius E) u
  change HasDerivAt (scalarShellMean E) _ u at hm
  change HasDerivAt (unitWindow (squaredRadius E)) _ u at hq
  have h := (hq.const_mul (2:ℝ)).sub (hm.pow 2)
  have he : (2:ℝ)*(squaredRadius E (u+1)-squaredRadius E u)-
      (2:ℕ)*scalarShellMean E u^((2:ℕ)-1)*
        (2*(unitWindow (angularVolumeKernel E (u+1)) u-unitWindow (angularVolumeKernel E u) u)) =
      2*(squaredRadius E (u+1)-squaredRadius E u)-
        4*scalarShellMean E u*
          (unitWindow (angularVolumeKernel E (u+1)) u-unitWindow (angularVolumeKernel E u) u) := by
    norm_num
    ring
  change HasDerivAt (scalarShellVar E) _ u at h
  rw [he] at h
  exact h

#print axioms shell_variance_eq
#print axioms scalarShellVar_hasDerivAt
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut
open scoped Interval
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
theorem shell_rotation_invariant (u v : ℝ) (L : E ≃ₗᵢ[ℝ] E) :
    (volumeShellMeasure E u v).map L = volumeShellMeasure E u v := by
  let B := volumeShell E u v
  let ω := (((volume : Measure E) (ball 0 1))⁻¹ • (volume : Measure E))
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  change (ω.restrict B).map L = ω.restrict B
  ext U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter (volumeShell_measurable E u v))]
  congr 1
  ext z
  simp [B,volumeShell]

theorem shell_potential_angular_integral {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    (∫ ω : sphere (0:E) 1,
      distancePotential (volumeShellMeasure E u (u+1))
        (s^((Module.finrank ℝ E : ℝ)⁻¹) • ω.1) ∂sphereLaw E) =
      ∫ t : ℝ in u..u+1, angularVolumeKernel E s t := by
  let μ := volumeShellMeasure E u (u+1)
  let d := Module.finrank ℝ E
  let _ := sphereLaw_probability E
  have he (s : ℝ) (ω : sphere (0:E) 1) :
      distancePotential μ (s^((d:ℝ)⁻¹) • ω.1) =
        ∫ t : ℝ in u..u+1, ∫ η : sphere (0:E) 1,
          ‖s^((d:ℝ)⁻¹) • ω.1-t^((d:ℝ)⁻¹) • η.1‖ ∂sphereLaw E := by
    exact integral_shell_volumeCoordinate_continuous E hu (by linarith)
      _ (continuous_norm.comp (continuous_const.sub continuous_id))
  change (∫ ω : sphere (0:E) 1, distancePotential μ (s^((d:ℝ)⁻¹) • ω.1) ∂sphereLaw E) = _
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun ω => he s ω))]
  simp_rw [intervalIntegral.integral_of_le (by linarith : u ≤ u+1)]
  have hsC : Continuous (fun q : sphere (0:E) 1 × ℝ =>
      ∫ η : sphere (0:E) 1, ‖s^((d:ℝ)⁻¹) • q.1.1-q.2^((d:ℝ)⁻¹) • η.1‖ ∂sphereLaw E) := by
    have hLip := spherePotential_lipschitz E
    let H (q : sphere (0:E) 1 × ℝ) : E×ℝ := (s^((d:ℝ)⁻¹) • q.1.1,q.2^((d:ℝ)⁻¹))
    have hH : Continuous H := by
      unfold H
      apply Continuous.prodMk
      · fun_prop
      · exact (Real.continuous_rpow_const (by positivity)).comp continuous_snd
    exact hLip.continuous.comp hH
  let f (q : sphere (0:E) 1 × ℝ) :=
    ∫ η : sphere (0:E) 1, ‖s^((d:ℝ)⁻¹) • q.1.1-q.2^((d:ℝ)⁻¹) • η.1‖ ∂sphereLaw E
  have hI : Integrable f ((sphereLaw E).prod (volume.restrict (Ioc u (u+1)))) := by
    let : CompactSpace (sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    rw [← Measure.restrict_univ (μ := sphereLaw E), Measure.prod_restrict]
    apply IntegrableOn.mono_set (t := (univ : Set (sphere (0:E) 1)) ×ˢ Icc u (u+1)) _ (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
    exact hsC.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
  exact integral_integral_swap hI


theorem shell_potential_at_direction {u : ℝ} (hu : 0 ≤ u) (s : ℝ) (e : E) (he : ‖e‖=1) :
    distancePotential (volumeShellMeasure E u (u+1))
      (s^((Module.finrank ℝ E : ℝ)⁻¹) • e) =
      unitWindow (angularVolumeKernel E s) u := by
  let _ := sphereLaw_probability E
  rw [unitWindow,← shell_potential_angular_integral E hu]
  have h (ω : sphere (0:E) 1) : distancePotential (volumeShellMeasure E u (u+1))
      (s^((Module.finrank ℝ E : ℝ)⁻¹) • ω.1) =
        distancePotential (volumeShellMeasure E u (u+1))
          (s^((Module.finrank ℝ E : ℝ)⁻¹) • e) := by
    apply potential_eq_of_norm_eq _ (shell_rotation_invariant E u (u+1))
    rw [norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp ω.2,he]
  simp only [h,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

#print axioms shell_potential_at_direction
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut
open scoped Interval

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem shell_radius_endpoint_balance {u : ℝ} (hu : 0 ≤ u)
    (hz : deriv (scalarShellVar E) u = 0) {e : E} (he : ‖e‖=1) :
    squaredRadius E u-2*scalarShellMean E u*
      distancePotential (volumeShellMeasure E u (u+1)) (u^((Module.finrank ℝ E : ℝ)⁻¹) • e) =
    squaredRadius E (u+1)-2*scalarShellMean E u*
      distancePotential (volumeShellMeasure E u (u+1)) ((u+1)^((Module.finrank ℝ E : ℝ)⁻¹) • e) := by
  rw [(scalarShellVar_hasDerivAt E u).deriv] at hz
  rw [shell_potential_at_direction E hu u e he,shell_potential_at_direction E hu (u+1) e he]
  nlinarith only [hz]

omit [MeasurableSpace E] [BorelSpace E] in
theorem shell_squaredRadius_strictMono :
    StrictMonoOn (squaredRadius E) (Ici 0) := by
  intro x hx y _ hxy
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  exact pow_lt_pow_left₀ (Real.rpow_lt_rpow hx hxy (inv_pos.mpr (by exact_mod_cast hd)))
    (Real.rpow_nonneg hx _) (by decide : (2:ℕ)≠0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem shell_squaredRadius_differentiable {u : ℝ} (hu : 0 < u) :
    let p := ((Module.finrank ℝ E : ℝ)⁻¹)
    HasDerivAt (squaredRadius E) (2*u^p*(p*u^(p-1))) u := by
  intro p
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).pow 2
  change HasDerivAt (squaredRadius E) _ u at h
  simpa [p] using h

#print axioms shell_radius_endpoint_balance
#print axioms shell_squaredRadius_differentiable
end DistanceVariancePolar

open Set Filter Metric MeasureTheory
open scoped Topology Interval ENNReal
noncomputable section
set_option maxHeartbeats 1000000

namespace DistanceVariancePolar
open Asymptotics
open scoped Interval

theorem norm_le_endpoint_of_uIoc_zero {x h : ℝ} (hx : x ∈ Ι 0 h) : ‖x‖ ≤ ‖h‖ := by
  rcases le_total 0 h with hh | hh
  · rw [uIoc_of_le hh] at hx
    rw [Real.norm_of_nonneg hx.1.le, Real.norm_of_nonneg hh]
    exact hx.2
  · rw [uIoc_of_ge hh] at hx
    rw [Real.norm_of_nonpos hx.2, Real.norm_of_nonpos hh]
    linarith [hx.1]

/-- First-order differentiability of an integrand gives a second-order
expansion for its integral over a moving interval. No C² hypothesis. -/
theorem moving_interval_quadratic_expansion {f : ℝ → ℝ} (hf : Continuous f)
    {a slope : ℝ} (hd : HasDerivAt f slope a) :
    (fun h : ℝ => (∫ x : ℝ in a..a+h, f x) - h*f a - slope*(h^2/2)) =o[𝓝 0]
      (fun h : ℝ => h^2) := by
  have hL := hasDerivAt_iff_isLittleO_nhds_zero.mp hd
  have hL' : (fun x : ℝ => f (a+x)-f a-slope*x) =o[𝓝 0] (fun x : ℝ => x) := by
    refine hL.congr (fun x => ?_) (fun _ => rfl)
    simp only [add_comm a x, mul_comm slope x, smul_eq_mul]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hbd⟩ := Metric.eventually_nhds_iff.mp (hL'.bound hε)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with h hh
  have hh' : ‖h‖ < δ := by simpa [mem_ball,dist_zero_right] using hh
  have hb (x : ℝ) (hx : x ∈ Ι 0 h) : ‖f (a+x)-f a-slope*x‖ ≤ ε*‖h‖ := by
    have hn := norm_le_endpoint_of_uIoc_zero hx
    exact (hbd (by simpa [dist_zero_right] using hn.trans_lt hh')).trans
      (mul_le_mul_of_nonneg_left hn hε.le)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hEq : (∫ x : ℝ in (0:ℝ)..h, f (a+x)-f a-slope*x) =
      (∫ x : ℝ in a..a+h, f x)-h*f a-slope*(h^2/2) := by
    have hInt : IntervalIntegrable (fun x : ℝ => f (a+x)) volume 0 h :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hC : IntervalIntegrable (fun _ : ℝ => f a) volume 0 h := intervalIntegrable_const
    have hP : IntervalIntegrable (fun x : ℝ => slope*x) volume 0 h :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hInt.sub hC) hP,
      intervalIntegral.integral_sub hInt hC, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    have he : (∫ x : ℝ in (0:ℝ)..h, f (a+x)) = ∫ x : ℝ in a..a+h, f x := by
      simp
    rw [he, show (∫ x : ℝ in (0:ℝ)..h, x) = h^2/2 by
      simp
    ]
    simp only [sub_zero, smul_eq_mul]
  rw [hEq, sub_zero] at hi
  calc
    _ ≤ (ε*‖h‖)*|h| := hi
    _ = ε*‖h^2‖ := by rw [norm_pow, Real.norm_eq_abs h, pow_two]; ring

#print axioms moving_interval_quadratic_expansion
end DistanceVariancePolar

namespace DistanceVariancePolar
open Asymptotics
open scoped Interval

noncomputable def tinyRectangle (K : ℝ×ℝ → ℝ) (a b h : ℝ) : ℝ :=
  ∫ s : ℝ in a..a+h, ∫ t : ℝ in b..b+h, K (s,t)

theorem abs_sub_le_segment_length {a x h : ℝ} (hx : x ∈ Ι a (a+h)) : |x-a|≤|h| := by
  rcases le_total 0 h with hh | hh
  · have ha : a ≤ a+h := by linarith
    rw [uIoc_of_le ha] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le),abs_of_nonneg hh]
    linarith [hx.2]
  · have ha : a+h ≤ a := by linarith
    rw [uIoc_of_ge ha] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos hh]
    linarith [hx.1]

/-- The double average on a shrinking rectangle tends to the boundary
kernel value. The orientation is handled by squaring its common increment. -/
theorem tinyRectangle_quadratic_expansion {K : ℝ×ℝ → ℝ} (hK : Continuous K) (a b : ℝ) :
    (fun h : ℝ => tinyRectangle K a b h-h^2*K (a,b)) =o[𝓝 0] (fun h : ℝ => h^2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hbd⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x := (a,b))) ε hε
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with h hh
  have hh' : |h| < δ := by simpa [mem_ball,Real.dist_eq] using hh
  let F (s t : ℝ) := K (s,t)-K (a,b)
  have hb (s : ℝ) (hs : s ∈ Ι a (a+h)) (t : ℝ) (ht : t ∈ Ι b (b+h)) :
      ‖F s t‖ ≤ ε := by
    have hp : dist (s,t) (a,b) < δ := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
      exact ⟨(abs_sub_le_segment_length hs).trans_lt hh',(abs_sub_le_segment_length ht).trans_lt hh'⟩
    exact (hbd hp).le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs => intervalIntegral.norm_integral_le_of_norm_le_const (hb s hs))
  rw [show a+h-a=h by ring, show b+h-b=h by ring] at hI
  have he (s : ℝ) : (∫ t : ℝ in b..b+h, F s t) =
      (∫ t : ℝ in b..b+h, K (s,t))-h*K (a,b) := by
    have hc : Continuous (fun t : ℝ => K (s,t)) := hK.comp (by fun_prop)
    unfold F
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const]
    simp
  simp_rw [he] at hI
  have hC := continuous_interval_kernel K hK b (b+h)
  rw [intervalIntegral.integral_sub (hC.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const] at hI
  simp only [smul_eq_mul,add_sub_cancel_left] at hI
  change ‖(∫ s : ℝ in a..a+h, ∫ t : ℝ in b..b+h, K (s,t))-h^2*K (a,b)‖ ≤ _
  rw [pow_two, mul_assoc]
  exact hI.trans_eq (by rw [norm_mul,Real.norm_eq_abs]; ring)

#print axioms tinyRectangle_quadratic_expansion
end DistanceVariancePolar

namespace VarianceQuantitativeConcavity

/-- Extract a strict local minimum from the finite replacement identity and
second-order bounds. The objective and pair mean need not be C². -/
theorem strict_increment_of_replacement_limits
    (V I J M : ℝ → ℝ) {u m C j s : ℝ}
    (hid : ∀ᶠ h : ℝ in 𝓝[≠] 0, V (u+h)-V u=2*I h+2*m*J h-(M h)^2)
    (hI : ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[≠] 0, C-ε ≤ I h / h^2)
    (hJ : Tendsto (fun h => J h/h^2) (𝓝[≠] 0) (𝓝 j))
    (hM : Tendsto (fun h => M h/h) (𝓝[≠] 0) (𝓝 s))
    (hpositive : 0 < 2*C+2*m*j-s^2) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, V u < V (u+h) := by
  let ε := (2*C+2*m*j-s^2)/4
  have hε : 0 < ε := by unfold ε; positivity
  have hL : Tendsto (fun h => (2*m)*(J h/h^2)-(M h/h)^2) (𝓝[≠] 0)
      (𝓝 ((2*m)*j-s^2)) :=
    (hJ.const_mul (2*m)).sub (hM.pow 2)
  have hL' : ∀ᶠ h : ℝ in 𝓝[≠] 0, 2*m*j-s^2-ε < (2*m)*(J h/h^2)-(M h/h)^2 :=
    hL.eventually_const_lt (by linarith)
  filter_upwards [hid,hI ε hε,hL',self_mem_nhdsWithin] with h he hIh hLh hh
  have hh₀ : h ≠ 0 := hh
  have hh₂ : 0 < h^2 := sq_pos_of_ne_zero hh₀
  have hpos : 0 < 2*(I h/h^2)+(2*m)*(J h/h^2)-(M h/h)^2 := by
    unfold ε at hIh hLh
    linarith only [hIh,hLh,hpositive]
  have he' : (V (u+h)-V u)/h^2=2*(I h/h^2)+(2*m)*(J h/h^2)-(M h/h)^2 := by
    rw [he,div_pow]
    ring
  exact sub_pos.mp ((div_pos_iff_of_pos_right hh₂).mp (he' ▸ hpos))

#print axioms strict_increment_of_replacement_limits
end VarianceQuantitativeConcavity


namespace DistanceVariancePolar
open Asymptotics
open scoped Interval
noncomputable def doubleBoundary (K : ℝ×ℝ → ℝ) (u h : ℝ) : ℝ :=
  boundaryIncrement (fun s => boundaryIncrement (fun t => K (s,t)) u h) u h

theorem kernelWindow_diagonal_increment {K : ℝ×ℝ → ℝ} (hK : Continuous K)
    (hSym : ∀ s t : ℝ, K (s,t)=K (t,s)) (u h : ℝ) :
    kernelWindow K (u+h) (u+h)-kernelWindow K u u =
      2*boundaryIncrement (fun s => unitWindow (fun t => K (s,t)) u) u h +
        doubleBoundary K u h := by
  let F (v : ℝ) (s : ℝ) := unitWindow (fun t => K (s,t)) v
  have hF (v : ℝ) : Continuous (F v) := continuous_unitWindow_kernel K hK v
  have he : (fun s => boundaryIncrement (fun t => K (s,t)) u h) = F (u+h)-F u := by
    funext s
    symm
    exact unitWindow_increment _ (hK.comp (by fun_prop)) _ _
  have h1 := unitWindow_increment (F (u+h)) (hF (u+h)) u h
  have h2 := unitWindow_increment (F u) (hF u) u h
  change kernelWindow K (u+h) (u+h)-kernelWindow K u (u+h) = _ at h1
  change kernelWindow K (u+h) u-kernelWindow K u u = _ at h2
  rw [kernelWindow_comm hK hSym u (u+h)] at h1
  change _ = 2*boundaryIncrement (F u) u h+doubleBoundary K u h
  rw [doubleBoundary,he,boundaryIncrement_sub _ _ (hF (u+h)) (hF u),←h1,←h2]
  ring

theorem doubleBoundary_eq_rectangles {K : ℝ×ℝ → ℝ} (hK : Continuous K) (u h : ℝ) :
    doubleBoundary K u h = tinyRectangle K (u+1) (u+1) h-tinyRectangle K (u+1) u h-
      (tinyRectangle K u (u+1) h-tinyRectangle K u u h) := by
  unfold doubleBoundary boundaryIncrement tinyRectangle
  rw [intervalIntegral.integral_sub ((continuous_interval_kernel K hK _ _).intervalIntegrable _ _)
      ((continuous_interval_kernel K hK _ _).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((continuous_interval_kernel K hK _ _).intervalIntegrable _ _)
      ((continuous_interval_kernel K hK _ _).intervalIntegrable _ _)]

theorem doubleBoundary_quadratic_expansion {K : ℝ×ℝ → ℝ} (hK : Continuous K) (u : ℝ) :
    (fun h : ℝ => doubleBoundary K u h-h^2*(K (u+1,u+1)-K (u+1,u)-(K (u,u+1)-K (u,u)))) =o[𝓝 0]
      (fun h : ℝ => h^2) := by
  refine ((tinyRectangle_quadratic_expansion hK (u+1) (u+1)).sub
    (tinyRectangle_quadratic_expansion hK (u+1) u) |>.sub
      ((tinyRectangle_quadratic_expansion hK u (u+1)).sub
        (tinyRectangle_quadratic_expansion hK u u))).congr (fun h => ?_) (fun _ => rfl)
  simp only [doubleBoundary_eq_rectangles hK]
  ring

#print axioms kernelWindow_diagonal_increment
#print axioms doubleBoundary_quadratic_expansion
end DistanceVariancePolar


namespace DistanceVariancePolar
open scoped Interval

/-- A comparison valid for both signs of a small shell replacement.  A
competitor below the chord on the old shell and above the chord outside
has at least the chord's boundary increment. -/
theorem boundaryIncrement_comparison {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (u h δ : ℝ) (hh : |h| ≤ min δ 1)
    (hin : ∀ x ∈ Icc u (u+1), f x ≤ g x)
    (hout : ∀ x ∈ Icc (u-δ) (u+1+δ), x ≤ u ∨ u+1 ≤ x → g x ≤ f x) :
    boundaryIncrement g u h ≤ boundaryIncrement f u h := by
  have hl := (abs_le.mp (hh.trans (min_le_left δ 1))).1
  have hu := (abs_le.mp (hh.trans (min_le_left δ 1))).2
  have hL := (abs_le.mp (hh.trans (min_le_right δ 1))).1
  have hU := (abs_le.mp (hh.trans (min_le_right δ 1))).2
  have hδ : 0 ≤ δ := (abs_nonneg h).trans (hh.trans (min_le_left δ 1))
  rcases le_total 0 h with hp | hn
  · have hi : (∫ x in u..u+h, f x) ≤ ∫ x in u..u+h, g x := by
      refine intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) ?_
      intro x hx
      exact hin x ⟨hx.1,hx.2.trans (by linarith)⟩
    have ho : (∫ x in u+1..u+1+h, g x) ≤ ∫ x in u+1..u+1+h, f x := by
      refine intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _) ?_
      intro x hx
      exact hout x ⟨(by linarith [hx.1]),(by linarith [hx.2])⟩ (Or.inr hx.1)
    exact sub_le_sub ho hi
  · have hi : (∫ x in u+1+h..u+1, f x) ≤ ∫ x in u+1+h..u+1, g x := by
      refine intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) ?_
      intro x hx
      exact hin x ⟨(by linarith [hx.1]),hx.2⟩
    have ho : (∫ x in u+h..u, g x) ≤ ∫ x in u+h..u, f x := by
      refine intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _) ?_
      intro x hx
      exact hout x ⟨(by linarith [hx.1]),(by linarith [hx.2])⟩ (Or.inl hx.2)
    unfold boundaryIncrement
    rw [intervalIntegral.integral_symm (u+1+h) (u+1),
      intervalIntegral.integral_symm (u+1+h) (u+1),
      intervalIntegral.integral_symm (u+h) u,
      intervalIntegral.integral_symm (u+h) u]
    linarith

#print axioms boundaryIncrement_comparison
end DistanceVariancePolar


namespace DistanceVariancePolar
open Asymptotics
open scoped Interval

theorem boundaryIncrement_quadratic {g : ℝ → ℝ} (hg : Continuous g) {u l r : ℝ}
    (hl : HasDerivAt g l u) (hr : HasDerivAt g r (u+1)) (he : g u = g (u+1)) :
    (fun h : ℝ => boundaryIncrement g u h-h^2*((r-l)/2)) =o[𝓝 0] (fun h : ℝ => h^2) := by
  refine ((moving_interval_quadratic_expansion hg hr).sub
    (moving_interval_quadratic_expansion hg hl)).congr (fun h => ?_) (fun _ => rfl)
  simp only [boundaryIncrement,he]
  ring

theorem boundaryIncrement_tendsto_quadratic {g : ℝ → ℝ} (hg : Continuous g) {u l r : ℝ}
    (hl : HasDerivAt g l u) (hr : HasDerivAt g r (u+1)) (he : g u = g (u+1)) :
    Tendsto (fun h => boundaryIncrement g u h / h^2) (𝓝[≠] (0:ℝ)) (𝓝 ((r-l)/2)) := by
  have hn : 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) := nhdsWithin_le_nhds
  have h := ((boundaryIncrement_quadratic hg hl hr he).mono hn).tendsto_div_nhds_zero
  have h' := h.add (tendsto_const_nhds (x := (r-l)/2))
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hz : h^2 ≠ 0 := pow_ne_zero _ (by simpa using hh)
  rw [sub_div,mul_div_cancel_left₀ _ hz,sub_add_cancel]

#print axioms boundaryIncrement_tendsto_quadratic
end DistanceVariancePolar


namespace DistanceVariancePolar
open VarianceCut VarianceQuantitativeConcavity Asymptotics
open scoped Interval

noncomputable def windowPotential (K : ℝ×ℝ → ℝ) (u s : ℝ) : ℝ := unitWindow (fun t => K (s,t)) u

theorem boundaryIncrement_const_mul {f : ℝ → ℝ} (x u h : ℝ) :
    boundaryIncrement (fun t => x*f t) u h = x*boundaryIncrement f u h := by
  unfold boundaryIncrement
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem moving_variance_replacement_identity {K : ℝ×ℝ → ℝ} (hK : Continuous K)
    (hSym : ∀ s t : ℝ, K (s,t)=K (t,s)) {q : ℝ → ℝ} (hq : Continuous q) (u h : ℝ) :
    let M (u : ℝ) := kernelWindow K u u
    let V (u : ℝ) := 2*unitWindow q u-(M u)^2
    let f (s : ℝ) := q s-2*M u*windowPotential K u s
    V (u+h)-V u =
      2*boundaryIncrement f u h-2*M u*doubleBoundary K u h-(M (u+h)-M u)^2 := by
  intro M V f
  have hF := continuous_unitWindow_kernel K hK u
  change Continuous (windowPotential K u) at hF
  have hm := kernelWindow_diagonal_increment hK hSym u h
  change M (u+h)-M u = 2*boundaryIncrement (windowPotential K u) u h+doubleBoundary K u h at hm
  have he := unitWindow_increment q hq u h
  have hf : boundaryIncrement f u h =
      boundaryIncrement q u h-2*M u*boundaryIncrement (windowPotential K u) u h := by
    change boundaryIncrement (q-(fun t => (2*M u)*windowPotential K u t)) u h = _
    have hFc : Continuous (fun t => (2*M u)*windowPotential K u t) := continuous_const.mul hF
    rw [boundaryIncrement_sub _ _ hq hFc,boundaryIncrement_const_mul]
  unfold V
  rw [hf]
  linear_combination (2:ℝ)*he-(2*M u)*hm

theorem doubleBoundary_negative_tendsto {K : ℝ×ℝ → ℝ} (hK : Continuous K) (u : ℝ) :
    Tendsto (fun h : ℝ => -doubleBoundary K u h/h^2) (𝓝[≠] 0)
      (𝓝 (K (u+1,u)+K (u,u+1)-K (u+1,u+1)-K (u,u))) := by
  let j := K (u+1,u+1)-K (u+1,u)-(K (u,u+1)-K (u,u))
  have hn : 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) := nhdsWithin_le_nhds
  have h := ((doubleBoundary_quadratic_expansion hK u).mono hn).tendsto_div_nhds_zero
  change Tendsto (fun h : ℝ => (doubleBoundary K u h-h^2*j)/h^2) (𝓝[≠] 0) (𝓝 0) at h
  have h' := h.neg.sub (tendsto_const_nhds (x := j))
  rw [neg_zero,zero_sub] at h'
  have he : -j = K (u+1,u)+K (u,u+1)-K (u+1,u+1)-K (u,u) := by unfold j; ring
  rw [he] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h^2 ≠ 0 := pow_ne_zero _ hh
  rw [sub_div,mul_div_cancel_left₀ _ hn,neg_sub,neg_div]
  ring

theorem moving_variance_strict_from_chord {K : ℝ×ℝ → ℝ} (hK : Continuous K)
    (hSym : ∀ s t : ℝ, K (s,t)=K (t,s)) {q g : ℝ → ℝ} (hq : Continuous q)
    (hg : Continuous g) {u l r δ : ℝ} (hδ : 0 < δ)
    (hl : HasDerivAt g l u) (hr : HasDerivAt g r (u+1)) (he : g u=g (u+1))
    (hin : ∀ x ∈ Icc u (u+1), q x-2*kernelWindow K u u*windowPotential K u x ≤ g x)
    (hout : ∀ x ∈ Icc (u-δ) (u+1+δ), x ≤ u ∨ u+1 ≤ x →
      g x ≤ q x-2*kernelWindow K u u*windowPotential K u x)
    (hpositive : let m := kernelWindow K u u
      let j := K (u+1,u)+K (u,u+1)-K (u+1,u+1)-K (u,u)
      let slope := 2*(windowPotential K u (u+1)-windowPotential K u u)
      0 < (r-l)+2*m*j-slope^2) :
    let V (u : ℝ) := 2*unitWindow q u-(kernelWindow K u u)^2
    ∀ᶠ h : ℝ in 𝓝[≠] 0, V u < V (u+h) := by
  intro V
  let m := kernelWindow K u u
  let f (s : ℝ) := q s-2*m*windowPotential K u s
  let M (h : ℝ) := kernelWindow K (u+h) (u+h)-m
  let j := K (u+1,u)+K (u,u+1)-K (u+1,u+1)-K (u,u)
  let slope := 2*(windowPotential K u (u+1)-windowPotential K u u)
  have hf : Continuous f := hq.sub (continuous_const.mul (continuous_unitWindow_kernel K hK u))
  apply strict_increment_of_replacement_limits V (fun h => boundaryIncrement f u h)
    (fun h => -doubleBoundary K u h) M (m := m) (C := (r-l)/2) (j := j) (s := slope)
  · filter_upwards with h
    have ht := moving_variance_replacement_identity hK hSym hq u h
    change V (u+h)-V u = _ at ht
    rw [ht]
    unfold M m
    ring
  · intro ε hε
    have ht := boundaryIncrement_tendsto_quadratic hg hl hr he
    have hl := ht.eventually_const_lt (show (r-l)/2-ε < (r-l)/2 by linarith)
    have hn : 𝓝[≠] (0:ℝ) ≤ 𝓝 (0:ℝ) := nhdsWithin_le_nhds
    have hN : Metric.ball (0:ℝ) (min δ 1) ∈ 𝓝[≠] (0:ℝ) :=
      hn (Metric.ball_mem_nhds _ (lt_min hδ zero_lt_one))
    have hclose : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ min δ 1 := by
      filter_upwards [hN] with h hh
      have ha : |h| < min δ 1 := by simpa [mem_ball,Real.dist_eq] using hh
      exact ha.le
    filter_upwards [hl,hclose,self_mem_nhdsWithin] with h hi hh hn
    have hc := boundaryIncrement_comparison hf hg u h δ hh hin hout
    exact hi.le.trans (div_le_div_of_nonneg_right hc (sq_nonneg _))
  · exact doubleBoundary_negative_tendsto hK u
  · have hd := kernelWindow_diagonal_hasDerivAt hK hSym u
    simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm,M,m,slope,windowPotential] using hd.tendsto_slope_zero
  · dsimp [m,j,slope] at hpositive ⊢
    linarith only [hpositive]

#print axioms moving_variance_replacement_identity
#print axioms moving_variance_strict_from_chord
end DistanceVariancePolar


namespace VarianceQuantitativeConcavity
open scoped Topology

/-- Transport the strong convexity chord from the squared physical radius
to a local window in volume coordinates.  The extended chord also controls
the thin replacement outside the old window for either orientation. -/
theorem curved_chord_volume_transport {q F : ℝ → ℝ} (hq : Continuous q)
    (hmono : StrictMonoOn q (Ici 0)) (hq0 : ∀ x ≥ 0, 0 ≤ q x)
    {u T k dl dr : ℝ} (hu : 0 < u) (hT : q (u+1) < T)
    (hF : ConvexOn ℝ (Icc 0 T) (fun x => F x-k*x^2))
    (he : F (q u)=F (q (u+1)))
    (hdl : HasDerivAt q dl u) (hdr : HasDerivAt q dr (u+1)) :
    ∃ δ > 0, ∃ g : ℝ → ℝ,
      Continuous g ∧ g u=g (u+1) ∧
      HasDerivAt g (k*dl*(q u-q (u+1))) u ∧
      HasDerivAt g (k*dr*(q (u+1)-q u)) (u+1) ∧
      (∀ x ∈ Icc u (u+1), F (q x) ≤ g x) ∧
      (∀ x ∈ Icc (u-δ) (u+1+δ), x ≤ u ∨ u+1 ≤ x → g x ≤ F (q x)) := by
  let g := fun s => F (q u)+k*(q s-q u)*(q s-q (u+1))
  have hgb := (hq.continuousAt (x := u+1)).eventually_lt_const hT
  obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff.mp hgb
  let δ : ℝ := min (u/2) (ε/2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hl := min_le_left (u/2) (ε/2)
  have hr := min_le_right (u/2) (ε/2)
  have hupper : q (u+1+δ) < T := by
    apply hεb
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ]
    linarith
  have hmono₀ := hmono.monotoneOn
  have hq₀ : 0 ≤ q u := hq0 u hu.le
  have hq₁ : 0 ≤ q (u+1) := hq0 (u+1) (by positivity)
  have hb : q u < q (u+1) := hmono (show u ∈ Ici (0:ℝ) from hu.le)
    (show u+1 ∈ Ici (0:ℝ) by change 0 ≤ u+1; positivity) (by linarith)
  obtain ⟨hin,hout⟩ := convex_quadratic_chord hF (show q u ∈ Icc 0 T from ⟨hq₀,hb.le.trans hT.le⟩)
    (show q (u+1) ∈ Icc 0 T from ⟨hq₁,hT.le⟩) hb he
  refine ⟨δ,hδ,g,by unfold g; fun_prop,by simp [g],?_,?_,?_,?_⟩
  · have h := ((((hdl.sub_const (q u)).const_mul k).mul (hdl.sub_const (q (u+1)))).const_add (F (q u)))
    simpa [g,mul_assoc,mul_comm,mul_left_comm] using h
  · have h := ((((hdr.sub_const (q u)).const_mul k).mul (hdr.sub_const (q (u+1)))).const_add (F (q u)))
    simpa [g,mul_assoc,mul_comm,mul_left_comm] using h
  · intro x hx
    exact hin (q x) ⟨hmono₀ hu.le (hu.le.trans hx.1) hx.1,
      hmono₀ (hu.le.trans hx.1) (by positivity : 0≤u+1) hx.2⟩
  · intro x hx hs
    have hx₀ : 0 ≤ x := by linarith [hx.1]
    have hx₁ : 0 ≤ u+1+δ := by positivity
    have hqx : q x ∈ Icc 0 T := ⟨hq0 x hx₀,(hmono₀ hx₀ hx₁ hx.2).trans hupper.le⟩
    exact hout (q x) hqx (hs.imp (hmono₀ hx₀ hu.le) (hmono₀ (by positivity : 0≤u+1) hx₀))

#print axioms curved_chord_volume_transport
end VarianceQuantitativeConcavity


namespace DistanceVariancePolar
open VarianceCut VarianceKernelAverage VarianceQuantitativeConcavity Asymptotics
open scoped Interval

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A stationary shell is a strict local minimum if the geometric
curvature, sphere gap and squared-speed terms have positive margin. -/
theorem shell_strict_of_curvature_margin {u T : ℝ} (hu : 0 < u)
    (hd : 4 ≤ Module.finrank ℝ E) (hT : squaredRadius E (u+1) < T)
    (hz : deriv (scalarShellVar E) u=0)
    (hpos :
      let q := squaredRadius E
      let p := ((Module.finrank ℝ E : ℝ)⁻¹)
      let d : ℝ := Module.finrank ℝ E
      let dl := 2*u^p*(p*u^(p-1))
      let dr := 2*(u+1)^p*(p*(u+1)^(p-1))
      let μ := volumeShellMeasure E u (u+1)
      let Q := ∫ y : E, ‖y‖^2 ∂μ
      let K (p : ℝ×ℝ) := angularVolumeKernel E p.1 p.2
      let m := scalarShellMean E u
      let k := 2*m*((d-1)*(d-3)*(T+Q)^(-3/2:ℝ)/(8*d*(d+2)))
      let j := K (u+1,u)+K (u,u+1)-K (u+1,u+1)-K (u,u)
      let slope := 2*(windowPotential K u (u+1)-windowPotential K u u)
      0 < k*(dr+dl)*(q (u+1)-q u)+2*m*j-slope^2) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, scalarShellVar E u < scalarShellVar E (u+h) := by
  let q := squaredRadius E
  let p := ((Module.finrank ℝ E : ℝ)⁻¹)
  let d : ℝ := Module.finrank ℝ E
  let dl := 2*u^p*(p*u^(p-1))
  let dr := 2*(u+1)^p*(p*(u+1)^(p-1))
  let μ := volumeShellMeasure E u (u+1)
  let Q := ∫ y : E, ‖y‖^2 ∂μ
  let K (p : ℝ×ℝ) := angularVolumeKernel E p.1 p.2
  let m := scalarShellMean E u
  let α := (d-1)*(d-3)*(T+Q)^(-3/2:ℝ)/(8*d*(d+2))
  let k := 2*m*α
  obtain ⟨e,he⟩ := exists_norm_eq E (by norm_num : (0:ℝ) ≤ 1)
  have hLaw := volumeShellMeasure_one_centered E hu.le
  let _ := hLaw.probability
  let P (x : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt x • e)
  let F (x : ℝ) := x-2*m*P x
  have hT₀ : 0 < T := (sq_nonneg _).trans_lt hT
  have hμrot := shell_rotation_invariant E u (u+1)
  have hc := centered_quadratic_concavity hLaw hd hμrot e he hT₀
  change ConcaveOn ℝ (Icc 0 T) (fun x => P x+α*x^2) at hc
  have hm_eq : m = innerSpaceMean μ μ := (shell_pair_mean_volume_coordinates E hu.le).symm
  have hm : 0 ≤ m := hm_eq ▸ (innerSpaceMean_pos_of_centeredCappedLaw hLaw).le
  have hConv : ConvexOn ℝ (Icc 0 T) (fun x => F x-k*x^2) := by
    have hh := (convexOn_id (convex_Icc (0:ℝ) T)).sub (ConcaveOn.smul (by positivity : 0 ≤ 2*m) hc)
    have hEq : (id-(fun x => (2*m) • (P x+α*x^2))) = (fun x => F x-k*x^2) := by
      funext x
      change x-(2*m)*(P x+α*x^2) = F x-k*x^2
      unfold F k
      ring
    rwa [hEq] at hh
  have hF (x : ℝ) (hx : 0 ≤ x) : F (q x)=q x-2*m*windowPotential K u x := by
    unfold F P q squaredRadius windowPotential K
    rw [Real.sqrt_sq (Real.rpow_nonneg hx _)]
    rw [← shell_potential_at_direction E hu.le x e he]
    rfl
  have heq : F (q u)=F (q (u+1)) := by
    rw [hF u hu.le,hF (u+1) (by positivity)]
    have hb := shell_radius_endpoint_balance E hu.le hz he
    rw [shell_potential_at_direction E hu.le _ e he,shell_potential_at_direction E hu.le _ e he] at hb
    exact hb
  have hdl : HasDerivAt q dl u := shell_squaredRadius_differentiable E hu
  have hdr : HasDerivAt q dr (u+1) := shell_squaredRadius_differentiable E (by positivity)
  have hq0 : ∀ x ≥ 0, 0 ≤ q x := fun _ _ => sq_nonneg _
  obtain ⟨δ,hδ,g,hg,hge,hgl,hgr,hin,hout⟩ :=
    curved_chord_volume_transport (continuous_squaredRadius E) (shell_squaredRadius_strictMono E)
      hq0 hu hT hConv heq hdl hdr
  -- Shrink the transport radius once more, so outside arguments remain nonnegative.
  let δ₀ := min δ (u/2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by positivity)
  have hδd : δ₀ ≤ δ := min_le_left _ _
  have hδu : δ₀ ≤ u/2 := min_le_right _ _
  refine moving_variance_strict_from_chord (continuous_angularVolumeKernel E)
    (angularVolumeKernel_symmetric (E:=E)) (continuous_squaredRadius E) hg hδ₀ hgl hgr hge ?_ ?_ ?_
  · intro x hx
    change q x-2*m*windowPotential K u x ≤ g x
    rw [← hF x (hu.le.trans hx.1)]
    exact hin x hx
  · intro x hx hs
    change g x ≤ q x-2*m*windowPotential K u x
    rw [← hF x (by linarith [hx.1])]
    apply hout x ⟨(by linarith [hx.1]),(by linarith [hx.2])⟩ hs
  · let j := K (u+1,u)+K (u,u+1)-K (u+1,u+1)-K (u,u) 
    let slope := 2*(windowPotential K u (u+1)-windowPotential K u u)
    change 0 < k*(dr+dl)*(q (u+1)-q u)+2*m*j-slope^2 at hpos
    change 0 < k*dr*(q (u+1)-q u)-k*dl*(q u-q (u+1))+2*m*j-slope^2
    nlinarith only [hpos]

#print axioms shell_strict_of_curvature_margin
end DistanceVariancePolar

namespace VarianceQuantitativeConcavity

theorem repaired_gap_scale_lower {R a J : ℝ} (ha : 0 ≤ a) (hRa : a < R)
    (hJ : J ≥ (R-a)^2/(R+a) *
      (2/(Real.sqrt (2+2*((R-a)^2/(R+a)^2))+Real.sqrt 2))) :
    (Real.sqrt 2/8)*(1+(R-a)/(R+a))^2*(R^2-a^2)^2 ≤ 2*J*R^3 := by
  let v := R+a
  let δ := (R-a)/v
  let k := Real.sqrt (2+2*δ^2)+Real.sqrt 2
  let D := R^2-a^2
  have hR : 0 < R := ha.trans_lt hRa
  have hv : 0 < v := by unfold v; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hk : 0 < k := by unfold k; positivity
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h2sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hS : Real.sqrt (1+δ^2) ≤ 1+δ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hK : k ≤ 2*Real.sqrt 2*(1+δ) := by
    have he : Real.sqrt (2+2*δ^2)=Real.sqrt 2*Real.sqrt (1+δ^2) := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1; ring
    unfold k
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hS h2.le,mul_nonneg h2.le hδ]
  have heδ : (1+δ)*v=2*R := by unfold δ v; field_simp; ring
  have hD : D=(R-a)*v := by unfold D v; ring
  have ha0 : (R-a)^2/v*(2/k) ≤ J := by
    change _ ≤ J at hJ
    have he : (R-a)^2/v^2=δ^2 := by unfold δ; rw [div_pow]
    rwa [he] at hJ

  have hcf : Real.sqrt 2/8*(1+δ)^2 ≤ (1+δ)^3/(2*k) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*k)).mpr
    have hp := mul_le_mul_of_nonneg_left hK (show 0 ≤ Real.sqrt 2/4*(1+δ)^2 by positivity)
    have hp' : Real.sqrt 2/4*(1+δ)^2 * (2*Real.sqrt 2*(1+δ))=(1+δ)^3 := by
      linear_combination ((1+δ)^3/2)*h2sq
    rw [hp'] at hp
    linarith only [hp]
  have he : (1+δ)^3/(2*k)*D^2 = 2*((R-a)^2/v*(2/k))*R^3 := by
    have hR_eq : R=(1+δ)*v/2 := by linarith
    rw [hD,hR_eq]
    field_simp [hv.ne',hk.ne']
  change Real.sqrt 2/8*(1+δ)^2*D^2 ≤ _
  exact ((mul_le_mul_of_nonneg_right hcf (sq_nonneg D)).trans_eq he).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha0 (by norm_num : (0:ℝ) ≤ 2))
      (pow_nonneg hR.le _))

theorem repaired_curvature_normalization {R d a W C : ℝ} (hR : 0 < R)
    (hd : 0 < d) (ha : 0 ≤ a) (haR : a < R)
    (hW : W=R^2/d*(1-(a/R)^d)*(1+(a/R)^(2-d)))
    (hC : C*R^3=(d-1)*(d-3)/(4*Real.sqrt 2*d*(d+2))) :
    C*W*R^3 = (R^2-a^2)*
      (((d-1)*(d-3))/(4*Real.sqrt 2*d^2*(d+2))*
      ((1-(a/R)^d)*(1+(a/R)^(2-d))/(1-(a/R)^2))) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hpos : 0 < 1-(a/R)^2 := by
    have ha₀ : 0 ≤ a/R := div_nonneg ha hR.le
    have ha₁ : a/R < 1 := (div_lt_one hR).mpr haR
    nlinarith [mul_pos (show 0 < 1-a/R by linarith) (show 0 < 1+a/R by linarith)]
  rw [show C*W*R^3=(C*R^3)*W by ring,hC,hW]
  let Y := (1-(a/R)^d)*(1+(a/R)^(2-d))
  let Z := 1-(a/R)^2
  have he : R^2-a^2=R^2*Z := by unfold Z; field_simp
  have hh : (R^2-a^2)*(Y/Z)=R^2*Y := by rw [he,mul_assoc,mul_div_cancel₀ Y hpos.ne']
  change _ = (R^2-a^2)*(((d-1)*(d-3))/(4*Real.sqrt 2*d^2*(d+2))*(Y/Z))
  rw [show (R^2-a^2)*(((d-1)*(d-3))/(4*Real.sqrt 2*d^2*(d+2))*(Y/Z)) =
      (((d-1)*(d-3))/(4*Real.sqrt 2*d^2*(d+2)))*((R^2-a^2)*(Y/Z)) by ring,hh]
  unfold Y
  field_simp [hd.ne',hs.ne',show d+2≠0 by linarith]

theorem relative_gap_lower_thick_critical {t d : ℝ} (ht : 0 < t) (ht' : t < 1)
    (_hd : 0 < d) (hd' : d ≤ 35) (hthick : 4/5 < d*(-Real.log t)/2) :
    (1/50:ℝ) ≤ (1-t)/(1+t) := by
  let l := -Real.log t
  have hl : 0 < l := neg_pos.mpr (Real.log_neg ht ht')
  have hl₁ : (8/175:ℝ) < l := by
    have h := mul_le_mul_of_nonneg_right hd' hl.le
    change (4/5:ℝ) < d*l/2 at hthick
    linarith
  have ht_eq : t=(Real.exp l)⁻¹ := by
    unfold l
    rw [Real.exp_neg,Real.exp_log ht,inv_inv]
  rw [ht_eq]
  have hE := Real.exp_pos l
  have hB : (1:ℝ)+l ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
  apply (le_div_iff₀ (by positivity : 0<1+(Real.exp l)⁻¹)).mpr
  apply (mul_le_mul_iff_left₀ hE).mp
  field_simp [hE.ne']
  linarith

#print axioms repaired_gap_scale_lower
#print axioms repaired_curvature_normalization
#print axioms relative_gap_lower_thick_critical
end VarianceQuantitativeConcavity

namespace DistanceVariancePolar
open VarianceCut

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem shell_secondMoment_le_outer {u : ℝ} (hu : 0 ≤ u) :
    (∫ x : E, ‖x‖^2 ∂volumeShellMeasure E u (u+1)) ≤ squaredRadius E (u+1) := by
  let μ := volumeShellMeasure E u (u+1)
  let R := (u+1)^((Module.finrank ℝ E : ℝ)⁻¹)
  have hR : 0 < R := by unfold R; positivity
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hLaw := volumeShellMeasure_one_centered E hu
  let _ := hLaw.probability
  have hAE : ∀ᵐ x ∂μ, x ∈ volumeShell E u (u+1) :=
    ae_restrict_mem (volumeShell_measurable E u (u+1))
  have hBound : ∀ᵐ x : E ∂μ, ‖x‖ ≤ R := hAE.mono fun x hx => by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le hd.ne').mp
    have he : R^(Module.finrank ℝ E) = u+1 := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
    rw [he]
    exact hx.2
  have h := integral_mono_ae hLaw.h₂ (integrable_const (R^2))
    (hBound.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
  simpa [μ,R,squaredRadius,Measure.real] using h

theorem quantCurvature_rpow_scale {R : ℝ} (hR : 0 < R) :
    (2*R^2)^(-3/2:ℝ) = (2*Real.sqrt 2*R^3)⁻¹ := by
  rw [show (-3/2:ℝ)=-(3/2) by norm_num,Real.rpow_neg (by positivity),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg R)]
  have hRpow : (R^2)^((3:ℝ)/2) = R^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  have h2pow : (2:ℝ)^((3:ℝ)/2) = 2*Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  rw [hRpow,h2pow]

#print axioms shell_secondMoment_le_outer
#print axioms quantCurvature_rpow_scale
end DistanceVariancePolar

namespace VarianceQuantitativeConcavity

theorem power_radius_ratio {u : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d) :
    let R := (u+1)^((d:ℝ)⁻¹)
    let a := u^((d:ℝ)⁻¹)
    let t := a/R
    t^((d:ℝ))=u/(u+1) := by
  intro R a t
  unfold t R a
  rw [Real.rpow_natCast,div_pow,Real.rpow_inv_natCast_pow hu.le hd.ne',
    Real.rpow_inv_natCast_pow (by positivity : 0 ≤ u+1) hd.ne']

theorem power_radius_curvature_speed {u : ℝ} (hu : 0 < u) {d : ℕ} (hd : 0 < d) :
    let p := (d:ℝ)⁻¹
    let R := (u+1)^p
    let a := u^p
    let t := a/R
    let dl := 2*u^p*(p*u^(p-1))
    let dr := 2*(u+1)^p*(p*(u+1)^(p-1))
    (dl+dr)/2=R^2/(d:ℝ)*(1-t^((d:ℝ)))*(1+t^(2-(d:ℝ))) := by
  intro p R a t dl dr
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have ht : 0 < t := div_pos ha hR
  have hP : t^((d:ℝ))=u/(u+1) := power_radius_ratio hu hd
  have hP₂ : t^(2-(d:ℝ))=t^2/(u/(u+1)) := by
    rw [Real.rpow_sub ht,Real.rpow_two,hP]
  have hS (v : ℝ) (hv : 0 < v) : 2*v^p*(p*v^(p-1))=2*p*(v^p)^2/v := by
    rw [Real.rpow_sub hv,Real.rpow_one]
    ring
  have hl : dl=2*p*a^2/u := hS _ hu
  have hr : dr=2*p*R^2/(u+1) := hS _ (by positivity)
  rw [hl,hr,hP,hP₂]
  unfold t p
  field_simp [hR.ne',hu.ne',show u+1 ≠ 0 by positivity,show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
  ring

#print axioms power_radius_curvature_speed
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity
open Filter Set
open scoped Topology

theorem widen_curvature_margin {d m D W B Q J slope : ℝ}
    (hd : 4 ≤ d) (hm : 0 ≤ m) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hB : 0 < B) (hQ : 0 ≤ Q) (hQB : Q ≤ B)
    (hpos : 0 < m*D*W*((d-1)*(d-3)*(2*B)^(-3/2:ℝ)/(2*d*(d+2)))+2*m*J-slope^2) :
    ∃ T > B, 0 < m*D*W*((d-1)*(d-3)*(T+Q)^(-3/2:ℝ)/(2*d*(d+2)))+2*m*J-slope^2 := by
  let β := (d-1)*(d-3)/(2*d*(d+2))
  let M (T : ℝ) := m*D*W*(β*(T+Q)^(-3/2:ℝ))+2*m*J-slope^2
  have hβ : 0 ≤ β := by
    unfold β
    have h1 : 0 ≤ d-1 := by linarith
    have h3 : 0 ≤ d-3 := by linarith
    have h4 : 0 ≤ d := by linarith
    positivity
  have hB' : 0 < B+Q := by positivity
  have hle := Real.rpow_le_rpow_of_nonpos hB' (show B+Q≤2*B by linarith) (by norm_num : (-3/2:ℝ)≤0)
  have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hβ)
    (show 0 ≤ m*D*W by positivity)
  have hM : 0 < M B := by
    have he (x : ℝ) : β*x=(d-1)*(d-3)*x/(2*d*(d+2)) := by unfold β; ring
    rw [he,he] at hstep
    unfold M
    rw [he]
    linarith only [hstep,hpos]
  have hc : ContinuousAt M B := by
    have hP := Real.continuousAt_rpow_const (B+Q) (-3/2:ℝ) (Or.inl hB'.ne')
    have hP₀ : ContinuousAt (fun T : ℝ => T+Q) B := continuousAt_id.add continuousAt_const
    have hC : ContinuousAt (fun T : ℝ => (T+Q)^(-3/2:ℝ)) B :=
      ContinuousAt.comp_of_eq (f := fun T : ℝ => T+Q) hP hP₀ rfl
    exact ((continuousAt_const.mul (continuousAt_const.mul hC)).add continuousAt_const).sub continuousAt_const
  have hN : ∀ᶠ T in 𝓝[>] B, 0 < M T :=
    (hc.eventually_const_lt hM).filter_mono nhdsWithin_le_nhds
  obtain ⟨T,hMT,hTB⟩ := (hN.and self_mem_nhdsWithin).exists
  refine ⟨T,hTB,?_⟩
  unfold M β at hMT
  have he (x : ℝ) : ((d-1)*(d-3)/(2*d*(d+2)))*x=(d-1)*(d-3)*x/(2*d*(d+2)) := by ring
  rwa [he] at hMT

#print axioms widen_curvature_margin
end VarianceQuantitativeConcavity

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
open Set
open scoped Topology
noncomputable section
namespace VarianceQuantitativeConcavity

theorem zcosh_sub_sinh_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z*Real.cosh z-Real.sinh z := by
  have hd (x : ℝ) : HasDerivAt (fun t => t*Real.cosh t-Real.sinh t) (x*Real.sinh x) x := by
    have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    change HasDerivAt (fun t : ℝ => t*Real.cosh t-Real.sinh t) _ x at h
    simpa [id] using h
  have hm : MonotoneOn (fun t : ℝ => t*Real.cosh t-Real.sinh t) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x*Real.sinh x)
      (convex_Ici _) (by fun_prop) (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    positivity
  simpa using hm (by simp : (0:ℝ) ∈ Ici 0) (by exact hz : z ∈ Ici 0) hz

theorem thin_coth_bound {z : ℝ} (hz : 0 < z) :
    z*Real.cosh z/Real.sinh z ≤ 1+z^2/3 := by
  let F (x : ℝ) := (1+x^2/3)*Real.sinh x-x*Real.cosh x
  have hd (x : ℝ) : HasDerivAt F (x*(x*Real.cosh x-Real.sinh x)/3) x := by
    have h := (((((hasDerivAt_id x).pow (2:ℕ)).div_const (3:ℝ)).const_add 1).mul
      (Real.hasDerivAt_sinh x)).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x))
    have he : (2:ℝ)*x/3*Real.sinh x+(1+x^2/3)*Real.cosh x-
      (Real.cosh x+x*Real.sinh x)=x*(x*Real.cosh x-Real.sinh x)/3 := by ring
    change HasDerivAt F _ x at h
    simpa [id,he] using h
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x*(x*Real.cosh x-Real.sinh x)/3)
      (convex_Ici _) (by unfold F; fun_prop) (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    exact div_nonneg (mul_nonneg hx.le (zcosh_sub_sinh_nonneg hx.le)) (by norm_num)
  have hp := hm (by simp : (0:ℝ) ∈ Ici 0) (by exact hz.le : z ∈ Ici 0) hz.le
  apply (div_le_iff₀ (Real.sinh_pos_iff.mpr hz)).2
  have hF : 0 ≤ F z := by simpa [F] using hp
  exact sub_nonneg.mp hF

theorem zcoth_strictMono : StrictMonoOn (fun x : ℝ => x*Real.cosh x/Real.sinh x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact ((continuous_id.mul Real.continuous_cosh).continuousAt.div Real.continuous_sinh.continuousAt
       (Real.sinh_pos_iff.mpr hx).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioi,mem_Ioi] at hx
    have hp := Real.sinh_pos_iff.mpr hx
    have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).div (Real.hasDerivAt_sinh x) hp.ne'
    change HasDerivAt (fun x : ℝ => x*Real.cosh x/Real.sinh x) _ x at hd
    rw [hd.deriv]
    apply div_pos _ (sq_pos_of_pos hp)
    have h1 := Real.cosh_sq_sub_sinh_sq x
    have h2 := Real.self_lt_sinh_iff.2 (show 0 < 2*x by positivity)
    rw [Real.sinh_two_mul] at h2
    change 0 < (1*Real.cosh x+x*Real.sinh x)*Real.sinh x-(x*Real.cosh x)*Real.cosh x
    have he : x*(Real.cosh x^2-Real.sinh x^2)=x := by rw [h1,mul_one]
    nlinarith only [h2,he]

theorem sinh_ratio_strictMono {c : ℝ} (hc : 1 < c) :
    StrictMonoOn (fun x : ℝ => Real.sinh (c*x)/Real.sinh x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact (((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt).div
      Real.continuous_sinh.continuousAt (Real.sinh_pos_iff.mpr hx).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioi,mem_Ioi] at hx
    have hp := Real.sinh_pos_iff.mpr hx
    have hcpos : 0 < c := by linarith
    have hp' := Real.sinh_pos_iff.mpr (mul_pos hcpos hx)
    have hp'' : x < c*x := by nlinarith
    have hd := ((Real.hasDerivAt_sinh (c*x)).comp x ((hasDerivAt_id x).const_mul c)).div (Real.hasDerivAt_sinh x) hp.ne'
    change HasDerivAt (fun x : ℝ => Real.sinh (c*x)/Real.sinh x) _ x at hd
    rw [hd.deriv]
    apply div_pos _ (sq_pos_of_pos hp)
    have ht := zcoth_strictMono hx (mul_pos hcpos hx) hp''
    have he := (div_lt_div_iff₀ hp hp').mp ht
    have hu : 0 < x*(Real.cosh (c*x)*c*Real.sinh x-Real.sinh (c*x)*Real.cosh x) := by
      nlinarith only [he]
    simpa only [Function.comp_apply,id_eq,mul_one] using pos_of_mul_pos_right hu hx.le

#print axioms thin_coth_bound
#print axioms sinh_ratio_strictMono
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity

theorem repaired_sinh_cosh_cutoff :
    (14844/10000:ℝ) < Real.sinh (8/5)/(8/5) ∧ Real.cosh (8/5) < (2578/1000:ℝ) := by
  have hl := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 4/5 by norm_num) 8
  have hu := Real.exp_bound' (show (0:ℝ) ≤ 4/5 by norm_num) (show (4/5:ℝ) ≤ 1 by norm_num)
    (n := 8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl hu
  have hlo : (4451/2000:ℝ) < Real.exp (4/5) := by linarith
  have hup : Real.exp (4/5) < (1391/625:ℝ) := by linarith
  have he : Real.exp (8/5)=Real.exp (4/5)^2 := by
    rw [show (8/5:ℝ)=4/5+4/5 by norm_num, Real.exp_add, sq]
  have hl₂ : (49528/10000:ℝ) < Real.exp (8/5) := by
    have hh := pow_lt_pow_left₀ hlo (by norm_num : (0:ℝ) ≤ 4451/2000) (by decide : (2:ℕ) ≠ 0)
    rw [he]
    norm_num at hh
    linarith
  have hu₂ : Real.exp (8/5) < (49533/10000:ℝ) := by
    have hh := pow_lt_pow_left₀ hup (Real.exp_pos _).le (by decide : (2:ℕ) ≠ 0)
    rw [he]
    norm_num at hh
    linarith
  have hneg : Real.exp (-(8/5)) ≤ (49528/10000:ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<49528/10000)).2 hl₂.le
  rw [Real.sinh_eq,Real.cosh_eq]
  norm_num at hneg ⊢
  constructor <;> linarith only [hl₂,hu₂,hneg]

theorem repaired_sinh_small_upper {w : ℝ} (hw : 0 ≤ w) (hW : w ≤ 1/20) :
    Real.sinh w ≤ w*(1+w^2/5) := by
  have h1 : |w| ≤ 1 := by rw [abs_of_nonneg hw]; linarith
  have h2 : |-w| ≤ 1 := by simpa only [abs_neg] using h1
  have hp := (abs_le.mp (Real.exp_bound h1 (n:=5) (by decide))).2
  have hn := (abs_le.mp (Real.exp_bound h2 (n:=5) (by decide))).1
  rw [abs_of_nonneg hw] at hp
  rw [abs_neg,abs_of_nonneg hw] at hn
  norm_num [Finset.sum_range_succ,Nat.factorial] at hp hn
  have hm : w^5 ≤ w^3 := by
    have hsq : w^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-w by linarith) (show 0 ≤ 1+w by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ w^3 by positivity)]
  rw [Real.sinh_eq]
  nlinarith only [hp,hn,hm,show 0 ≤ w^3 by positivity]

#print axioms repaired_sinh_cosh_cutoff
#print axioms repaired_sinh_small_upper
end VarianceQuantitativeConcavity

namespace VarianceQuantitativeConcavity

theorem corrected_ratio_hyperbolic {t d : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ((1-t^d)*(1+t^(2-d)))/(1-t^2) =
      1+Real.sinh ((d-1)*(-Real.log t))/Real.sinh (-Real.log t) := by
  let l := -Real.log t
  have hl : 0 < l := neg_pos.mpr (Real.log_neg ht ht')
  let A := Real.exp ((d-1)*l)
  let B := Real.exp l
  have hA : 0 < A := Real.exp_pos _
  have hB : 1 < B := Real.one_lt_exp_iff.mpr hl
  have hB0 : 0 < B := by linarith
  have hB' : B^2-1 ≠ 0 := by nlinarith [mul_pos (show 0 < B-1 by linarith) (show 0 < B+1 by linarith)]
  have hBA : B*A ≠ 0 := mul_ne_zero hB0.ne' hA.ne'
  have h₁ : t^d=(B*A)⁻¹ := by
    rw [Real.rpow_def_of_pos ht]
    unfold A B
    rw [← Real.exp_add,← Real.exp_neg]
    congr 1
    unfold l
    ring
  have h₂ : t^(2-d)=A/B := by
    rw [Real.rpow_def_of_pos ht]
    unfold A B
    rw [← Real.exp_sub]
    congr 1
    unfold l
    ring
  have h₃ : t=B⁻¹ := by unfold B l; rw [Real.exp_neg,inv_inv,Real.exp_log ht]
  have h₄ : Real.sinh ((d-1)*l)=(A-A⁻¹)/2 := by simp [A,Real.sinh_eq,Real.exp_neg]
  have h₅ : Real.sinh l=(B-B⁻¹)/2 := by simp [B,Real.sinh_eq,Real.exp_neg]
  change _ = 1+Real.sinh ((d-1)*l)/Real.sinh l
  rw [h₄,h₅,h₁,h₂,h₃]
  field_simp [hA.ne',hB0.ne',hB'.symm,hBA]
  ring

theorem sinh_tangent_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sinh y-(y-x)*Real.cosh y ≤ Real.sinh x := by
  have h := (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    (C := Real.cosh y) (fun z hz => by
      rw [Real.deriv_sinh]
      apply Real.cosh_le_cosh.2
      rw [interior_Icc,mem_Ioo] at hz
      rw [abs_of_nonneg (hx.trans hz.1.le),abs_of_nonneg (hx.trans hxy)]
      exact hz.2.le)
    x ⟨le_rfl,hxy⟩ y ⟨hxy,le_rfl⟩ hxy
  linarith only [h]

theorem repaired_thick_factor_bounds {d L : ℝ} (hd : 33 ≤ d)
    (hL : (8/5:ℝ)/d ≤ L) :
    ((1+Real.sinh ((d-1)*L)/Real.sinh L)/d ≥ (1435/1000:ℝ)) ∧
      (36 ≤ d → (1+Real.sinh ((d-1)*L)/Real.sinh L)/d ≥ (1439/1000:ℝ)) := by
  let a : ℝ := 8/5
  let w : ℝ := a/d
  let k := (1+Real.sinh ((d-1)*L)/Real.sinh L)/d
  let A : ℝ := 14844/10000
  let B : ℝ := 2578/1000
  let C : ℝ := 2001/2000
  have ap : 0 < a := by norm_num [a]
  have dp : 0 < d := by linarith
  have wp : 0 < w := by unfold w; positivity
  have wsmall : w ≤ 1/20 := by
    unfold w a
    apply (div_le_iff₀ dp).mpr
    linarith
  have hl : w ≤ L := hL
  have hm := (sinh_ratio_strictMono (show 1 < d-1 by linarith)).monotoneOn
    (show w ∈ Set.Ioi (0:ℝ) from wp) (show L ∈ Set.Ioi (0:ℝ) from wp.trans_le hl) hl
  have hK : (1+Real.sinh ((d-1)*w)/Real.sinh w)/d ≤ k :=
    div_le_div_of_nonneg_right (add_le_add_right hm 1) dp.le
  have hArg : (d-1)*w=a-w := by
    unfold w
    field_simp
  have hN : a*A-w*B ≤ Real.sinh (a-w) := by
    have h₁ := mul_lt_mul_of_pos_left repaired_sinh_cosh_cutoff.1 ap
    have h₂ := mul_lt_mul_of_pos_left repaired_sinh_cosh_cutoff.2 wp
    have he : a*(Real.sinh a/a)=Real.sinh a := by field_simp
    change a*A < a*(Real.sinh a/a) at h₁
    change w*Real.cosh a < w*B at h₂
    rw [he] at h₁
    have hder := sinh_tangent_lower (show 0 ≤ a-w by unfold a; linarith) (show a-w≤a by linarith)
    linarith only [h₁,h₂,hder]
  have hD : Real.sinh w ≤ w*C := by
    refine (repaired_sinh_small_upper wp.le wsmall).trans ?_
    have hsq := pow_le_pow_left₀ wp.le wsmall 2
    apply mul_le_mul_of_nonneg_left _ wp.le
    norm_num [C] at hsq ⊢
    linarith
  have hNp : 0 ≤ a*A-w*B := by
    have he := mul_le_mul_of_nonneg_right wsmall (by norm_num [B] : 0 ≤ B)
    norm_num [a,A,B] at he ⊢
    linarith
  have hFrac : (a*A-w*B)/(w*C) ≤ Real.sinh ((d-1)*w)/Real.sinh w := by
    rw [hArg]
    exact (div_le_div_of_nonneg_left hNp (Real.sinh_pos_iff.mpr wp) hD).trans
      (div_le_div_of_nonneg_right hN (Real.sinh_pos_iff.mpr wp).le)
  have hAlgebra : (1+(a*A-w*B)/(w*C))/d=A/C+(1-B/C)/d := by
    unfold w C
    field_simp
    ring
  have hR := (div_le_div_of_nonneg_right (add_le_add_right hFrac 1) dp.le).trans hK
  rw [hAlgebra] at hR
  have comp (n : ℝ) (hn : 0 < n) (hnd : n ≤ d) :
      A/C+(1-B/C)/n ≤ A/C+(1-B/C)/d := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ B/C-1 by norm_num [B,C]) hn hnd
    have he1 : (B/C-1)/d = -((1-B/C)/d) := by ring
    have he2 : (B/C-1)/n = -((1-B/C)/n) := by ring
    linarith only [h,he1,he2]
  exact ⟨(show (1435/1000:ℝ) ≤ A/C+(1-B/C)/33 by norm_num [A,B,C]).trans ((comp 33 (by norm_num) hd).trans hR),
    fun h => (show (1439/1000:ℝ) ≤ A/C+(1-B/C)/36 by norm_num [A,B,C]).trans
      ((comp 36 (by norm_num) h).trans hR)⟩

#print axioms corrected_ratio_hyperbolic
#print axioms repaired_thick_factor_bounds
end VarianceQuantitativeConcavity
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace VarianceQuantitativeConcavity

theorem sqrt_affine_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.sqrt x ≤ Real.sqrt y+(x-y)/(2*Real.sqrt y) := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h := sq_nonneg (Real.sqrt x-Real.sqrt y)
  have hh : Real.sqrt x-Real.sqrt y ≤ (x-y)/(2*Real.sqrt y) := by
    apply (le_div_iff₀ (by positivity : 0<2*Real.sqrt y)).mpr
    nlinarith only [h,Real.sq_sqrt hx,Real.sq_sqrt hy.le]
  linarith only [hh]

/-- Sharper angular gap is bounded by an affine function of X=2−2cos,
whose centered term integrates to zero. No covariance or pointwise
derivative is needed in this form. -/
theorem sharper_angular_affine {x τ : ℝ} (hx : 0 ≤ x) (hX : x ≤ 4)
    (ht : 0 < τ) (hT : τ ≤ 1) :
    let k := Real.sqrt (2+2*τ)+Real.sqrt 2
    let b := (1-τ)/(2*Real.sqrt (2+2*τ))+1/(2*Real.sqrt 2)
    τ*((4-x)/k-2*(b*(x-2))/k^2) ≤
      Real.sqrt ((1-τ)*x+4*τ)-Real.sqrt x := by
  intro k b
  let c := Real.sqrt ((1-τ)*x+4*τ)+Real.sqrt x
  have h1 : 0 ≤ (1-τ)*x+4*τ := by positivity
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 < k := by unfold k; positivity
  have hmono : (x-2)*(c-k) ≥ 0 := by
    rcases le_total 2 x with h | h
    · apply mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr _)
      unfold c k
      exact add_le_add (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr h)]))
        (Real.sqrt_le_sqrt h)
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr _)
      unfold c k
      exact add_le_add (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr h)]))
        (Real.sqrt_le_sqrt h)
  have hat : c-k ≤ b*(x-2) := by
    have ha := sqrt_affine_upper h1 (show 0 < 2+2*τ by positivity)
    have hb := sqrt_affine_upper hx (show 0 < (2:ℝ) by norm_num)
    have he : ((1-τ)*x+4*τ-(2+2*τ))/(2*Real.sqrt (2+2*τ))+
        (x-2)/(2*Real.sqrt 2)=b*(x-2) := by unfold b; ring
    unfold c k
    linarith only [ha,hb,he]
  have hrat := sharper_gap_pointwise_aux hX hc hk hmono
  have hle : (4-x)/k-2*(b*(x-2))/k^2 ≤ (4-x)/k-2*(c-k)/k^2 := by
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hat (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg k)
    linarith
  have hdiff : τ*((4-x)/c) = Real.sqrt ((1-τ)*x+4*τ)-Real.sqrt x := by
    have he : τ*((4-x)/c) = (τ*(4-x))/c := by ring
    rw [he]
    apply (div_eq_iff hc.ne').mpr
    unfold c
    nlinarith only [Real.sq_sqrt h1,Real.sq_sqrt hx]
  exact (mul_le_mul_of_nonneg_left (hle.trans hrat) ht.le).trans_eq hdiff

#print axioms sqrt_affine_upper
#print axioms sharper_angular_affine
end VarianceQuantitativeConcavity
namespace VarianceQuantitativeConcavity
open VarianceCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem mixed_unit_sphere_gap_sharp (μ : Measure E) [IsProbabilityMeasure μ]
    (he : ∀ᵐ x ∂μ, ‖x‖=1) (hcenter : (∫ x : E, x ∂μ)=0)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : 0 < r+s) (hneq : r ≠ s) :
    2*(∫ p : E×E, ‖r • p.1-s • p.2‖ ∂μ.prod μ)-(r+s)*innerSpaceMean μ μ ≥
      (r-s)^2/(r+s) * (2/(Real.sqrt (2+2*((r-s)^2/(r+s)^2))+Real.sqrt 2)) := by
  let v := r+s
  let θ := (r-s)^2/v^2
  let n (p : E×E) := ‖p.1-p.2‖
  let D (p : E×E) := ‖r•p.1-s•p.2‖
  let m := innerSpaceMean μ μ
  have h1 : Integrable (fun x : E => ‖x‖) μ :=
    (integrable_const (1:ℝ)).congr (he.mono (fun x hx => hx.symm))
  have h2 : Integrable (fun x : E => ‖x‖^2) μ :=
    (integrable_const (1:ℝ)).congr (he.mono fun x hx => by simp [hx])
  have hFst : Measure.QuasiMeasurePreserving (Prod.fst : E×E → E) (μ.prod μ) μ := Measure.quasiMeasurePreserving_fst
  have hSnd : Measure.QuasiMeasurePreserving (Prod.snd : E×E → E) (μ.prod μ) μ := Measure.quasiMeasurePreserving_snd
  have hboth : ∀ᵐ p ∂μ.prod μ, ‖p.1‖=1 ∧ ‖p.2‖=1 :=
    (hFst.tendsto_ae.eventually he).and (hSnd.tendsto_ae.eventually he)
  have hnB : ∀ᵐ p ∂μ.prod μ, n p ≤ 2 := hboth.mono (fun p hp => by
    exact (norm_sub_le _ _).trans (by rw [hp.1,hp.2]; norm_num))
  have hn : Integrable n (μ.prod μ) := by
    apply (integrable_const (2:ℝ)).mono' (by unfold n; fun_prop)
    filter_upwards [hnB] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hp
  have hn2 : Integrable (fun p => (n p)^2) (μ.prod μ) := by
    apply (integrable_const (4:ℝ)).mono' (by unfold n; fun_prop)
    filter_upwards [hnB] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [show 0 ≤ n p by unfold n; positivity]
  have hD : Integrable D (μ.prod μ) := by
    apply (integrable_const (r+s)).mono' (by unfold D; fun_prop)
    filter_upwards [hboth] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,norm_smul,hp.1,hp.2,
      Real.norm_of_nonneg hr,Real.norm_of_nonneg hs,mul_one,mul_one])

  let k := Real.sqrt (2+2*θ)+Real.sqrt 2
  let b := (1-θ)/(2*Real.sqrt (2+2*θ))+1/(2*Real.sqrt 2)
  let A (X : ℝ) := v*θ*((4-X)/k-2*(b*(X-2))/k^2)
  have hθ : 0 < θ := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)) (sq_pos_of_pos hv)
  have hONE : θ ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hv)).mpr
    nlinarith [mul_nonneg hr hs]
  have hvθ : v^2*θ=(r-s)^2 := by unfold θ; field_simp [show v ≠ 0 from hv.ne']
  have hvθ' : v^2*(1-θ)=4*r*s := by unfold v at *; nlinarith only [hvθ]
  have hpt : ∀ᵐ p ∂μ.prod μ, A ((n p)^2) ≤ 2*D p-v*n p := by
    filter_upwards [hboth,hnB] with p hp hpB
    have hn₀ : 0 ≤ n p := norm_nonneg _
    have hn₄ : n p^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hpB) (by linarith : 0≤2+n p)]
    have h := sharper_angular_affine (sq_nonneg (n p)) hn₄ hθ hONE
    have hX : 0 ≤ (1-θ)*n p^2+4*θ := by positivity
    have hd₀ : 0 ≤ D p := norm_nonneg _
    have he : 2*D p = v*Real.sqrt ((1-θ)*n p^2+4*θ) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow,Real.sq_sqrt hX]
      have hQ : D p^2 = r*s*n p^2+(r-s)^2 := by
        unfold D n
        simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs,
          hp.1,hp.2,mul_one,one_pow,real_inner_smul_left,real_inner_smul_right]
        ring
      rw [hQ]
      linear_combination -n p^2*hvθ'-4*hvθ
    have h' := mul_le_mul_of_nonneg_left h hv.le
    change v*(θ*((4-n p^2)/k-2*(b*(n p^2-2))/k^2)) ≤
      v*(Real.sqrt ((1-θ)*n p^2+4*θ)-Real.sqrt (n p^2)) at h'
    rw [Real.sqrt_sq hn₀,mul_sub v,←he] at h'
    simpa only [A,mul_assoc] using h'
  have hq : (∫ y : E, ‖y‖^2 ∂μ) = 1 := by
    have hAE : (fun y : E => ‖y‖^2) =ᵐ[μ] (fun _ => 1: E→ℝ) := he.mono (by
      intro y hy; simp [hy])
    rw [integral_congr_ae hAE,integral_const]
    simp
  have hN : (∫ p, n p^2 ∂μ.prod μ)=2 := by
    change (∫ p : E×E, ‖p.1-p.2‖^2 ∂μ.prod μ)=2
    rw [centered_pair_square μ h1 h2 hcenter,hq,mul_one]
  have H1 : Integrable (fun p => 4-n p^2) (μ.prod μ) := (integrable_const _).sub hn2
  have H2 : Integrable (fun p => n p^2-2) (μ.prod μ) := hn2.sub (integrable_const _)
  have hI : Integrable (fun p => A (n p^2)) (μ.prod μ) :=
    (((H1.div_const k).sub (((H2.const_mul b).const_mul 2).div_const (k^2))).const_mul (v*θ))
  have h := integral_mono_ae hI ((hD.const_mul 2).sub (hn.const_mul v)) hpt
  have hIeq : (∫ p, A (n p^2) ∂μ.prod μ)=v*θ*(2/k) := by
    unfold A
    rw [integral_const_mul,integral_sub (H1.div_const k) (((H2.const_mul b).const_mul 2).div_const (k^2)),
      integral_div,integral_div,integral_const_mul,integral_const_mul,
      integral_sub (integrable_const _) hn2,integral_sub hn2 (integrable_const _),hN]
    norm_num [Measure.real]
  rw [hIeq] at h
  change v*θ*(2/k) ≤ ∫ p, 2*D p-v*n p ∂μ.prod μ at h
  rw [integral_sub (hD.const_mul 2) (hn.const_mul v),integral_const_mul,integral_const_mul] at h
  have hθv : v*θ=(r-s)^2/v := by unfold θ; field_simp
  rwa [hθv] at h

#print axioms mixed_unit_sphere_gap_sharp
end VarianceQuantitativeConcavity


namespace DistanceVariancePolar
open VarianceCut VarianceQuantitativeConcavity
open scoped Interval
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem angularVolumeKernel_ambient (s t : ℝ) :
    angularVolumeKernel E s t =
      ∫ p : E×E, ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • p.1-
        t^((Module.finrank ℝ E : ℝ)⁻¹) • p.2‖ ∂(sphereAmbientLaw E).prod (sphereAmbientLaw E) := by
  let _ := sphereLaw_probability E
  let f : E×E → ℝ := fun p => ‖s^((Module.finrank ℝ E : ℝ)⁻¹) • p.1-
      t^((Module.finrank ℝ E : ℝ)⁻¹) • p.2‖
  have hf : Continuous f := by unfold f; fun_prop
  rw [sphereAmbientLaw, Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    integral_map (measurable_subtype_coe.prodMap measurable_subtype_coe).aemeasurable hf.aestronglyMeasurable]
  exact (integral_prod _ angularVolumeKernel_integrable).symm


theorem angularVolumeKernel_diagonal_ambient {s : ℝ} (hs : 0 ≤ s) :
    angularVolumeKernel E s s = s^((Module.finrank ℝ E : ℝ)⁻¹) *
      innerSpaceMean (sphereAmbientLaw E) (sphereAmbientLaw E) := by
  rw [angularVolumeKernel_ambient]
  simp_rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs _), integral_const_mul]
  rfl


theorem angularVolumeKernel_flux_gap_sharp {u : ℝ} (hu : 0 ≤ u) :
    let R := (u+1)^((Module.finrank ℝ E : ℝ)⁻¹)
    let a := u^((Module.finrank ℝ E : ℝ)⁻¹)
    angularVolumeKernel E (u+1) u + angularVolumeKernel E u (u+1)
      -angularVolumeKernel E (u+1) (u+1)-angularVolumeKernel E u u ≥
        (R-a)^2/(R+a) * (2/(Real.sqrt (2+2*((R-a)^2/(R+a)^2))+Real.sqrt 2)) := by
  intro R a
  let _ := sphereAmbientLaw_probability E
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hR : 0 < R := by unfold R; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hRa : a < R := Real.rpow_lt_rpow hu (by linarith) (inv_pos.mpr (by exact_mod_cast hd))
  have h := mixed_unit_sphere_gap_sharp (sphereAmbientLaw E) (sphereAmbientLaw_ae_unit E)
    (sphereAmbientLaw_centered E) (r := R) (s := a) hR.le ha (by positivity) hRa.ne'
  rw [angularVolumeKernel_symmetric (E:=E) u (u+1),
    angularVolumeKernel_diagonal_ambient E (by positivity : 0 ≤ u+1),
    angularVolumeKernel_diagonal_ambient E hu, angularVolumeKernel_ambient]
  unfold R a at *
  linarith only [h]

#print axioms angularVolumeKernel_flux_gap_sharp
end DistanceVariancePolar

namespace DistanceVariancePolar
open VarianceCut VarianceQuantitativeConcavity
open scoped Interval Topology
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Thick stationary shell is a strict local minimum, conditional only on
the independently checked genuine unit-ball mean comparison.  This uses
the corrected scale factor, not the obsolete scalar inequality. -/
theorem thick_stationary_shell_strict_local {u : ℝ} (hu : 0 < u)
    (hd : 33 ≤ Module.finrank ℝ E) (hz : deriv (scalarShellVar E) u=0)
    (hmean :
      Steinerberger28.gammaMean (Module.finrank ℝ E) ≤
        scalarShellMean E u / ((u+1)^((Module.finrank ℝ E : ℝ)⁻¹)))
    (hthick :
      4/5 < (Module.finrank ℝ E : ℝ)*
        (-Real.log (u^((Module.finrank ℝ E : ℝ)⁻¹)/((u+1)^((Module.finrank ℝ E : ℝ)⁻¹))))/2) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, scalarShellVar E u < scalarShellVar E (u+h) := by
  let n := Module.finrank ℝ E
  let d : ℝ := n
  let p := d⁻¹
  let R := (u+1)^p
  let a := u^p
  let t := a/R
  let B := R^2
  let D := R^2-a^2
  let δ := (R-a)/(R+a)
  let dl := 2*u^p*(p*u^(p-1))
  let dr := 2*(u+1)^p*(p*(u+1)^(p-1))
  let W := (dl+dr)/2
  let C₀ := (d-1)*(d-3)*(2*B)^(-3/2:ℝ)/(2*d*(d+2))
  let K (p : ℝ×ℝ) := angularVolumeKernel E p.1 p.2
  let m := scalarShellMean E u
  let j := K (u+1,u)+K (u,u+1)-K (u+1,u+1)-K (u,u)
  let slope := 2*(windowPotential K u (u+1)-windowPotential K u u)
  let Q := ∫ x : E, ‖x‖^2 ∂volumeShellMeasure E u (u+1)
  let F := (1-t^d)*(1+t^(2-d))/(1-t^2)
  let f := (d-1)*(d-3)/(4*Real.sqrt 2*d^2*(d+2))*F
  let G := Real.sqrt 2/8*(1+δ)^2
  have d33 : (33:ℝ) ≤ d := by unfold d n; exact_mod_cast hd
  have dp : 0 < d := by linarith
  have pp : 0 < p := inv_pos.mpr dp
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have haR : a<R := Real.rpow_lt_rpow hu.le (by linarith) pp
  have hB : 0 < B := sq_pos_of_pos hR
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_left₀ haR ha.le (by decide : (2:ℕ)≠0))
  have ht : 0 < t := div_pos ha hR
  have ht' : t<1 := (div_lt_one hR).mpr haR
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr haR.le) (by positivity)
  have hΓ : Steinerberger28.gammaMean n ≤ m/R := hmean
  have hm : 0 < m := by
    have h := ((by norm_num : (0:ℝ) < 13675/10000).trans_le ((gammaMean_33 n hd).le.trans hΓ))
    simpa using (lt_div_iff₀ hR).mp h
  have hth : 4/5 < d*(-Real.log t)/2 := hthick
  have hL : (8/5:ℝ)/d ≤ -Real.log t := by apply (div_le_iff₀ dp).mpr; linarith
  have hF := repaired_thick_factor_bounds d33 hL
  have hF' : F=1+Real.sinh ((d-1)*(-Real.log t))/Real.sinh (-Real.log t) :=
    corrected_ratio_hyperbolic ht ht'
  have hpadded : 1 < (m/R)^3*(f+G) := by
    have hsm (hh : n ≤ 35) : (1435/1000:ℝ) ≤ F/d ∧ 1/50 ≤ δ := by
      constructor
      · rw [hF']; exact hF.1
      · have eδ : δ=(1-t)/(1+t) := by unfold δ t; field_simp
        rw [eδ]
        exact relative_gap_lower_thick_critical ht ht' dp (by unfold d; exact_mod_cast hh) hth
    have hlg (hh : 36 ≤ n) : (1439/1000:ℝ) ≤ F/d := by
      rw [hF']; exact hF.2 (by unfold d; exact_mod_cast hh)
    have hh := repaired_thick_margin n hd hΓ hδ hsm hlg
    have he : F/d*((1-1/d)*(1-5/(d+2)))/(4*Real.sqrt 2) = f := by
      unfold f
      field_simp [dp.ne',show d+2≠0 by linarith,show Real.sqrt 2 ≠ 0 by positivity]
      ring
    change 1 < (m/R)^3*(F/d*((1-1/d)*(1-5/(d+2)))/(4*Real.sqrt 2)+G) at hh
    rwa [he] at hh
  have hW : W=R^2/d*(1-t^d)*(1+t^(2-d)) := power_radius_curvature_speed hu (by omega)
  have hCp : C₀*R^3=(d-1)*(d-3)/(4*Real.sqrt 2*d*(d+2)) := by
    unfold C₀ B
    rw [quantCurvature_rpow_scale hR]
    field_simp [dp.ne',hR.ne',show Real.sqrt 2 ≠ 0 by positivity,show d+2 ≠ 0 by linarith]
    ring
  have hCF : C₀*W*R^3=D*f := repaired_curvature_normalization hR dp ha.le haR hW hCp
  have hJ : G*D^2 ≤ 2*j*R^3 := repaired_gap_scale_lower ha.le haR (angularVolumeKernel_flux_gap_sharp E hu.le)
  have hPos := repaired_local_margin_convert hm hR hD hCF hJ hpadded
  have hstation : m*slope=D := by
    rw [(scalarShellVar_hasDerivAt E u).deriv] at hz
    change 2*D-4*m*(windowPotential K u (u+1)-windowPotential K u u)=0 at hz
    unfold slope
    linarith only [hz]
  have hslope : slope^2=D^2/m^2 := by
    have he : slope^2*m^2=(m*slope)^2 := by ring
    apply (eq_div_iff (pow_ne_zero _ hm.ne')).mpr
    rw [he,hstation]
  have hPos' : 0 < m*D*W*C₀+2*m*j-slope^2 := by rw [hslope]; nlinarith only [hPos]
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hQB : Q ≤ B := shell_secondMoment_le_outer E hu.le
  have hW₀ : 0 ≤ W := by unfold W dl dr; positivity
  obtain ⟨T,hT,hmargin⟩ := widen_curvature_margin ((by linarith : (4:ℝ) ≤ 33).trans d33)
    hm.le hD.le hW₀ hB hQ hQB hPos'
  apply shell_strict_of_curvature_margin E hu (by omega) hT hz
  let α := (d-1)*(d-3)*(T+Q)^(-3/2:ℝ)/(8*d*(d+2))
  change 0 < 2*m*α*(dr+dl)*D+2*m*j-slope^2
  have he : 2*m*α*(dr+dl)*D =
    m*D*W*((d-1)*(d-3)*(T+Q)^(-3/2:ℝ)/(2*d*(d+2))) := by
    unfold W α
    field_simp [dp.ne',show d+2≠0 by linarith]
    ring
  rwa [he]

#print axioms thick_stationary_shell_strict_local
end DistanceVariancePolar
