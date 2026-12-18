import Mathlib

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal

namespace VarianceRadialCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem squared_radius_second_direction (φ : ℝ → ℝ) (hφ : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ 2 φ s)
    (x v : E) :
    iteratedFDeriv ℝ 2 (fun z : E => φ (‖z‖^2)) x ![v,v] =
      iteratedDeriv 2 φ (‖x‖^2) * (2 * ⟪x,v⟫)^2 +
        deriv φ (‖x‖^2) * (2 * ‖v‖^2) := by
  let f (z : E) := φ (‖z‖^2)
  let F (z : E) := f (z+x)
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight v
  let q (t : ℝ) := ‖x‖^2 + 2*t*⟪x,v⟫ + t^2*‖v‖^2
  have hf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun z =>
    (hφ _ (sq_nonneg ‖z‖)).comp z (contDiff_norm_sq ℝ).contDiffAt
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.add contDiff_const)
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have hEq : φ ∘ q = F ∘ L := by
    funext t
    change φ (q t) = φ (‖L t+x‖^2)
    congr 1
    rw [add_comm (L t) x, norm_add_sq_real]
    simp [L, q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hline : iteratedDeriv 2 (φ ∘ q) 0 = iteratedFDeriv ℝ 2 f x ![v,v] := by
    rw [hEq, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hF 0 le_rfl]
    simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ 2 (fun z : E => f (z+x)) 0 (fun _ => L 1) = _
    rw [iteratedFDeriv_comp_add_right 2 x 0, zero_add]
    have he : (fun _ : Fin 2 => L 1) = ![v,v] := by
      ext i
      fin_cases i <;> simp [L]
    rw [he]
  have hqDer (t : ℝ) : HasDerivAt q (2*⟪x,v⟫ + 2*t*‖v‖^2) t := by
    unfold q
    convert ((hasDerivAt_const t (‖x‖^2)).add
      (((hasDerivAt_id t).const_mul 2).mul_const ⟪x,v⟫)).add
      (((hasDerivAt_id t).pow 2).mul_const (‖v‖^2)) using 1
    all_goals first | rfl | (simp only [id_eq]; ring)
  have h'q : deriv q = fun t => 2*⟪x,v⟫ + 2*t*‖v‖^2 :=
    funext fun t => (hqDer t).deriv
  have h''q : iteratedDeriv 2 q 0 = 2*‖v‖^2 := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, h'q]
    rw [deriv_const_add, deriv_mul_const_field, deriv_const_mul_id]
  rw [← hline, iteratedDeriv_comp_two (hφ _ (by simp [q])) hq.contDiffAt, h'q, h''q]
  simp [q]

theorem laplacian_squared_radius (φ : ℝ → ℝ) (hφ : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ 2 φ s) (x : E) :
    (Δ (fun z : E => φ (‖z‖^2))) x =
      4 * ‖x‖^2 * iteratedDeriv 2 φ (‖x‖^2) +
        2 * (Module.finrank ℝ E : ℝ) * deriv φ (‖x‖^2) := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i, iteratedFDeriv ℝ 2 (fun z : E => φ (‖z‖^2)) x ![b i,b i]) = _
  simp_rw [squared_radius_second_direction φ hφ, b.orthonormal.norm_eq_one]
  calc
    _ = ∑ i, ((4 * iteratedDeriv 2 φ (‖x‖^2)) * ⟪x, b i⟫^2 +
        2 * deriv φ (‖x‖^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left x]
      simp
      ring


section Scalar
open Set

noncomputable def radialOp (d : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  4*s*deriv (deriv f) s + 2*d*deriv f s

theorem rpow_sub_one_mul_of_pos (s k : ℝ) (hs : 0 < s) :
    s^(k-1)*s = s^k := by
  calc
    _ = s^(k-1)*s^(1:ℝ) := by rw [Real.rpow_one]
    _ = s^(k-1+1) := (Real.rpow_add hs _ _).symm
    _ = _ := by congr 1; ring

theorem scalar_nonpos_of_weighted_deriv {T k : ℝ} (hk : 0 < k) (f : ℝ → ℝ)
    (hC : ContinuousOn f (Icc 0 T))
    (hW : ∀ s : ℝ, 0 < s → s < T →
      ∃ m ≤ 0, HasDerivAt (fun t => t^k * f t) m s) :
    ∀ s : ℝ, 0 < s → s ≤ T → f s ≤ 0 := by
  let w (t : ℝ) := t^k*f t
  have hwC : ContinuousOn w (Icc 0 T) := (Real.continuous_rpow_const hk.le).continuousOn.mul hC
  have hwA : AntitoneOn w (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hwC
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨m,_,hm⟩ := hW s hs.1 hs.2
      exact hm.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨m,hm₁,hm₂⟩ := hW s hs.1 hs.2
      rwa [hm₂.deriv]
  intro s hs hsT
  have h := hwA ⟨le_rfl, hs.le.trans hsT⟩ ⟨hs.le,hsT⟩ hs.le
  change s^k*f s ≤ (0:ℝ)^k*f 0 at h
  rw [Real.zero_rpow hk.ne', zero_mul] at h
  by_contra! hpos
  exact (not_le_of_gt (mul_pos (Real.rpow_pos_of_pos hs _) hpos)) h

theorem deriv_nonpos_of_radialOp {d T : ℝ} (hd : 0 < d) (f : ℝ → ℝ)
    (hc : ContinuousOn (deriv f) (Icc 0 T))
    (hD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (deriv f) s)
    (hop : ∀ s : ℝ, 0 < s → s < T → radialOp d f s ≤ 0) :
    ∀ s : ℝ, 0 < s → s ≤ T → deriv f s ≤ 0 := by
  apply scalar_nonpos_of_weighted_deriv (k := d/2) (by positivity) (deriv f) hc
  intro s hs hsT
  let k := d/2
  let a := s^(k-1)/4
  have hp : HasDerivAt (fun t : ℝ => t^k) (k*s^(k-1)) s := by
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id s).rpow_const (p := k) (Or.inl (show s ≠ 0 from hs.ne')))
  refine ⟨a*radialOp d f s, mul_nonpos_of_nonneg_of_nonpos (by
    unfold a; positivity) (hop s hs hsT), ?_⟩
  have hCoeff : a * radialOp d f s = k*s^(k-1)*deriv f s + s^k * deriv (deriv f) s := by
    have hs' := rpow_sub_one_mul_of_pos s k hs
    unfold a radialOp
    rw [← hs']
    unfold k
    ring
  rw [hCoeff]
  exact hp.mul (hD s hs hsT).hasDerivAt

theorem concave_of_twice_radialOp_nonpos {d T : ℝ} (hd : 0 < d) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 T))
    (hD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ f s)
    (hcD : ContinuousOn (deriv f) (Icc 0 T))
    (hDD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (deriv f) s)
    (hgC : ContinuousOn (radialOp d f) (Icc 0 T))
    (hgD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (radialOp d f) s)
    (hgCD : ContinuousOn (deriv (radialOp d f)) (Icc 0 T))
    (hgDD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (deriv (radialOp d f)) s)
    (hneg : ∀ s : ℝ, 0 < s → s < T → radialOp d (radialOp d f) s ≤ 0) :
    ConcaveOn ℝ (Icc 0 T) f := by
  let k := d/2
  let g := radialOp d f
  let H (s : ℝ) := g s - 2*d*deriv f s
  have hH (s : ℝ) : H s = 4*s*deriv (deriv f) s := by
    unfold H g radialOp
    ring
  have hgneg := deriv_nonpos_of_radialOp hd g hgCD hgDD hneg
  have hHn : ∀ s : ℝ, 0 < s → s ≤ T → H s ≤ 0 := by
    apply scalar_nonpos_of_weighted_deriv (k := k) (by unfold k; positivity)
      H (hgC.sub (continuousOn_const.mul hcD))
    intro s hs hsT
    have hp : HasDerivAt (fun t : ℝ => t^k) (k*s^(k-1)) s := by
      simpa only [one_mul, id_eq] using
        ((hasDerivAt_id s).rpow_const (p := k) (Or.inl (show s ≠ 0 from hs.ne')))
    have hH' := (hgD s hs hsT).hasDerivAt.sub ((hDD s hs hsT).hasDerivAt.const_mul (2*d))
    refine ⟨s^k*deriv g s, mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg hs.le _) (hgneg s hs hsT.le), ?_⟩
    have hCoeff : s^k*deriv g s =
        k*s^(k-1)*H s + s^k*(deriv g s - 2*d*deriv (deriv f) s) := by
      rw [hH, ← rpow_sub_one_mul_of_pos s k hs]
      unfold k
      ring
    rw [hCoeff]
    exact hp.mul hH'
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) hc
  · intro s hs
    rw [interior_Icc] at hs
    exact (hD s hs.1 hs.2).differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (hDD s hs.1 hs.2).differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hn := hHn s hs.1 hs.2.le
    rw [hH] at hn
    change deriv (deriv f) s ≤ 0
    by_contra! hh
    exact not_lt_of_ge hn (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hs.1) hh)

end Scalar


section SmoothKernel

open scoped Topology
open Set Filter

noncomputable def radialPower (ε p : ℝ) (x : E) : ℝ :=
  (‖x‖^2 + ε)^p

theorem shifted_power_deriv (ε p s : ℝ) (hs : 0 < s+ε) :
    HasDerivAt (fun t : ℝ => (t+ε)^p) (p*(s+ε)^(p-1)) s := by
  simpa only [id_eq, one_mul] using
    (((hasDerivAt_id s).add_const ε).rpow_const (p := p) (Or.inl (show s+ε ≠ 0 from hs.ne')))

theorem shifted_power_second (ε p s : ℝ) (hs : 0 < s+ε) :
    iteratedDeriv 2 (fun t : ℝ => (t+ε)^p) s = p*(p-1)*(s+ε)^(p-2) := by
  rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  have hEq : deriv (fun t : ℝ => (t+ε)^p) =ᶠ[𝓝 s] fun t => p*(t+ε)^(p-1) := by
    filter_upwards [Ioi_mem_nhds (show -ε < s by linarith)] with t ht
    exact (shifted_power_deriv ε p t (by linarith [mem_Ioi.mp ht])).deriv
  have h' := (shifted_power_deriv ε (p-1) s hs).const_mul p
  rw [show p-1-1 = p-2 by ring] at h'
  rw [← mul_assoc] at h'
  exact (h'.congr_of_eventuallyEq hEq).deriv

omit [FiniteDimensional ℝ E] in
theorem radialPower_smooth (ε p : ℝ) (he : 0 < ε) : ContDiff ℝ 2 (radialPower (E := E) ε p) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  exact (contDiff_norm_sq ℝ |>.contDiffAt.add contDiffAt_const).rpow_const_of_ne
    (by positivity)

theorem laplacian_radialPower (ε p : ℝ) (he : 0 < ε) :
    Δ (radialPower (E := E) ε p) =
      (2*p*((Module.finrank ℝ E : ℝ)+2*p-2)) • radialPower ε (p-1) -
        (4*p*(p-1)*ε) • radialPower ε (p-2) := by
  funext x
  let s := ‖x‖^2
  have hs : 0 < s+ε := by unfold s; positivity
  change (Δ (fun y : E => (‖y‖^2 + ε)^p)) x =
      (2*p*((Module.finrank ℝ E : ℝ)+2*p-2))*(s+ε)^(p-1) -
        (4*p*(p-1)*ε)*(s+ε)^(p-2)
  rw [laplacian_squared_radius (fun t : ℝ => (t+ε)^p) (by
    intro t ht
    exact (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (by positivity))]
  change 4*s*iteratedDeriv 2 (fun t : ℝ => (t+ε)^p) s +
    2*(Module.finrank ℝ E : ℝ)*deriv (fun t : ℝ => (t+ε)^p) s = _
  rw [shifted_power_second ε p s hs, (shifted_power_deriv ε p s hs).deriv]
  have hpow : (s+ε)^(p-2)*(s+ε) = (s+ε)^(p-1) := by
    convert rpow_sub_one_mul_of_pos (s+ε) (p-1) hs using 2
    ring
  rw [← hpow]
  ring

theorem laplacian_regularized_norm (ε : ℝ) (he : 0 < ε) :
    Δ (radialPower (E := E) ε (1/2)) =
      ((Module.finrank ℝ E : ℝ)-1) • radialPower ε (-1/2) + ε • radialPower ε (-3/2) := by
  rw [laplacian_radialPower _ _ he]
  norm_num
  -- All remaining differences are ring identities in the two scalar coefficients.
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  all_goals try ring

theorem laplacian_squared_regularized_norm_exact (ε : ℝ) (he : 0 < ε) (x : E) :
    (Δ (Δ (radialPower (E := E) ε (1/2)))) x =
      -((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
        (‖x‖^2+ε)^(-3/2:ℝ) -
      6*((Module.finrank ℝ E : ℝ)-3)*ε * (‖x‖^2+ε)^(-5/2:ℝ) -
      15*ε^2*(‖x‖^2+ε)^(-7/2:ℝ) := by
  rw [laplacian_regularized_norm ε he]
  let a := (Module.finrank ℝ E : ℝ)-1
  let U := radialPower (E := E) ε (-1/2)
  let W := radialPower (E := E) ε (-3/2)
  have hu : ContDiffAt ℝ 2 U x := (radialPower_smooth ε (-1/2) he).contDiffAt
  have hw : ContDiffAt ℝ 2 W x := (radialPower_smooth ε (-3/2) he).contDiffAt
  have h₁ : ContDiffAt ℝ 2 (a • U) x := hu.const_smul a
  have h₂ : ContDiffAt ℝ 2 (ε • W) x := hw.const_smul ε
  change Δ (a • U + ε • W) x = _
  rw [h₁.laplacian_add h₂, InnerProductSpace.laplacian_smul a hu,
    InnerProductSpace.laplacian_smul ε hw]
  unfold U W a
  rw [laplacian_radialPower _ _ he, laplacian_radialPower _ _ he]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, radialPower]
  norm_num
  ring

theorem laplacian_squared_regularized_norm_nonpos (ε : ℝ) (he : 0 < ε)
    (hd : 3 ≤ Module.finrank ℝ E) (x : E) :
    (Δ (Δ (radialPower (E := E) ε (1/2)))) x ≤ 0 := by
  rw [laplacian_squared_regularized_norm_exact ε he x]
  have hd' : (3:ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have h₀ : 0 ≤ ((Module.finrank ℝ E : ℝ)-1) := by linarith
  have h₁ : 0 ≤ ((Module.finrank ℝ E : ℝ)-3) := by linarith
  have hp (q : ℝ) : 0 ≤ (‖x‖^2 + ε)^q := Real.rpow_nonneg (by positivity) _
  nlinarith only [mul_nonneg (mul_nonneg h₀ h₁) (hp (-3/2)),
    mul_nonneg (mul_nonneg h₁ he.le) (hp (-5/2)),
    mul_nonneg (sq_nonneg ε) (hp (-7/2))]


theorem laplacian_squared_regularized_norm_uniform_negative (ε : ℝ) (he : 0 < ε)
    (he₁ : ε ≤ 1) (hd : 4 ≤ Module.finrank ℝ E) (R : ℝ) (x : E)
    (hx : ‖x‖ ≤ R) :
    (Δ (Δ (radialPower (E := E) ε (1/2)))) x ≤
      -((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
        (R^2+1)^(-3/2:ℝ) := by
  rw [laplacian_squared_regularized_norm_exact ε he x]
  have hd' : (4:ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have h₀ : 0 ≤ ((Module.finrank ℝ E : ℝ)-1) := by linarith
  have h₁ : 0 ≤ ((Module.finrank ℝ E : ℝ)-3) := by linarith
  have hr : ‖x‖^2 + ε ≤ R^2 + 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ R+‖x‖ by
      linarith [norm_nonneg x])]
  have hp := Real.rpow_le_rpow_of_nonpos (show 0 < ‖x‖^2+ε by positivity) hr
    (show (-3/2:ℝ) ≤ 0 by norm_num)
  have hpa := mul_le_mul_of_nonneg_left hp (mul_nonneg h₀ h₁)
  have hpb := mul_nonneg (mul_nonneg h₁ he.le)
    (Real.rpow_nonneg (show 0 ≤ ‖x‖^2+ε by positivity) (-5/2))
  have hpc := mul_nonneg (sq_nonneg ε)
    (Real.rpow_nonneg (show 0 ≤ ‖x‖^2+ε by positivity) (-7/2))
  nlinarith only [hpa,hpb,hpc]

open MeasureTheory in
omit [FiniteDimensional ℝ E] in
theorem integrable_negative_radial_translate [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] (ε : ℝ) (he : 0 < ε) (p : ℝ) (hp : p ≤ 0) (x : E) :
    Integrable (fun y => radialPower ε p (x-y)) μ := by
  apply (integrable_const (ε^p)).mono'
    (((radialPower_smooth ε p he).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (by
    intro y
    change ‖(‖x-y‖^2+ε)^p‖ ≤ ε^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_nonpos he (by linarith [sq_nonneg ‖x-y‖]) hp)

open MeasureTheory in
theorem integrated_regularized_bilaplacian_negative [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (ε : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hd : 4 ≤ Module.finrank ℝ E) (x : E) (R S : ℝ) (hx : ‖x‖ ≤ R)
    (hMass : 0 < μ (Metric.closedBall 0 S)) :
    (∫ y, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ∂μ) < 0 := by
  let C := ((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
    ((R+S)^2+1)^(-3/2:ℝ)
  let B := Metric.closedBall (0:E) S
  have hd' : (4:ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have hC : 0 < C := by
    unfold C
    exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)
  have hIntegrable : Integrable (fun y => (Δ (Δ
      (radialPower (E := E) ε (1/2)))) (x-y)) μ := by
    simp_rw [laplacian_squared_regularized_norm_exact ε he]
    exact (((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul
      (-((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3))).sub
      ((integrable_negative_radial_translate ε he (-5/2) (by norm_num) x).const_mul
        (6*((Module.finrank ℝ E : ℝ)-3)*ε))).sub
      ((integrable_negative_radial_translate ε he (-7/2) (by norm_num) x).const_mul (15*ε^2))
  have hl : ∀ y : E, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ≤
      B.indicator (fun _ => -C) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hy' : ‖y‖ ≤ S := by
        change dist y 0 ≤ S at hy
        rwa [dist_zero_right] at hy
      have hz : ‖x-y‖ ≤ R+S := (norm_sub_le x y).trans (add_le_add hx hy')
      convert laplacian_squared_regularized_norm_uniform_negative ε he he₁ hd (R+S) (x-y) hz using 1
      unfold C
      ring
    · rw [indicator_of_notMem hy]
      exact laplacian_squared_regularized_norm_nonpos ε he (by omega) _
  have hI := integral_mono hIntegrable ((integrable_const (-C)).indicator measurableSet_closedBall) hl
  rw [integral_indicator measurableSet_closedBall, setIntegral_const] at hI
  have hPositive : 0 < μ.real B := ENNReal.toReal_pos hMass.ne' (measure_ne_top μ _)
  exact hI.trans_lt (by
    change μ.real B * -C < 0
    exact mul_neg_of_pos_of_neg hPositive (neg_neg_of_pos hC))

theorem integrated_regularized_bilaplacian_uniform_bound [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (ε : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hd : 4 ≤ Module.finrank ℝ E) (x : E) (R S : ℝ) (hx : ‖x‖ ≤ R) :
    (∫ y, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ∂μ) ≤ μ.real (Metric.closedBall (0:E) S) *
      (-(((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
      ((R+S)^2+1)^(-3/2:ℝ))) := by
  let C := ((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
    ((R+S)^2+1)^(-3/2:ℝ)
  let B := Metric.closedBall (0:E) S
  have hIntegrable : Integrable (fun y => (Δ (Δ
      (radialPower (E := E) ε (1/2)))) (x-y)) μ := by
    simp_rw [laplacian_squared_regularized_norm_exact ε he]
    exact (((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul
      (-((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3))).sub
      ((integrable_negative_radial_translate ε he (-5/2) (by norm_num) x).const_mul
        (6*((Module.finrank ℝ E : ℝ)-3)*ε))).sub
      ((integrable_negative_radial_translate ε he (-7/2) (by norm_num) x).const_mul (15*ε^2))
  have hl : ∀ y : E, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ≤
      B.indicator (fun _ => -C) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hy' : ‖y‖ ≤ S := by
        change dist y 0 ≤ S at hy
        rwa [dist_zero_right] at hy
      have hz : ‖x-y‖ ≤ R+S := (norm_sub_le x y).trans (add_le_add hx hy')
      convert laplacian_squared_regularized_norm_uniform_negative ε he he₁ hd (R+S) (x-y) hz using 1
      unfold C
      ring
    · rw [indicator_of_notMem hy]
      exact laplacian_squared_regularized_norm_nonpos ε he (by omega) _
  have hI := integral_mono hIntegrable ((integrable_const (-C)).indicator measurableSet_closedBall) hl
  rw [integral_indicator measurableSet_closedBall, setIntegral_const] at hI
  exact hI

end SmoothKernel


section UniformDerivatives

open scoped RealInnerProductSpace

noncomputable def realInnerCLM : E →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => innerSL ℝ x
      map_add' := fun x y => map_add (innerSL ℝ) x y
      map_smul' := by
        intro a x
        simp } 1
    (fun x => by simp)

omit [FiniteDimensional ℝ E] in
theorem norm_realInnerCLM_le : ‖(realInnerCLM (E := E))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖innerSL ℝ x‖ ≤ 1*‖x‖
  simp

omit [FiniteDimensional ℝ E] in
theorem realInnerCLM_apply (x : E) : realInnerCLM x = innerSL ℝ x := rfl

noncomputable def grad (ε p : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (2*p*(‖x‖^2+ε)^(p-1)) • innerSL ℝ x

noncomputable def gradDer (ε p : ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (2*p*(‖x‖^2+ε)^(p-1)) • realInnerCLM +
    ((4*p*(p-1)*(‖x‖^2+ε)^(p-2)) • innerSL ℝ x).smulRight (innerSL ℝ x)

omit [FiniteDimensional ℝ E] in
theorem radialPower_hasFDerivAt (ε p : ℝ) (he : 0 < ε) (x : E) :
    HasFDerivAt (radialPower ε p) (grad ε p x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε).rpow_const
    (p := p) (Or.inl (show ‖x‖^2+ε ≠ 0 by positivity))
  unfold grad radialPower
  have hc : 2*p*(‖x‖^2+ε)^(p-1) = (p*(‖x‖^2+ε)^(p-1))*2 := by ring
  rw [hc, ← smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  simpa only [Nat.cast_ofNat] using h

omit [FiniteDimensional ℝ E] in
theorem radialPower_grad_hasFDerivAt (ε p : ℝ) (he : 0 < ε) (x : E) :
    HasFDerivAt (grad ε p) (gradDer ε p x) x := by
  have hx := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε).rpow_const
    (p := p-1) (Or.inl (show ‖x‖^2+ε ≠ 0 by positivity))
  have hh := hx.const_smul (2*p)
  have heq : p-1-1=p-2 := by ring
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hh
  simp only [heq, Nat.cast_ofNat, smul_smul] at hh
  have ec :
      2*p * ((p-1)*(‖x‖^2+ε)^(p-2)*2) = 4*p*(p-1)*(‖x‖^2+ε)^(p-2) := by ring
  rw [ec] at hh
  exact hh.smul ((realInnerCLM (E := E)).hasFDerivAt)

omit [FiniteDimensional ℝ E] in
theorem radialPower_grad_uniform (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2) (x : E) :
    ‖grad ε p x‖ ≤ |2*p| * ε^(p-1/2) := by
  let q := ‖x‖^2+ε
  have hq : 0 < q := by unfold q; positivity
  have hle : ε ≤ q := by unfold q; linarith [sq_nonneg ‖x‖]
  have hr : ‖x‖ ≤ q^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by unfold q; linarith)
  unfold grad
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  change |2*p| *q^(p-1)*‖x‖ ≤ _
  calc
    _ ≤ |2*p| *q^(p-1)*q^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hq.le _))
    _ = |2*p| *q^(p-1/2) := by
      rw [mul_assoc, ← Real.rpow_add hq]
      rw [show p-1+(1/2)=p-1/2 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos he hle (by linarith)) (abs_nonneg _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 200000 in
omit [FiniteDimensional ℝ E] in
theorem radialPower_gradDer_pointwise (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2) (x v : E) :
    ‖gradDer ε p x v‖ ≤ ((|2*p|+|4*p*(p-1)|)*ε^(p-1))*‖v‖ := by
  let q := ‖x‖^2+ε
  have hq : 0 < q := by unfold q; positivity
  have hle : ε ≤ q := by unfold q; linarith [sq_nonneg ‖x‖]
  have hqpow := Real.rpow_le_rpow_of_nonpos he hle (show p-1 ≤ 0 by linarith)
  have hxx : ‖x‖*‖x‖ ≤ q := by unfold q; nlinarith
  have hs : q^(p-2)*q = q^(p-1) := by
    convert rpow_sub_one_mul_of_pos q (p-1) hq using 2
    ring
  unfold gradDer
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, realInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
  calc
    _ ≤ ‖(2*p*(‖x‖^2+ε)^(p-1)) • innerSL ℝ v‖ +
        ‖((4*p*(p-1)*(‖x‖^2+ε)^(p-2)) * inner ℝ x v) • innerSL ℝ x‖ := norm_add_le _ _
    _ = (|2*p| *q^(p-1))*‖v‖ + (|4*p*(p-1)| *q^(p-2))*|inner ℝ x v| *‖x‖ := by
      simp only [q, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hq.le (p-1)),
        abs_of_nonneg (Real.rpow_nonneg hq.le (p-2))]
    _ ≤ (|2*p| *q^(p-1))*‖v‖ + (|4*p*(p-1)| *q^(p-2))*(‖x‖*‖v‖)*‖x‖ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v)
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hq.le _))) (norm_nonneg _))
    _ = ((|2*p| *q^(p-1))+(|4*p*(p-1)| *q^(p-2))*(‖x‖*‖x‖))*‖v‖ := by ring
    _ ≤ ((|2*p| *q^(p-1))+(|4*p*(p-1)| *q^(p-2))*q)*‖v‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxx
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hq.le _)))) (norm_nonneg _)
    _ = (|2*p|+|4*p*(p-1)|)*q^(p-1)*‖v‖ := by
      rw [mul_assoc (|4*p*(p-1)|), hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqpow (add_nonneg (abs_nonneg _) (abs_nonneg _))) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem radialPower_gradDer_uniform (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2) (x : E) :
    ‖gradDer ε p x‖ ≤ (|2*p|+|4*p*(p-1)|)*ε^(p-1) := by
  exact ContinuousLinearMap.opNorm_le_bound (gradDer ε p x) (by positivity)
    (radialPower_gradDer_pointwise ε p he hp x)

end UniformDerivatives


omit [FiniteDimensional ℝ E] in
theorem squared_radius_second_direction_at (f : E → ℝ) (hf : ContDiff ℝ 2 f) (φ : ℝ → ℝ)
    (hEq : ∀ z, f z = φ (‖z‖^2)) (x v : E) (hφ : ContDiffAt ℝ 2 φ (‖x‖^2)) :
    iteratedFDeriv ℝ 2 f x ![v,v] =
      iteratedDeriv 2 φ (‖x‖^2) * (2 * ⟪x,v⟫)^2 +
        deriv φ (‖x‖^2) * (2 * ‖v‖^2) := by
  let F (z : E) := f (z+x)
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight v
  let q (t : ℝ) := ‖x‖^2 + 2*t*⟪x,v⟫ + t^2*‖v‖^2
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.add contDiff_const)
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have hEq : φ ∘ q = F ∘ L := by
    funext t
    change φ (q t) = f (L t+x)
    rw [hEq]
    congr 1
    rw [add_comm (L t) x, norm_add_sq_real]
    simp [L, q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hline : iteratedDeriv 2 (φ ∘ q) 0 = iteratedFDeriv ℝ 2 f x ![v,v] := by
    rw [hEq, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hF 0 le_rfl]
    simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ 2 (fun z : E => f (z+x)) 0 (fun _ => L 1) = _
    rw [iteratedFDeriv_comp_add_right 2 x 0, zero_add]
    have he : (fun _ : Fin 2 => L 1) = ![v,v] := by
      ext i
      fin_cases i <;> simp [L]
    rw [he]
  have hqDer (t : ℝ) : HasDerivAt q (2*⟪x,v⟫ + 2*t*‖v‖^2) t := by
    unfold q
    convert ((hasDerivAt_const t (‖x‖^2)).add
      (((hasDerivAt_id t).const_mul 2).mul_const ⟪x,v⟫)).add
      (((hasDerivAt_id t).pow 2).mul_const (‖v‖^2)) using 1
    all_goals first | rfl | (simp only [id_eq]; ring)
  have h'q : deriv q = fun t => 2*⟪x,v⟫ + 2*t*‖v‖^2 :=
    funext fun t => (hqDer t).deriv
  have h''q : iteratedDeriv 2 q 0 = 2*‖v‖^2 := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, h'q]
    rw [deriv_const_add, deriv_mul_const_field, deriv_const_mul_id]
  rw [← hline, iteratedDeriv_comp_two (by simpa [q] using hφ) hq.contDiffAt, h'q, h''q]
  simp [q]

theorem laplacian_squared_radius_at (f : E → ℝ) (hf : ContDiff ℝ 2 f) (φ : ℝ → ℝ)
    (hEq : ∀ z, f z = φ (‖z‖^2)) (x : E) (hφ : ContDiffAt ℝ 2 φ (‖x‖^2)) :
    (Δ f) x =
      4 * ‖x‖^2 * iteratedDeriv 2 φ (‖x‖^2) +
        2 * (Module.finrank ℝ E : ℝ) * deriv φ (‖x‖^2) := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i, iteratedFDeriv ℝ 2 f x ![b i,b i]) = _
  simp_rw [squared_radius_second_direction_at f hf φ hEq x _ hφ, b.orthonormal.norm_eq_one]
  calc
    _ = ∑ i, ((4 * iteratedDeriv 2 φ (‖x‖^2)) * ⟪x, b i⟫^2 +
        2 * deriv φ (‖x‖^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left x]
      simp
      ring

open Set
theorem laplacian_radial_restriction (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (e : E) (he : ‖e‖ = 1) (hrd : ∀ x : E, f x = f (‖x‖ • e))
    (r : ℝ) (hr : 0 < r) :
    (Δ f) (r • e) = deriv (deriv (fun t : ℝ => f (t • e))) r +
      ((Module.finrank ℝ E : ℝ)-1)/r*deriv (fun t : ℝ => f (t • e)) r := by
  let F (t : ℝ) := f (t • e)
  let φ (s : ℝ) := F (Real.sqrt s)
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.smul contDiff_const)
  have hnorm : ‖r • e‖ = r := by simp [norm_smul, he, abs_of_pos hr]
  have hEq (x : E) : f x = φ (‖x‖^2) := by
    rw [hrd x]
    simp [φ, F, Real.sqrt_sq (norm_nonneg x)]
  have hφ : ContDiffAt ℝ 2 φ (r^2) :=
    (hF.contDiffAt).comp _ (Real.contDiffAt_sqrt (by positivity : r^2 ≠ 0))
  have hΔ := laplacian_squared_radius_at f hf φ hEq (r • e) (by simpa [hnorm] using hφ)
  rw [hnorm] at hΔ
  have hSq : ContDiffAt ℝ 2 (fun t : ℝ => t^2) r := (contDiff_id.pow 2).contDiffAt
  have hEq' : F =ᶠ[𝓝 r] φ ∘ (fun t : ℝ => t^2) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp [φ, Real.sqrt_sq (le_of_lt (mem_Ioi.mp ht))]
  have hD1t (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
    change HasDerivAt (fun x : ℝ => x*x) (1*t+t*1) t at h
    simpa only [pow_two, one_mul, mul_one, two_mul] using h
  have hD1s := hφ.differentiableAt (by norm_num)
  have hD1 : deriv F r = deriv φ (r^2)*(2*r) := by
    have h := hD1s.hasDerivAt.comp (h := fun t : ℝ => t^2) r (hD1t r)
    exact (h.congr_of_eventuallyEq hEq').deriv
  have hD2 : deriv (deriv F) r =
      iteratedDeriv 2 φ (r^2)*(2*r)^2 + deriv φ (r^2)*2 := by
    have h := iteratedDeriv_comp_two (f := fun t : ℝ => t^2) hφ hSq
    have hd : deriv (fun t : ℝ => t^2) r = 2*r := by
      exact (hD1t r).deriv
    have hd' : iteratedDeriv 2 (fun t : ℝ => t^2) r = 2 := by
      rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
      have hdall : deriv (fun t : ℝ => t^2) = fun t => 2*t := by
        funext t
        exact (hD1t t).deriv
      rw [hdall, deriv_const_mul_id]
    rw [hd,hd'] at h
    rwa [← Filter.EventuallyEq.iteratedDeriv_eq 2 hEq', show iteratedDeriv 2 F r = deriv (deriv F) r by
      rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]] at h
  change _ = deriv (deriv F) r + _ * deriv F r
  rw [hD1,hD2,hΔ]
  field_simp
  ring

section Radius
open Set

theorem concave_sqrt_composition_of_radial_equations {d T : ℝ} (hd : 1 < d)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hEq : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      g r = deriv (deriv f) r + (d-1)/r * deriv f r)
    (hNeg : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      deriv (deriv g) r + (d-1)/r * deriv g r ≤ 0) :
    ConcaveOn ℝ (Icc 0 T) (fun s => f (Real.sqrt s)) := by
  let S := Real.sqrt T
  have hDf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDDf : Differentiable ℝ (deriv f) := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hDg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDDg : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hPow (k r : ℝ) (hr : 0 < r) : HasDerivAt (fun t : ℝ => t^k) (k*r^(k-1)) r := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id r).rpow_const (p:=k) (Or.inl hr.ne')
  have hG : ∀ r : ℝ, 0 < r → r ≤ S → deriv g r ≤ 0 := by
    apply scalar_nonpos_of_weighted_deriv (k := d-1) (by linarith) (deriv g)
      (hDDg.continuous.continuousOn)
    intro r hr hrS
    have h := (hPow (d-1) r hr).mul (hDDg r).hasDerivAt
    refine ⟨r^(d-1)*(deriv (deriv g) r + (d-1)/r*deriv g r),
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr.le _) (hNeg r hr hrS), ?_⟩
    have heq : r^(d-1)*(deriv (deriv g) r + (d-1)/r*deriv g r) =
        (d-1)*r^(d-1-1)*deriv g r + r^(d-1)*deriv (deriv g) r := by
      have hp := rpow_sub_one_mul_of_pos r (d-1) hr
      rw [← hp]
      field_simp
      ring
    rw [heq]
    exact h
  let w (r : ℝ) := r^d*g r - d*(r^(d-1)*deriv f r)
  have hWC : Continuous w := ((Real.continuous_rpow_const (by linarith : 0 ≤ d)).mul
    hg.continuous).sub (continuous_const.mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ d-1)).mul hDDf.continuous))
  have hWd (r : ℝ) (hr : 0 < r) (hrS : r < S) :
      HasDerivAt w (r^d*deriv g r) r := by
    have h := ((hPow d r hr).mul (hDg r).hasDerivAt).sub
      (((hPow (d-1) r hr).mul (hDDf r).hasDerivAt).const_mul d)
    have heq : r^d*deriv g r = d*r^(d-1)*g r + r^d*deriv g r -
        d*((d-1)*r^(d-1-1)*deriv f r + r^(d-1)*deriv (deriv f) r) := by
      rw [hEq r hr hrS]
      have hp := rpow_sub_one_mul_of_pos r (d-1) hr
      rw [← hp]
      field_simp
      ring
    rw [heq]
    exact h
  have hWA : AntitoneOn w (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hWC.continuousOn
    · intro r hr
      rw [interior_Icc] at hr
      exact (hWd r hr.1 hr.2).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hWd r hr.1 hr.2).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr.1.le _) (hG r hr.1 hr.2.le)
  have hz : w 0 = 0 := by
    dsimp [w]
    rw [Real.zero_rpow (by linarith : d ≠ 0),
      Real.zero_rpow (by linarith : d-1 ≠ 0)]
    ring
  have hSign (r : ℝ) (hr : 0 < r) (hrS : r < S) :
      r*deriv (deriv f) r - deriv f r ≤ 0 := by
    have hn := hWA ⟨le_rfl, hr.le.trans hrS.le⟩ ⟨hr.le,hrS.le⟩ hr.le
    rw [hz] at hn
    have he : w r = r^(d-1)*(r*deriv (deriv f) r - deriv f r) := by
      unfold w
      rw [← rpow_sub_one_mul_of_pos r d hr, hEq r hr hrS]
      field_simp
      ring
    have hp := Real.rpow_pos_of_pos hr (d-1)
    rw [he] at hn
    exact nonpos_of_mul_nonpos_right hn hp
  let F (s : ℝ) := f (Real.sqrt s)
  have hF (s : ℝ) (hs : 0 < s) :
      HasDerivAt F (deriv f (Real.sqrt s)/(2*Real.sqrt s)) s := by
    have h := (hDf (Real.sqrt s)).hasDerivAt.comp s (Real.hasDerivAt_sqrt hs.ne')
    rw [div_eq_mul_inv]
    simpa [F, Function.comp_def, one_div, div_eq_mul_inv] using h
  have hF' (s : ℝ) (hs : 0 < s) : HasDerivAt (deriv F)
      ((Real.sqrt s * deriv (deriv f) (Real.sqrt s) - deriv f (Real.sqrt s)) /
        (4*(Real.sqrt s)^3)) s := by
    have hE : deriv F =ᶠ[𝓝 s] (fun t => deriv f (Real.sqrt t)/(2*Real.sqrt t)) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact (hF t ht).deriv
    have ht := Real.hasDerivAt_sqrt hs.ne'
    have hp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have h := ((hDDf (Real.sqrt s)).hasDerivAt.comp s ht).div (ht.const_mul 2)
      (show 2*Real.sqrt s ≠ 0 by positivity)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hE
    have heq : (Real.sqrt s * deriv (deriv f) (Real.sqrt s) - deriv f (Real.sqrt s)) /
        (4*(Real.sqrt s)^3) =
      (deriv (deriv f) (Real.sqrt s)*(1/(2*Real.sqrt s))*(2*Real.sqrt s) -
          deriv f (Real.sqrt s)*(2*(1/(2*Real.sqrt s))))/(2*Real.sqrt s)^2 := by
      field_simp
      ring
    rw [heq]
    exact h
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (hf.continuous.comp Real.continuous_sqrt).continuousOn
  · intro s hs
    rw [interior_Icc] at hs
    exact (hF s hs.1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (hF' s hs.1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    change deriv (deriv F) s ≤ 0
    rw [(hF' s hs.1).deriv]
    have rpos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs.1
    have rlt : Real.sqrt s < S := Real.sqrt_lt_sqrt hs.1.le hs.2
    exact div_nonpos_of_nonpos_of_nonneg (hSign _ rpos rlt) (by positivity)

theorem concave_with_quadratic_correction {d T c : ℝ} (hd : 1 < d)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hEq : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      g r = deriv (deriv f) r + (d-1)/r * deriv f r)
    (hNeg : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      deriv (deriv g) r + (d-1)/r * deriv g r ≤ -8*d*(d+2)*c) :
    ConcaveOn ℝ (Icc 0 T) (fun s => f (Real.sqrt s) + c*s^2) := by
  let F (r : ℝ) := f r+c*r^4
  let G (r : ℝ) := g r+(4*c*(d+2))*r^2
  have hF : ContDiff ℝ 2 F := hf.add (contDiff_const.mul (contDiff_id.pow 4))
  have hG : ContDiff ℝ 2 G := hg.add (contDiff_const.mul (contDiff_id.pow 2))
  have hdF : deriv F = fun r => deriv f r + 4*c*r^3 := by
    funext r
    convert (((hf.differentiable (by norm_num) r).hasDerivAt).add
      (((hasDerivAt_id r).pow 4).const_mul c)).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply]; try ring)
  have hddF : deriv (deriv F) = fun r => deriv (deriv f) r + 12*c*r^2 := by
    rw [hdF]
    funext r
    convert ((((hf.deriv' (n := 1)).differentiable (by norm_num) r).hasDerivAt).add
      (((hasDerivAt_id r).pow 3).const_mul (4*c))).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply]; try ring)
  have hdG : deriv G = fun r => deriv g r + 8*c*(d+2)*r := by
    funext r
    convert (((hg.differentiable (by norm_num) r).hasDerivAt).add
      (((hasDerivAt_id r).pow 2).const_mul (4*c*(d+2)))).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply]; try ring)
  have hddG : deriv (deriv G) = fun r => deriv (deriv g) r + 8*c*(d+2) := by
    rw [hdG]
    funext r
    convert ((((hg.deriv' (n := 1)).differentiable (by norm_num) r).hasDerivAt).add
      ((hasDerivAt_id r).const_mul (8*c*(d+2)))).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply])
  have hhcont := concave_sqrt_composition_of_radial_equations hd F G hF hG (T:=T)
  have hh1 (r : ℝ) (hr : 0 < r) (hrT : r < Real.sqrt T) :
      G r = deriv (deriv F) r + (d-1)/r*deriv F r := by
    rw [hddF,hdF]
    unfold G
    rw [hEq r hr hrT]
    field_simp
    ring
  have hh2 (r : ℝ) (hr : 0 < r) (hrT : r < Real.sqrt T) :
      deriv (deriv G) r + (d-1)/r*deriv G r ≤ 0 := by
    rw [hddG,hdG]
    have hh : deriv (deriv g) r + 8*c*(d+2) + (d-1)/r*(deriv g r + 8*c*(d+2)*r) =
        deriv (deriv g) r + (d-1)/r*deriv g r + 8*d*(d+2)*c := by
      field_simp
      ring
    rw [hh]
    linarith [hNeg r hr hrT]
  apply (hhcont hh1 hh2).congr
  intro s hs
  unfold F
  have he := Real.sq_sqrt hs.1
  nlinarith only [congrArg (fun x => c*x^2) he]

end Radius

end VarianceRadialCalculus
#print axioms VarianceRadialCalculus.radialPower_grad_uniform
#print axioms VarianceRadialCalculus.radialPower_gradDer_uniform
namespace VarianceKernelAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsFiniteMeasure μ]

noncomputable def kernelAverage (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f (x-y) ∂μ

theorem derivative_under_translate_integral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (B : ℝ)
    (hInt : ∀ x : E, Integrable (fun y => f (x-y)) μ)
    (hBound : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (x : E) :
    HasFDerivAt (fun z => ∫ y, f (z-y) ∂μ) (∫ y, fderiv ℝ f (x-y) ∂μ) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (bound := fun _ => B) (s := univ) (F' := fun z y => fderiv ℝ f (z-y))
    (by simp)
  · exact Filter.Eventually.of_forall fun z => (hInt z).aestronglyMeasurable
  · exact hInt x
  · exact ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y z _ => hBound (z-y)
  · exact integrable_const B
  · exact Filter.Eventually.of_forall (by
      intro y z _
      have h := ((hf.differentiable (by norm_num) (z-y)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).sub_const y)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h)

set_option backward.isDefEq.respectTransparency false in
theorem laplacian_under_translate_integral
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (B₁ B₂ : ℝ)
    (hInt : ∀ x : E, Integrable (fun y => f (x-y)) μ)
    (hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁)
    (hB₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂) :
    Δ (kernelAverage μ f) = kernelAverage μ (Δ f) := by
  let Q := E →L[ℝ] E →L[ℝ] ℝ
  let : NormedAddCommGroup Q := ContinuousLinearMap.toNormedAddCommGroup
  let b := stdOrthonormalBasis ℝ E
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfi₁ (x : E) : Integrable (fun y => fderiv ℝ f (x-y)) μ :=
    (integrable_const B₁).mono' ((hfd.continuous).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₁ (x-y))
  have hfi₂ (x : E) : Integrable (fun y => (fderiv ℝ (fderiv ℝ f) (x-y) : Q)) μ :=
    (integrable_const B₂).mono' ((hfd.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₂ (x-y))
  have hd₁ : fderiv ℝ (kernelAverage μ f) = fun x => ∫ y, fderiv ℝ f (x-y) ∂μ :=
    funext fun x => (derivative_under_translate_integral μ f (hf.of_le (by norm_num))
      B₁ hInt hB₁ x).fderiv
  have hd₂ : fderiv ℝ (fderiv ℝ (kernelAverage μ f)) =
      fun x => ∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ := by
    rw [hd₁]
    exact funext fun x => (derivative_under_translate_integral μ (fderiv ℝ f)
      hfd B₂ hfi₁ hB₂ x).fderiv
  have hApp (x v : E) :
      ((∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ) v) v =
        ∫ y, (fderiv ℝ (fderiv ℝ f) (x-y) v) v ∂μ := by
    rw [ContinuousLinearMap.integral_apply (hfi₂ x) v,
      ContinuousLinearMap.integral_apply ((hfi₂ x).apply_continuousLinearMap v) v]
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  unfold kernelAverage
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp_rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (fderiv ℝ (fderiv ℝ fun z => ∫ y, f (z-y) ∂μ)) =
     (fun z => ∫ y, fderiv ℝ (fderiv ℝ f) (z-y) ∂μ) from hd₂]
  change (∑ i, ((∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ) (b i)) (b i)) =
    ∫ y, ∑ i, (fderiv ℝ (fderiv ℝ f) (x-y) (b i)) (b i) ∂μ
  simp_rw [hApp]
  rw [integral_finsetSum]
  intro i _
  exact ((hfi₂ x).apply_continuousLinearMap (b i)).apply_continuousLinearMap (b i)

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_two_kernelAverage
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (B₁ B₂ : ℝ)
    (hInt : ∀ x : E, Integrable (fun y => f (x-y)) μ)
    (hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁)
    (hB₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂) :
    ContDiff ℝ 2 (kernelAverage μ f) := by
  let Q := E →L[ℝ] E →L[ℝ] ℝ
  let : NormedAddCommGroup Q := ContinuousLinearMap.toNormedAddCommGroup
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfi₁ (x : E) : Integrable (fun y => fderiv ℝ f (x-y)) μ :=
    (integrable_const B₁).mono' ((hfd.continuous).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₁ (x-y))
  have hfi₂ (x : E) : Integrable (fun y => (fderiv ℝ (fderiv ℝ f) (x-y) : Q)) μ :=
    (integrable_const B₂).mono' ((hfd.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₂ (x-y))
  have hd₁ : fderiv ℝ (kernelAverage μ f) = fun x => ∫ y, fderiv ℝ f (x-y) ∂μ :=
    funext fun x => (derivative_under_translate_integral μ f (hf.of_le (by norm_num))
      B₁ hInt hB₁ x).fderiv
  have hd₂ : fderiv ℝ (fderiv ℝ (kernelAverage μ f)) =
      fun x => ∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ := by
    rw [hd₁]
    exact funext fun x => (derivative_under_translate_integral μ (fderiv ℝ f)
      hfd B₂ hfi₁ hB₂ x).fderiv
  have hdc₂ : Continuous (fderiv ℝ (fderiv ℝ (kernelAverage μ f))) := by
    rw [hd₂]
    exact continuous_of_dominated (fun x => (hfi₂ x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun y => hB₂ (x-y)) (integrable_const B₂)
      (Filter.Eventually.of_forall fun y => (hfd.continuous_fderiv (by norm_num)).comp
        (continuous_id.sub continuous_const))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (derivative_under_translate_integral μ f (hf.of_le (by norm_num))
    B₁ hInt hB₁ x).differentiableAt, by simp, contDiff_one_iff_fderiv.mpr ⟨?_, hdc₂⟩⟩
  rw [hd₁]
  exact fun x => (derivative_under_translate_integral μ (fderiv ℝ f) hfd
    B₂ hfi₁ hB₂ x).differentiableAt

end VarianceKernelAverage

namespace VarianceLocalConcavity

theorem strictConcaveOn_of_quadratic_corrections
    (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hlim : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hlocal : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ n, ConcaveOn ℝ (Icc 0 T) (fun x => F n x + c*x^2)) :
    StrictConcaveOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let T := max x y + 1
  have hT : 0 < T := by
    have hh : x ≤ max x y := le_max_left _ _
    change 0 ≤ x at hx
    dsimp [T]
    linarith
  obtain ⟨c, hc, hconc⟩ := hlocal T hT
  have hxT : x ∈ Icc 0 T := ⟨hx, le_trans (le_max_left _ _) (by dsimp [T]; linarith)⟩
  have hyT : y ∈ Icc 0 T := ⟨hy, le_trans (le_max_right _ _) (by dsimp [T]; linarith)⟩
  have hzT : a • x + b • y ∈ Icc 0 T := (convex_Icc _ _) hxT hyT ha.le hb.le hab
  have hlim' (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun n => F n z + c*z^2) atTop (𝓝 (f z + c*z^2)) :=
    (hlim z hz).add tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto (((hlim' x hx).const_smul a).add ((hlim' y hy).const_smul b))
    (hlim' (a • x + b • y) hzT.1)
      (Eventually.of_forall fun n => (hconc n).2 hxT hyT ha.le hb.le hab)
  have hsq : (a • x+b • y)^2 < a • x^2+b • y^2 :=
    (strictConvexOn_pow (n:=2) le_rfl).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hle hsq ⊢
  nlinarith [mul_lt_mul_of_pos_left hsq hc]

end VarianceLocalConcavity
namespace VarianceRegularizedAverage

open MeasureTheory VarianceRadialCalculus VarianceKernelAverage
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ E] in
theorem regularized_norm_translate_integrable
    (ε : ℝ) (he : 0 < ε) (hm : Integrable (fun y : E => ‖y‖) μ) (x : E) :
    Integrable (fun y => radialPower ε (1/2) (x-y)) μ := by
  have ht : Continuous (fun y => radialPower ε (1/2) (x-y)) :=
    (radialPower_smooth ε (1/2) he).continuous.comp (continuous_const.sub continuous_id)
  apply ((integrable_const (‖x‖+Real.sqrt ε)).add hm).mono' ht.aestronglyMeasurable
  exact Filter.Eventually.of_forall (by
    intro y
    change ‖(‖x-y‖^2+ε)^(1/2:ℝ)‖ ≤ ‖x‖+Real.sqrt ε+‖y‖
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h := norm_sub_le x y
    have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt he.le
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ ‖x‖+‖y‖+‖x-y‖ by positivity),
      mul_nonneg hs (show 0 ≤ ‖x‖+‖y‖ by positivity)])

theorem laplacian_radialPower_average (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2)
    (hInt : ∀ x : E, Integrable (fun y => radialPower ε p (x-y)) μ) :
    ContDiff ℝ 2 (kernelAverage μ (radialPower ε p)) ∧
    Δ (kernelAverage μ (radialPower ε p)) = kernelAverage μ (Δ (radialPower (E := E) ε p)) := by
  have h₁ : fderiv ℝ (radialPower ε p) = grad (E := E) ε p :=
    funext fun x => (radialPower_hasFDerivAt ε p he x).fderiv
  have h₂ : fderiv ℝ (grad ε p) = gradDer (E := E) ε p :=
    funext fun x => (radialPower_grad_hasFDerivAt ε p he x).fderiv
  have hB₁ : ∀ x : E, ‖fderiv ℝ (radialPower ε p) x‖ ≤ |2*p| * ε^(p-1/2) := by
    rw [h₁]
    exact radialPower_grad_uniform ε p he hp
  have hB₂ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ (radialPower ε p)) x‖ ≤
      (|2*p|+|4*p*(p-1)|)*ε^(p-1) := by
    rw [h₁,h₂]
    exact radialPower_gradDer_uniform ε p he hp
  exact ⟨contDiff_two_kernelAverage μ _ (radialPower_smooth ε p he) _ _ hInt hB₁ hB₂,
    laplacian_under_translate_integral μ _ (radialPower_smooth ε p he) _ _ hInt hB₁ hB₂⟩

theorem smul_pair_laplacian_average (ε p q a b : ℝ) (he : 0 < ε) (hp : p ≤ 0) (hq : q ≤ 0) :
    ContDiff ℝ 2 (kernelAverage μ (a • radialPower ε p + b • radialPower ε q)) ∧
    Δ (kernelAverage μ (a • radialPower ε p + b • radialPower ε q)) =
      kernelAverage μ (Δ (a • radialPower (E := E) ε p + b • radialPower ε q)) := by
  let U := radialPower (E := E) ε p
  let W := radialPower (E := E) ε q
  let g := a • U + b • W
  have hu : ContDiff ℝ 2 U := radialPower_smooth ε p he
  have hw : ContDiff ℝ 2 W := radialPower_smooth ε q he
  have hg : ContDiff ℝ 2 g := (hu.const_smul a).add (hw.const_smul b)
  have hgInt (x : E) : Integrable (fun y => g (x-y)) μ :=
    ((integrable_negative_radial_translate ε he p hp x).const_mul a).add
      ((integrable_negative_radial_translate ε he q hq x).const_mul b)
  have fderiv_g : fderiv ℝ g = a • grad (E := E) ε p + b • grad ε q := by
    funext x
    have hh : HasFDerivAt g (a • grad ε p x + b • grad ε q x) x :=
      (((radialPower_hasFDerivAt ε p he x).const_smul a).add
        ((radialPower_hasFDerivAt ε q he x).const_smul b))
    exact hh.fderiv
  have fderiv2_g : fderiv ℝ (fderiv ℝ g) = a • gradDer (E := E) ε p + b • gradDer ε q := by
    rw [fderiv_g]
    funext x
    have hh : HasFDerivAt ((fun y => a • grad ε p y) + fun y => b • grad ε q y)
        (a • gradDer ε p x + b • gradDer ε q x) x :=
      (((radialPower_grad_hasFDerivAt ε p he x).const_smul a).add
        ((radialPower_grad_hasFDerivAt ε q he x).const_smul b))
    exact hh.fderiv
  have goal (P : Prop)
      (aResult : (∀ x, ‖fderiv ℝ g x‖ ≤ ‖a‖*(|2*p| * ε^(p-1/2)) + ‖b‖*(|2*q| * ε^(q-1/2))) →
        (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤
          ‖a‖*((|2*p|+|4*p*(p-1)|)*ε^(p-1)) + ‖b‖*((|2*q|+|4*q*(q-1)|)*ε^(q-1))) → P) : P := by
    apply aResult
    · rw [fderiv_g]
      intro x
      change ‖a • grad ε p x + b • grad ε q x‖ ≤ _
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_grad_uniform ε p he (by linarith) x)
              (norm_nonneg a)))
          ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_grad_uniform ε q he (by linarith) x)
              (norm_nonneg b))))
    · rw [fderiv2_g]
      intro x
      change ‖a • gradDer ε p x + b • gradDer ε q x‖ ≤ _
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_gradDer_uniform ε p he (by linarith) x)
              (norm_nonneg a)))
          ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_gradDer_uniform ε q he (by linarith) x)
              (norm_nonneg b))))
  constructor
  · exact goal _ (contDiff_two_kernelAverage μ g hg _ _ hgInt)
  · exact goal _ (laplacian_under_translate_integral μ g hg _ _ hgInt)

theorem bilaplacian_regularized_norm_average (ε : ℝ) (he : 0 < ε)
    (hm : Integrable (fun y : E => ‖y‖) μ) :
    Δ (Δ (kernelAverage μ (radialPower ε (1/2)))) =
      kernelAverage μ (Δ (Δ (radialPower (E := E) ε (1/2)))) := by
  rw [(laplacian_radialPower_average μ ε (1/2) he le_rfl (regularized_norm_translate_integrable μ ε he hm)).2]
  have h := (smul_pair_laplacian_average μ ε (-1/2) (-3/2)
    ((Module.finrank ℝ E : ℝ)-1) ε he (by norm_num) (by norm_num)).2
  rwa [←laplacian_regularized_norm ε he] at h

theorem bilaplacian_regularized_norm_average_negative (ε : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hm : Integrable (fun y : E => ‖y‖) μ) (hd : 4 ≤ Module.finrank ℝ E)
    (x : E) (S : ℝ) (hMass : 0 < μ (Metric.closedBall 0 S)) :
    (Δ (Δ (kernelAverage μ (radialPower ε (1/2))))) x < 0 := by
  rw [bilaplacian_regularized_norm_average μ ε he hm]
  exact integrated_regularized_bilaplacian_negative ε he he₁ hd x ‖x‖ S le_rfl hMass

omit [FiniteDimensional ℝ E] in
theorem regularized_norm_kernel_average_bound (ε : ℝ) (he : 0 < ε)
    (hm : Integrable (fun y : E => ‖y‖) μ) (x : E) :
    kernelAverage μ (fun w : E => ‖w‖) x ≤ kernelAverage μ (radialPower ε (1/2)) x ∧
    kernelAverage μ (radialPower ε (1/2)) x ≤
      kernelAverage μ (fun w : E => ‖w‖) x + μ.real Set.univ * Real.sqrt ε := by
  have hin := regularized_norm_translate_integrable μ ε he hm x
  have hin' : Integrable (fun y : E => ‖x-y‖) μ := by
    apply ((integrable_const ‖x‖).add hm).mono'
      ((continuous_const.sub continuous_id).norm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (by
      intro y
      change ‖‖x-y‖‖ ≤ ‖x‖+‖y‖
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le x y)
  have hmax : ∀ y : E, radialPower ε (1/2) (x-y) ≤ ‖x-y‖+Real.sqrt ε := by
    intro y
    unfold radialPower
    rw [←Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hcross : 0 ≤ ‖x-y‖*Real.sqrt ε := by positivity
    nlinarith [Real.sq_sqrt he.le]
  unfold kernelAverage
  constructor
  · apply integral_mono hin' hin
    intro y
    change ‖x-y‖ ≤ (‖x-y‖^2+ε)^(1/2:ℝ)
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have h := integral_mono hin (hin'.add (integrable_const (Real.sqrt ε))) hmax
    have h' : _ ≤ ∫ y, ‖x-y‖+Real.sqrt ε ∂μ := h
    rw [integral_add hin' (integrable_const (Real.sqrt ε)), integral_const] at h'
    exact h'


omit [IsFiniteMeasure μ] [FiniteDimensional ℝ E] in
theorem kernelAverage_radial (k : E → ℝ) (hk : Continuous k)
    (hkr : ∀ {x y : E}, ‖x‖ = ‖y‖ → k x = k y)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    kernelAverage μ k x = kernelAverage μ k y := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x-y} : Set E)).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub hxy
  unfold kernelAverage
  calc
    _ = ∫ z, k (L x-L z) ∂μ := by
      congr 1
      funext z
      apply hkr
      rw [← L.map_sub, L.norm_map]
    _ = ∫ z, k (L x-z) ∂(μ.map L) := by
      have hk' : Continuous (fun z : E => k (L x-z)) :=
        hk.comp (continuous_const.sub continuous_id)
      exact (integral_map (μ := μ) L.continuous.measurable.aemeasurable
        (f := fun z => k (L x-z)) hk'.aestronglyMeasurable).symm
    _ = _ := by rw [hμ L,hL]

omit [IsFiniteMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem positive_mass_closedBall [IsProbabilityMeasure μ] :
    ∃ S : ℝ, 0 < μ (Metric.closedBall (0:E) S) := by
  by_contra! h
  have hz (n : ℕ) : μ (Metric.closedBall (0:E) n) = 0 := nonpos_iff_eq_zero.mp (h n)
  have hAll : (⋃ n : ℕ, Metric.closedBall (0:E) n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨n,hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n,hn⟩
  have hNull := measure_iUnion_null hz
  rw [hAll, measure_univ] at hNull
  exact one_ne_zero hNull

theorem strictConcaveOn_kernelAverage_norm_squared_radius [IsProbabilityMeasure μ]
    (hm : Integrable (fun y : E => ‖y‖) μ) (hd : 4 ≤ Module.finrank ℝ E)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) (e : E) (he : ‖e‖ = 1) :
    StrictConcaveOn ℝ (Set.Ici 0)
      (fun s => kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)) := by
  let P (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let F (n : ℕ) (s : ℝ) := kernelAverage μ (radialPower (ε n) (1/2)) (Real.sqrt s • e)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨S,hS⟩ := positive_mass_closedBall (μ := μ)
  apply VarianceLocalConcavity.strictConcaveOn_of_quadratic_corrections P F
  · intro s _
    have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs0 : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ ε) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    have hu := (tendsto_const_nhds (x := P s)).add hs0
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      exact (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm _).1
    · intro n
      unfold F P
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
        (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm (Real.sqrt s • e)).2
  · intro T hT
    let d : ℝ := Module.finrank ℝ E
    let K := μ.real (Metric.closedBall (0:E) S) *
      ((d-1)*(d-3)*((Real.sqrt T+S)^2+1)^(-3/2:ℝ))
    let c := K/(8*d*(d+2))
    have hd' : 4 ≤ d := by unfold d; exact_mod_cast hd
    have hK : 0 < K := by
      exact mul_pos (ENNReal.toReal_pos hS.ne' (measure_ne_top μ _))
        (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by positivity) _))
    have hc : 0 < c := div_pos hK (by positivity)
    refine ⟨c,hc,?_⟩
    intro n
    let U := kernelAverage μ (radialPower (ε n) (1/2))
    let V := Δ U
    have hU : ContDiff ℝ 2 U := (laplacian_radialPower_average μ (ε n) (1/2)
      (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).1
    have hV' : V = kernelAverage μ
      ((d-1) • radialPower (ε n) (-1/2) + ε n • radialPower (ε n) (-3/2)) := by
      unfold V U
      rw [(laplacian_radialPower_average μ (ε n) (1/2)
        (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).2,
        laplacian_regularized_norm _ (hε n)]
    have hV : ContDiff ℝ 2 V := by
      rw [hV']
      exact (smul_pair_laplacian_average μ (ε n) (-1/2) (-3/2) (d-1) (ε n)
        (hε n) (by norm_num) (by norm_num)).1
    have hnorm (x : E) : ‖x‖ = ‖‖x‖ • e‖ := by simp [norm_smul, he]
    have hUr (x : E) : U x = U (‖x‖ • e) := by
      apply kernelAverage_radial μ _ (radialPower_smooth _ _ (hε n)).continuous
        (by intro x y h; simp only [radialPower,h]) hμ (hnorm x)
    have hVr (x : E) : V x = V (‖x‖ • e) := by
      rw [hV']
      apply kernelAverage_radial μ _ _
        (by intro x y h; simp only [Pi.add_apply, Pi.smul_apply,radialPower,h]) hμ (hnorm x)
      exact (((radialPower_smooth _ _ (hε n)).const_smul (d-1)).add
        ((radialPower_smooth _ _ (hε n)).const_smul (ε n))).continuous
    let f (r : ℝ) := U (r • e)
    let g (r : ℝ) := V (r • e)
    apply concave_with_quadratic_correction (d := d) (by linarith) f g
      (hU.comp (contDiff_id.smul contDiff_const)) (hV.comp (contDiff_id.smul contDiff_const))
    · intro r hr _
      exact laplacian_radial_restriction U hU e he hUr r hr
    · intro r hr hrT
      rw [← laplacian_radial_restriction V hV e he hVr r hr]
      change (Δ (Δ U)) (r • e) ≤ _
      rw [bilaplacian_regularized_norm_average μ (ε n) (hε n) hm]
      have hBound : ‖r • e‖ ≤ Real.sqrt T := by
        simpa [norm_smul, he, abs_of_pos hr] using hrT.le
      have hh := integrated_regularized_bilaplacian_uniform_bound (μ := μ)
        (ε n) (hε n) (hε₁ n) hd (r • e) (Real.sqrt T) S hBound
      change _ ≤ -8*d*(d+2)*(K/(8*d*(d+2)))
      have hcancel : -8*d*(d+2)*(K/(8*d*(d+2))) = -K := by
        field_simp
      rw [hcancel]
      change (∫ y, (Δ (Δ (radialPower (E := E) (ε n) (1/2)))) (r • e-y) ∂μ) ≤ -K
      refine hh.trans_eq ?_
      unfold K d
      ring


end VarianceRegularizedAverage
#print axioms VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius
#print axioms VarianceRegularizedAverage.bilaplacian_regularized_norm_average_negative

open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceCut

noncomputable def step (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

noncomputable def cut (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (step t p.1 - step t p.2)^2

theorem cut_indicator (x y : ℝ) (h : x ≤ y) :
    cut (x,y) = (Ico x y).indicator (fun _ => (1:ℝ)) := by
  funext t
  by_cases hx : x ≤ t <;> by_cases hy : y ≤ t
  · simp [cut, step, hx, hy, Set.indicator_of_notMem, mem_Ico, not_lt.mpr hy]
  · simp [cut, step, hx, hy, Set.indicator_of_mem, mem_Ico, lt_of_not_ge hy]
  · exact (hx (h.trans hy)).elim
  · simp [cut, step, hx, hy, Set.indicator_of_notMem, mem_Ico]

theorem cut_swap (x y : ℝ) (t : ℝ) : cut (x,y) t = cut (y,x) t := by
  unfold cut
  ring

theorem cut_integrable_and_integral (x y : ℝ) :
    Integrable (cut (x,y)) ∧ (∫ t, cut (x,y) t) = |x - y| := by
  have aux (u v : ℝ) (h : u ≤ v) :
      Integrable (cut (u,v)) ∧ (∫ t, cut (u,v) t) = v-u := by
    rw [cut_indicator u v h]
    constructor
    · exact (integrable_indicator_iff measurableSet_Ico).2
        (integrableOn_const (measure_Ico_lt_top.ne))
    · rw [integral_indicator measurableSet_Ico, setIntegral_const]
      simp [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  rcases le_total x y with h | h
  · simpa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using aux x y h
  · rw [show cut (x,y) = cut (y,x) from funext (cut_swap x y),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux y x h

theorem measurable_cut : Measurable (Function.uncurry cut) := by
  change Measurable (fun p : (ℝ × ℝ) × ℝ =>
    ((if p.1.1 ≤ p.2 then (1:ℝ) else 0) - (if p.1.2 ≤ p.2 then 1 else 0))^2)
  exact ((Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst)
    measurable_snd) measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_le (measurable_snd.comp measurable_fst)
    measurable_snd) measurable_const measurable_const)).pow_const 2


variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

noncomputable def cdfValue (t : ℝ) : ℝ := ∫ x, step t x ∂μ

noncomputable def meanDist : ℝ := ∫ p : ℝ × ℝ, |p.1 - p.2| ∂μ.prod ν

theorem step_integrable (t : ℝ) : Integrable (step t) μ := by
  have he : step t = (Iic t).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [step, Set.indicator, mem_Iic]
  rw [he]
  exact (integrable_const 1).indicator measurableSet_Iic

theorem step_sq (t x : ℝ) : (step t x)^2 = step t x := by
  unfold step
  split <;> norm_num

theorem cut_slice (t : ℝ) :
    (∫ p, cut p t ∂μ.prod ν) = cdfValue μ t + cdfValue ν t -
      2 * cdfValue μ t * cdfValue ν t := by
  have he : (fun p : ℝ × ℝ => cut p t) =
      fun p => step t p.1 + step t p.2 - 2 * (step t p.1 * step t p.2) := by
    funext p
    unfold cut
    nlinarith [step_sq t p.1, step_sq t p.2]
  have hf := step_integrable μ t
  have hg := step_integrable ν t
  have hp : Integrable (fun p : ℝ × ℝ => step t p.1 * step t p.2) (μ.prod ν) :=
    hf.mul_prod hg
  rw [he]
  have hfg : Integrable (fun p : ℝ × ℝ => step t p.1 + step t p.2) (μ.prod ν) :=
    (hf.comp_fst ν).add (hg.comp_snd μ)
  rw [integral_sub hfg (hp.const_mul 2),
    integral_add (show Integrable (fun p : ℝ × ℝ => step t p.1) (μ.prod ν) from hf.comp_fst ν)
      (show Integrable (fun p : ℝ × ℝ => step t p.2) (μ.prod ν) from hg.comp_snd μ),
    integral_const_mul, integral_prod_mul]
  rw [integral_prod _ (hf.comp_fst ν), integral_prod _ (hg.comp_snd μ)]
  simp [cdfValue, mul_assoc]

theorem meanDist_as_cut
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    Integrable (fun t => ∫ p, cut p t ∂μ.prod ν) ∧
      meanDist μ ν = ∫ t, ∫ p, cut p t ∂μ.prod ν := by
  have hi : Integrable (Function.uncurry cut) ((μ.prod ν).prod volume) := by
    apply (integrable_prod_iff measurable_cut.aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall (fun p => (cut_integrable_and_integral p.1 p.2).1)
    · have hn : (fun p : ℝ × ℝ => ∫ t, ‖cut p t‖) =
          (fun p : ℝ × ℝ => ‖p.1 - p.2‖) := by
        funext p
        simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (step _ _ - step _ _)), cut]
        exact (cut_integrable_and_integral p.1 p.2).2
      change Integrable (fun p : ℝ × ℝ => ∫ t, ‖cut p t‖) (μ.prod ν)
      rw [hn]
      exact ((hμ.comp_fst ν).sub (hν.comp_snd μ)).norm
  constructor
  · exact hi.integral_prod_right
  · rw [← integral_integral_swap hi]
    unfold meanDist
    congr 1
    funext p
    exact (cut_integrable_and_integral p.1 p.2).2.symm

theorem real_distance_negative_type
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    meanDist μ μ + meanDist ν ν ≤ 2 * meanDist μ ν := by
  obtain ⟨h₁, e₁⟩ := meanDist_as_cut μ μ hμ hμ
  obtain ⟨h₂, e₂⟩ := meanDist_as_cut ν ν hν hν
  obtain ⟨h₃, e₃⟩ := meanDist_as_cut μ ν hμ hν
  rw [e₁,e₂,e₃, ← integral_add h₁ h₂, ← integral_const_mul]
  apply integral_mono (h₁.add h₂) (h₃.const_mul 2)
  intro t
  change (∫ p, cut p t ∂μ.prod μ) + (∫ p, cut p t ∂ν.prod ν) ≤
    2 * ∫ p, cut p t ∂μ.prod ν
  rw [cut_slice μ μ, cut_slice ν ν, cut_slice μ ν]
  nlinarith [sq_nonneg (cdfValue μ t - cdfValue ν t)]


theorem real_distance_identity
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    (Integrable (fun t => (cdfValue μ t - cdfValue ν t)^2)) ∧
    meanDist μ μ + meanDist ν ν - 2 * meanDist μ ν =
      -2 * ∫ t, (cdfValue μ t - cdfValue ν t)^2 := by
  obtain ⟨h₁, e₁⟩ := meanDist_as_cut μ μ hμ hμ
  obtain ⟨h₂, e₂⟩ := meanDist_as_cut ν ν hν hν
  obtain ⟨h₃, e₃⟩ := meanDist_as_cut μ ν hμ hν
  have hsum := (h₁.add h₂).sub (h₃.const_mul 2)
  have he (t : ℝ) :
      (∫ p, cut p t ∂μ.prod μ) + (∫ p, cut p t ∂ν.prod ν) -
        2 * (∫ p, cut p t ∂μ.prod ν) =
        -2 * (cdfValue μ t - cdfValue ν t)^2 := by
    rw [cut_slice μ μ, cut_slice ν ν, cut_slice μ ν]
    ring
  have hE : Integrable (fun t => -2 * (cdfValue μ t - cdfValue ν t)^2) :=
    hsum.congr (Filter.Eventually.of_forall he)
  constructor
  · have h := hE.const_mul (- (1/2 : ℝ))
    convert h using 1
    ext t
    ring
  · rw [e₁, e₂, e₃, ← integral_const_mul, ← integral_add h₁ h₂]
    have hadd : Integrable (fun t => (∫ p, cut p t ∂μ.prod μ) +
          (∫ p, cut p t ∂ν.prod ν)) := h₁.add h₂
    rw [← integral_sub hadd (h₃.const_mul 2), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall he)

section Projection
variable {X : Type*} [MeasurableSpace X]
variable (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def projectedMean (f : X → ℝ) : ℝ :=
  ∫ p : X × X, |f p.1 - f p.2| ∂α.prod β

theorem meanDist_map (f : X → ℝ) (hf : Measurable f) :
    meanDist (α.map f) (β.map f) = projectedMean α β f := by
  unfold meanDist projectedMean
  rw [Measure.map_prod_map α β hf hf]
  exact integral_map (hf.prodMap hf).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun p : ℝ × ℝ => |p.1-p.2|)
      ((α.prod β).map (Prod.map f f)))

theorem projected_negative_type (f : X → ℝ) (hf : Measurable f)
    (ha : Integrable f α) (hb : Integrable f β) :
    projectedMean α α f + projectedMean β β f ≤ 2 * projectedMean α β f := by
  let : IsProbabilityMeasure (α.map f) := α.isProbabilityMeasure_map hf.aemeasurable
  let : IsProbabilityMeasure (β.map f) := β.isProbabilityMeasure_map hf.aemeasurable
  have ha' : Integrable (fun x : ℝ => x) (α.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 ha
  have hb' : Integrable (fun x : ℝ => x) (β.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 hb
  simpa only [meanDist_map _ _ f hf] using
    real_distance_negative_type (α.map f) (β.map f) ha' hb'

end Projection


section Plane

open Real

noncomputable def planarProjection (t : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos t + z.im * Real.sin t

theorem planarProjection_repr (t : ℝ) (z : ℂ) :
    planarProjection t z = ‖z‖ * Real.cos (t - z.arg) := by
  rw [planarProjection, Real.cos_sub, mul_add]
  calc
    _ = (‖z‖ * Real.cos z.arg) * Real.cos t + (‖z‖ * Real.sin z.arg) * Real.sin t := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    _ = _ := by ring

theorem planarProjection_le (t : ℝ) (z : ℂ) :
    |planarProjection t z| ≤ ‖z‖ := by
  rw [planarProjection_repr, abs_mul, abs_of_nonneg (norm_nonneg z)]
  exact mul_le_of_le_one_right (norm_nonneg z) (Real.abs_cos_le_one _)

theorem planarProjection_sub (t : ℝ) (z w : ℂ) :
    planarProjection t z - planarProjection t w = planarProjection t (z-w) := by
  simp [planarProjection, Complex.sub_re, Complex.sub_im]
  ring

theorem cos_abs_integral :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos t|) = 2 := by
  rw [intervalIntegral.integral_congr (g := Real.cos)]
  · norm_num [integral_cos]
  · intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ht)

theorem planarProjection_integral (z : ℂ) :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2), |planarProjection t z|) = 2 * ‖z‖ := by
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) Real.pi := by
    intro t
    simp [Real.cos_add_pi]
  simp_rw [planarProjection_repr, abs_mul, abs_of_nonneg (norm_nonneg z)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => |Real.cos x|)]
  have h := hp.intervalIntegral_add_eq (-(Real.pi/2)-z.arg) (-(Real.pi/2))
  rw [show -(Real.pi/2)-z.arg+Real.pi = Real.pi/2-z.arg by ring,
    show -(Real.pi/2)+Real.pi = Real.pi/2 by ring, cos_abs_integral] at h
  rw [h, mul_comm]


noncomputable def angleMeasure : Measure ℝ :=
  volume.restrict (Ioc (-(Real.pi/2)) (Real.pi/2))

instance : IsFiniteMeasure angleMeasure := ⟨by
  unfold angleMeasure
  rw [Measure.restrict_apply_univ]
  exact measure_Ioc_lt_top⟩

variable (α β : Measure ℂ) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def planarMean : ℝ :=
  ∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ∂α.prod β

theorem planarMean_projection
    (ha : Integrable (fun z : ℂ => ‖z‖) α)
    (hb : Integrable (fun z : ℂ => ‖z‖) β) :
    Integrable (fun t => projectedMean α β (planarProjection t)) angleMeasure ∧
      2 * planarMean α β = ∫ t, projectedMean α β (planarProjection t) ∂angleMeasure := by
  have hmeas : Measurable (Function.uncurry (fun (p : ℂ × ℂ) (t : ℝ) =>
        |planarProjection t (p.1 - p.2)|)) := by
    unfold Function.uncurry planarProjection
    fun_prop
  have hh : Integrable (Function.uncurry (fun (p : ℂ × ℂ) (t : ℝ) =>
        |planarProjection t (p.1 - p.2)|)) ((α.prod β).prod angleMeasure) := by
    have hs := ((ha.comp_fst β).add (hb.comp_snd α)).comp_fst angleMeasure
    apply hs.mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      change ‖|planarProjection p.2 (p.1.1 - p.1.2)|‖ ≤ ‖p.1.1‖ + ‖p.1.2‖
      rw [Real.norm_eq_abs, abs_abs]
      exact (planarProjection_le _ _).trans (norm_sub_le _ _)
  have hi (z : ℂ) : (∫ t, |planarProjection t z| ∂angleMeasure) = 2 * ‖z‖ := by
    unfold angleMeasure
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact planarProjection_integral z
  have hread (t : ℝ) :
      (∫ p : ℂ × ℂ, |planarProjection t (p.1 - p.2)| ∂α.prod β) =
        projectedMean α β (planarProjection t) := by
    unfold projectedMean
    simp_rw [planarProjection_sub]
  constructor
  · exact hh.integral_prod_right.congr (Filter.Eventually.of_forall hread)
  · calc
      _ = ∫ p : ℂ × ℂ, 2 * ‖p.1 - p.2‖ ∂α.prod β := (integral_const_mul _ _).symm
      _ = ∫ p : ℂ × ℂ, ∫ t, |planarProjection t (p.1 - p.2)| ∂angleMeasure ∂α.prod β :=
        integral_congr_ae (Filter.Eventually.of_forall (fun p => (hi _).symm))
      _ = ∫ t, ∫ p : ℂ × ℂ, |planarProjection t (p.1 - p.2)| ∂α.prod β ∂angleMeasure :=
        integral_integral_swap hh
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hread)

theorem complex_distance_negative_type
    (ha : Integrable (fun z : ℂ => ‖z‖) α)
    (hb : Integrable (fun z : ℂ => ‖z‖) β) :
    planarMean α α + planarMean β β ≤ 2 * planarMean α β := by
  obtain ⟨h₁,e₁⟩ := planarMean_projection α α ha ha
  obtain ⟨h₂,e₂⟩ := planarMean_projection β β hb hb
  obtain ⟨h₃,e₃⟩ := planarMean_projection α β ha hb
  have hle : (∫ t, projectedMean α α (planarProjection t) ∂angleMeasure) +
      (∫ t, projectedMean β β (planarProjection t) ∂angleMeasure) ≤
      2 * (∫ t, projectedMean α β (planarProjection t) ∂angleMeasure) := by
    rw [← integral_add h₁ h₂, ← integral_const_mul]
    apply integral_mono (h₁.add h₂) (h₃.const_mul 2)
    intro t
    have hmeas : Measurable (planarProjection t) := by
      unfold planarProjection
      fun_prop
    have hp : ∀ (γ : Measure ℂ), Integrable (fun z : ℂ => ‖z‖) γ →
        Integrable (planarProjection t) γ := fun γ hγ =>
      hγ.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (by
        intro z
        rw [Real.norm_eq_abs]
        exact planarProjection_le t z))
    exact projected_negative_type α β (planarProjection t) hmeas (hp α ha) (hp β hb)
  rw [← e₁, ← e₂, ← e₃] at hle
  linarith

end Plane

section Euclidean

open ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable def gaussianAbsMean : ℝ :=
  ∫ a : ℝ, |a| ∂(gaussianReal 0 1)

theorem gaussianAbsMean_pos : 0 < gaussianAbsMean := by
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using (IsGaussian.integrable_id
      (μ := gaussianReal 0 1)).norm
  have hn : 0 ≤ gaussianAbsMean := integral_nonneg (fun x => abs_nonneg x)
  by_contra! h
  have hz : gaussianAbsMean = 0 := h.antisymm hn
  have he : (fun x : ℝ => |x|) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hi).1 hz
  have hm : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : NNReal) ≠ 0) (by simp)
  have hne : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ 0 := by
    rwa [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {0} by ext; simp]
  have : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), False := by
    filter_upwards [he, hne] with x hx hnx
    exact hnx (abs_eq_zero.mp hx)
  have hzμ : gaussianReal 0 1 = 0 := by simpa using this
  exact IsProbabilityMeasure.ne_zero _ hzμ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inner_gaussian_integral (x : E) :
    (∫ z : E, |⟪z,x⟫| ∂(stdGaussian E)) = gaussianAbsMean * ‖x‖ := by
  let L := innerSL ℝ x
  have hm : (stdGaussian E).map L =
      (gaussianReal 0 1).map (fun a : ℝ => ‖x‖ * a) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul]
    simp [L, innerSL_apply_norm, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  calc
    _ = ∫ z : E, |L z| ∂(stdGaussian E) := by
      simp_rw [L, innerSL_apply_apply, real_inner_comm]
    _ = ∫ a : ℝ, |a| ∂((stdGaussian E).map L) := by
      rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    _ = ∫ a : ℝ, |‖x‖ * a| ∂(gaussianReal 0 1) := by
      rw [hm, integral_map (by fun_prop) (by fun_prop)]
    _ = _ := by
      simp_rw [abs_mul, abs_of_nonneg (norm_nonneg x), integral_const_mul]
      exact mul_comm ‖x‖ gaussianAbsMean

variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def innerSpaceMean : ℝ :=
  ∫ p : E × E, ‖p.1 - p.2‖ ∂α.prod β

theorem innerSpace_projection
    (ha : Integrable (fun z : E => ‖z‖) α)
    (hb : Integrable (fun z : E => ‖z‖) β) :
    Integrable (fun t => projectedMean α β (fun x => ⟪t,x⟫)) (stdGaussian E) ∧
      gaussianAbsMean * innerSpaceMean α β =
        ∫ t, projectedMean α β (fun x => ⟪t,x⟫) ∂(stdGaussian E) := by
  let k (p : E × E) (z : E) := |⟪z,p.1-p.2⟫|
  have hmeas : Measurable (Function.uncurry k) := by
    unfold Function.uncurry k
    fun_prop
  have hg : Integrable (fun z : E => ‖z‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  have hs : Integrable (fun p : E × E => ‖p.1‖ + ‖p.2‖) (α.prod β) :=
    (ha.comp_fst β).add (hb.comp_snd α)
  have hh : Integrable (Function.uncurry k) ((α.prod β).prod (stdGaussian E)) := by
    apply (hs.mul_prod hg).mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      change ‖|⟪p.2,p.1.1 - p.1.2⟫|‖ ≤ (‖p.1.1‖ + ‖p.1.2‖) * ‖p.2‖
      rw [Real.norm_eq_abs, abs_abs, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
  have hread (t : E) :
      (∫ p : E × E, k p t ∂α.prod β) =
        projectedMean α β (fun x => ⟪t,x⟫) := by
    unfold projectedMean k
    simp_rw [inner_sub_right]
  constructor
  · exact hh.integral_prod_right.congr (Filter.Eventually.of_forall hread)
  · calc
      _ = ∫ p : E × E, gaussianAbsMean * ‖p.1 - p.2‖ ∂α.prod β :=
        (integral_const_mul _ _).symm
      _ = ∫ p : E × E, ∫ t, k p t ∂(stdGaussian E) ∂α.prod β :=
        integral_congr_ae (Filter.Eventually.of_forall (fun p => (inner_gaussian_integral _).symm))
      _ = ∫ t, ∫ p : E × E, k p t ∂α.prod β ∂(stdGaussian E) :=
        integral_integral_swap hh
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hread)

theorem inner_space_distance_negative_type
    (ha : Integrable (fun z : E => ‖z‖) α)
    (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean α α + innerSpaceMean β β ≤ 2 * innerSpaceMean α β := by
  obtain ⟨h₁,e₁⟩ := innerSpace_projection α α ha ha
  obtain ⟨h₂,e₂⟩ := innerSpace_projection β β hb hb
  obtain ⟨h₃,e₃⟩ := innerSpace_projection α β ha hb
  have hle : (∫ t, projectedMean α α (fun x => ⟪t,x⟫) ∂(stdGaussian E)) +
      (∫ t, projectedMean β β (fun x => ⟪t,x⟫) ∂(stdGaussian E)) ≤
      2 * (∫ t, projectedMean α β (fun x => ⟪t,x⟫) ∂(stdGaussian E)) := by
    rw [← integral_add h₁ h₂, ← integral_const_mul]
    apply integral_mono (h₁.add h₂) (h₃.const_mul 2)
    intro t
    have hm : Measurable (fun x : E => ⟪t,x⟫) := by fun_prop
    have hp : ∀ (γ : Measure E), Integrable (fun z : E => ‖z‖) γ →
        Integrable (fun x : E => ⟪t,x⟫) γ := fun γ hγ =>
      (hγ.const_mul ‖t‖).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (by
        intro z
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _))
    exact projected_negative_type α β _ hm (hp α ha) (hp β hb)
  rw [← e₁, ← e₂, ← e₃] at hle
  exact le_of_mul_le_mul_left (by linarith : gaussianAbsMean *
    (innerSpaceMean α α + innerSpaceMean β β) ≤ gaussianAbsMean *
      (2 * innerSpaceMean α β)) gaussianAbsMean_pos

end Euclidean


section StrictReal
open ProbabilityTheory

theorem cdfValue_eq_cdf (t : ℝ) : cdfValue μ t = cdf μ t := by
  have he : step t = (Iic t).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [step, Set.indicator, mem_Iic]
  rw [cdfValue, he, integral_indicator measurableSet_Iic, setIntegral_const, cdf_eq_real]
  simp

theorem real_distance_eq_iff
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    meanDist μ μ + meanDist ν ν = 2 * meanDist μ ν ↔ μ = ν := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨hi, he⟩ := real_distance_identity μ ν hμ hν
    have hz : (∫ t, (cdfValue μ t - cdfValue ν t)^2) = 0 := by linarith
    have hae : (fun t => (cdfValue μ t - cdfValue ν t)^2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 hz
    have hd : Dense {t | cdf μ t = cdf ν t} := Measure.dense_of_ae (μ := volume) (by
      filter_upwards [hae] with t ht
      change (cdfValue μ t - cdfValue ν t)^2 = 0 at ht
      rw [cdfValue_eq_cdf μ, cdfValue_eq_cdf ν] at ht
      nlinarith)
    have hfun : cdf μ = cdf ν := by
      ext t
      let S := {x | cdf μ x = cdf ν x} ∩ Ici t
      have hcl : t ∈ closure S := by
        refine Metric.mem_closure_iff.mpr fun ε hε => ?_
        obtain ⟨y, hy, hye⟩ := hd.exists_mem_open (U := Ioo t (t+ε))
          isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
        refine ⟨y, ⟨hy, hye.1.le⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hye.1.le)]
        linarith [hye.2]
      have hct : ContinuousWithinAt (fun x => cdf μ x - cdf ν x) S t :=
        (((cdf μ).right_continuous t).sub ((cdf ν).right_continuous t)).mono inter_subset_right
      have hzero := hct.mem_closure hcl (t := ({0} : Set ℝ)) (fun x hx => by
        exact Set.mem_singleton_iff.mpr (sub_eq_zero.mpr hx.1))
      simpa [sub_eq_zero] using hzero
    rw [← measure_cdf μ, ← measure_cdf ν, hfun]
  · rintro rfl
    ring

end StrictReal


section StrictEuclidean

open ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem standardGaussian_openPositive : (stdGaussian E).IsOpenPosMeasure := by
  let G := gaussianReal 0 1
  let _ : G.IsOpenPosMeasure := by
    constructor
    intro U hU hne h0
    exact hU.measure_ne_zero volume hne
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h0)
  let b := stdOrthonormalBasis ℝ E
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  apply Continuous.isOpenPosMeasure_map (μ := Measure.pi (fun _ : Fin (Module.finrank ℝ E) => G))
  · fun_prop
  · intro x
    exact ⟨fun i => b.repr x i, b.sum_repr x⟩

variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem projected_eq_imp_map_eq (f : E → ℝ) (hf : Measurable f)
    (ha : Integrable f α) (hb : Integrable f β)
    (he : projectedMean α α f + projectedMean β β f = 2 * projectedMean α β f) :
    α.map f = β.map f := by
  let : IsProbabilityMeasure (α.map f) := α.isProbabilityMeasure_map hf.aemeasurable
  let : IsProbabilityMeasure (β.map f) := β.isProbabilityMeasure_map hf.aemeasurable
  have ha' : Integrable (fun x : ℝ => x) (α.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 ha
  have hb' : Integrable (fun x : ℝ => x) (β.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 hb
  apply (real_distance_eq_iff (α.map f) (β.map f) ha' hb').1
  simpa only [meanDist_map _ _ f hf] using he

theorem charFun_inner_map (γ : Measure E) (t : E) :
    charFun (γ.map (fun x => ⟪t,x⟫)) 1 = charFun γ t := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [real_inner_comm t x]

theorem inner_space_distance_eq_iff
    (ha : Integrable (fun z : E => ‖z‖) α)
    (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean α α + innerSpaceMean β β = 2 * innerSpaceMean α β ↔ α = β := by
  refine ⟨?_, ?_⟩
  · intro he
    let f (t : E) (x : E) := ⟪t,x⟫
    let g (t : E) := 2 * projectedMean α β (f t) -
      (projectedMean α α (f t) + projectedMean β β (f t))
    obtain ⟨h₁,e₁⟩ := innerSpace_projection α α ha ha
    obtain ⟨h₂,e₂⟩ := innerSpace_projection β β hb hb
    obtain ⟨h₃,e₃⟩ := innerSpace_projection α β ha hb
    have h12 : Integrable (fun t => projectedMean α α (f t) + projectedMean β β (f t))
        (stdGaussian E) := h₁.add h₂
    have hi : Integrable g (stdGaussian E) := (h₃.const_mul 2).sub h12
    have hm (t : E) : Measurable (f t) := by unfold f; fun_prop
    have hp (t : E) (γ : Measure E) (hγ : Integrable (fun z : E => ‖z‖) γ) :
        Integrable (f t) γ := (hγ.const_mul ‖t‖).mono' (hm t).aestronglyMeasurable
          (Filter.Eventually.of_forall (by
            intro z
            change ‖⟪t,z⟫‖ ≤ _
            rw [Real.norm_eq_abs]
            exact abs_real_inner_le_norm _ _))
    have hn (t : E) : 0 ≤ g t :=
      sub_nonneg.mpr (projected_negative_type α β (f t) (hm t) (hp t α ha) (hp t β hb))
    have hz : ∫ t, g t ∂(stdGaussian E) = 0 := by
      unfold g
      rw [integral_sub (h₃.const_mul 2) h12, integral_add h₁ h₂, integral_const_mul,
        ← e₁, ← e₂, ← e₃]
      linarith [congrArg (gaussianAbsMean * ·) he]
    have heq := (integral_eq_zero_iff_of_nonneg hn hi).1 hz
    have hae : charFun α =ᵐ[stdGaussian E] charFun β := by
      filter_upwards [heq] with t ht
      have hmap := projected_eq_imp_map_eq α β (f t) (hm t) (hp t α ha) (hp t β hb)
        (by
          change 2 * projectedMean α β (f t) -
            (projectedMean α α (f t) + projectedMean β β (f t)) = 0 at ht
          linarith)
      have hc := congrArg (fun γ => charFun γ (1 : ℝ)) hmap
      simpa only [f, charFun_inner_map] using hc
    let _ : (stdGaussian E).IsOpenPosMeasure := standardGaussian_openPositive
    exact Measure.ext_of_charFun
      (Measure.eq_of_ae_eq hae continuous_charFun continuous_charFun)
  · rintro rfl
    ring

end StrictEuclidean


section Deficit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def distancePotential (β : Measure E) (x : E) : ℝ :=
  ∫ y, ‖x - y‖ ∂β

theorem potential_integral
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    (∫ x, distancePotential β x ∂α) = innerSpaceMean α β := by
  have hInt : Integrable (fun p : E × E => ‖p.1 - p.2‖) (α.prod β) :=
    ((ha.comp_fst β).add (hb.comp_snd α)).mono'
      (by fun_prop) (Filter.Eventually.of_forall (by
        intro p
        change ‖‖p.1 - p.2‖‖ ≤ _
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _))
  exact integral_integral hInt

theorem distance_mean_deficit
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean α α - innerSpaceMean β β ≤
      2 * ((∫ x, distancePotential β x ∂α) - (∫ x, distancePotential β x ∂β)) := by
  rw [potential_integral α β ha hb, potential_integral β β hb hb]
  linarith [inner_space_distance_negative_type α β ha hb]

theorem distance_mean_deficit_strict
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β)
    (hne : α ≠ β) :
    innerSpaceMean α α - innerSpaceMean β β <
      2 * ((∫ x, distancePotential β x ∂α) - (∫ x, distancePotential β x ∂β)) := by
  rw [potential_integral α β ha hb, potential_integral β β hb hb]
  have hs := lt_of_le_of_ne (inner_space_distance_negative_type α β ha hb)
    (fun h => hne ((inner_space_distance_eq_iff α β ha hb).1 h))
  linarith

end Deficit


section Midpoint

variable {X : Type*} [MeasurableSpace X]

noncomputable def midpointLaw (α β : Measure X) : Measure X :=
  (2 : ℝ≥0∞)⁻¹ • (α + β)

instance midpointLaw_isProbability (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    IsProbabilityMeasure (midpointLaw α β) := ⟨by
  simp [midpointLaw]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

theorem integrable_midpointLaw {Y : Type*} [NormedAddCommGroup Y] {f : X → Y}
    {α β : Measure X} (ha : Integrable f α) (hb : Integrable f β) :
    Integrable f (midpointLaw α β) :=
  (ha.add_measure hb).smul_measure (by norm_num)

theorem integral_midpointLaw {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {α β : Measure X} (ha : Integrable f α) (hb : Integrable f β) :
    (∫ x, f x ∂(midpointLaw α β)) = (2 : ℝ)⁻¹ • ((∫ x, f x ∂α) + (∫ x, f x ∂β)) := by
  rw [midpointLaw, integral_smul_measure, integral_add_measure ha hb]
  norm_num

end Midpoint

section MidpointEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

theorem integrable_potential_slice (x : E) (ha : Integrable (fun z : E => ‖z‖) α) :
    Integrable (fun y => ‖x-y‖) α := by
  apply ((integrable_const ‖x‖).add ha).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun y => by
    change ‖‖x-y‖‖ ≤ ‖x‖ + ‖y‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _

theorem integrable_distancePotential
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    Integrable (distancePotential β) α := by
  have hInt : Integrable (fun p : E × E => ‖p.1 - p.2‖) (α.prod β) :=
    ((ha.comp_fst β).add (hb.comp_snd α)).mono'
      (by fun_prop) (Filter.Eventually.of_forall (by
        intro p
        change ‖‖p.1 - p.2‖‖ ≤ _
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _))
  exact hInt.integral_prod_left

omit [BorelSpace E] in
theorem innerSpaceMean_symm : innerSpaceMean α β = innerSpaceMean β α := by
  unfold innerSpaceMean
  rw [← integral_prod_swap]
  simp [norm_sub_rev]

theorem midpoint_mean_formula
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean (midpointLaw α β) (midpointLaw α β) =
      (innerSpaceMean α α + 2 * innerSpaceMean α β + innerSpaceMean β β)/4 := by
  let m := midpointLaw α β
  have hm : Integrable (fun z : E => ‖z‖) m := integrable_midpointLaw ha hb
  change innerSpaceMean m m = _
  rw [← potential_integral m m hm hm]
  have hP (x : E) :
      distancePotential m x = (2 : ℝ)⁻¹ * (distancePotential α x + distancePotential β x) := by
    exact integral_midpointLaw (integrable_potential_slice α x ha)
      (integrable_potential_slice β x hb)
  simp_rw [hP]
  rw [integral_const_mul, integral_add (integrable_distancePotential m α hm ha)
    (integrable_distancePotential m β hm hb)]
  rw [show (∫ x, distancePotential α x ∂m) = (2 : ℝ)⁻¹ *
      ((∫ x, distancePotential α x ∂α) + (∫ x, distancePotential α x ∂β)) from
      integral_midpointLaw (integrable_distancePotential α α ha ha)
        (integrable_distancePotential β α hb ha),
    show (∫ x, distancePotential β x ∂m) = (2 : ℝ)⁻¹ *
      ((∫ x, distancePotential β x ∂α) + (∫ x, distancePotential β x ∂β)) from
      integral_midpointLaw (integrable_distancePotential α β ha hb)
        (integrable_distancePotential β β hb hb)]
  rw [potential_integral α α ha ha, potential_integral β α hb ha,
    potential_integral α β ha hb, potential_integral β β hb hb,
    innerSpaceMean_symm β α]
  ring

theorem strict_midpoint_mean
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β)
    (hne : α ≠ β) :
    (innerSpaceMean α α + innerSpaceMean β β) / 2 <
      innerSpaceMean (midpointLaw α β) (midpointLaw α β) := by
  rw [midpoint_mean_formula α β ha hb]
  have hs := lt_of_le_of_ne (inner_space_distance_negative_type α β ha hb)
    (fun h => hne ((inner_space_distance_eq_iff α β ha hb).1 h))
  linarith

end MidpointEuclidean


section Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def centeredVarianceObj (μ : Measure E) : ℝ :=
  2 * (∫ z, ‖z‖^2 ∂μ) - (innerSpaceMean μ μ)^2

theorem strict_midpoint_centered_objective (α β : Measure E)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β)
    (ha₂ : Integrable (fun z : E => ‖z‖^2) α) (hb₂ : Integrable (fun z : E => ‖z‖^2) β)
    (he₁ : innerSpaceMean α α = innerSpaceMean β β)
    (he₂ : (∫ z, ‖z‖^2 ∂α) = (∫ z, ‖z‖^2 ∂β))
    (hne : α ≠ β) :
    centeredVarianceObj (midpointLaw α β) < centeredVarianceObj α := by
  have h := strict_midpoint_mean α β ha hb hne
  have hm : 0 ≤ innerSpaceMean α α := integral_nonneg (fun _ => norm_nonneg _)
  have hM : innerSpaceMean α α < innerSpaceMean (midpointLaw α β) (midpointLaw α β) := by
    linarith
  have hsq := sq_lt_sq' (by linarith : -innerSpaceMean
    (midpointLaw α β) (midpointLaw α β) < innerSpaceMean α α) hM
  unfold centeredVarianceObj
  rw [integral_midpointLaw ha₂ hb₂, ← he₂]
  change 2 * ((2 : ℝ)⁻¹ * _) - _ < _
  norm_num
  linarith

theorem innerSpaceMean_isometry_map (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → E) (hf : Isometry f) :
    innerSpaceMean (μ.map f) (μ.map f) = innerSpaceMean μ μ := by
  have hm := hf.continuous.measurable
  unfold innerSpaceMean
  rw [Measure.map_prod_map μ μ hm hm, integral_map (hm.prodMap hm).aemeasurable (by fun_prop)]
  exact integral_congr_ae (Filter.Eventually.of_forall (by
    intro p
    change ‖f p.1 - f p.2‖ = ‖p.1 - p.2‖
    simpa only [dist_eq_norm] using hf.dist_eq p.1 p.2))

theorem rotation_midpoint_improves (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (f : E → E) (hf : Isometry f) (h0 : f 0 = 0)
    (hne : μ.map f ≠ μ) :
    centeredVarianceObj (midpointLaw μ (μ.map f)) < centeredVarianceObj μ := by
  have hm := hf.continuous.measurable
  let : IsProbabilityMeasure (μ.map f) := μ.isProbabilityMeasure_map hm.aemeasurable
  have hnorm (x : E) : ‖f x‖ = ‖x‖ := by
    simpa only [h0, dist_zero_right] using hf.dist_eq x 0
  have hf₁ : Integrable (fun z : E => ‖z‖) (μ.map f) := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    change Integrable (fun z => ‖f z‖) μ
    simp_rw [hnorm]
    exact h₁
  have hf₂ : Integrable (fun z : E => ‖z‖^2) (μ.map f) := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    change Integrable (fun z => ‖f z‖^2) μ
    simp_rw [hnorm]
    exact h₂
  refine strict_midpoint_centered_objective μ (μ.map f) h₁ hf₁ h₂ hf₂
    (innerSpaceMean_isometry_map μ f hf).symm ?_ hne.symm
  rw [integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [hnorm]

/-- Any minimizer of the centered moment objective is invariant under a fixed
origin-preserving isometry, provided the admissible class contains its midpoint
with the image law. No Haar measure is needed. -/
theorem minimizer_invariant_of_midpoint (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (admissible : Measure E → Prop)
    (hmin : ∀ ν, admissible ν → centeredVarianceObj μ ≤ centeredVarianceObj ν)
    (f : E → E) (hf : Isometry f) (h0 : f 0 = 0)
    (hmid : admissible (midpointLaw μ (μ.map f))) :
    μ.map f = μ := by
  by_contra h
  exact (not_lt_of_ge (hmin _ hmid)) (rotation_midpoint_improves μ h₁ h₂ f hf h0 h)


open scoped RealInnerProductSpace in
theorem centered_pair_square (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (hc : (∫ z : E, z ∂μ) = 0) :
    (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) = 2 * (∫ z, ‖z‖^2 ∂μ) := by
  have hid : Integrable (fun z : E => z) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 h₁
  have hi : Integrable (fun p : E × E => ⟪p.1,p.2⟫) (μ.prod μ) :=
    (h₁.mul_prod h₁).mono' (by fun_prop) (Filter.Eventually.of_forall (by
      intro p
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _))
  have hz : (∫ p : E × E, ⟪p.1,p.2⟫ ∂μ.prod μ) = 0 := by
    rw [integral_prod _ hi]
    have he (x : E) : (∫ y : E, ⟪x,y⟫ ∂μ) = 0 := by
      simpa [innerSL_apply_apply, hc] using (innerSL ℝ x).integral_comp_comm hid
    simp_rw [he, integral_zero]
  have hs : Integrable (fun p : E × E => ‖p.1‖^2 - 2*⟪p.1,p.2⟫) (μ.prod μ) :=
    (h₂.comp_fst μ).sub (hi.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add hs (h₂.comp_snd μ)]
  rw [integral_sub (show Integrable (fun p : E × E => ‖p.1‖^2) (μ.prod μ)
    from h₂.comp_fst μ) (hi.const_mul 2), integral_const_mul, hz]
  rw [integral_prod _ (h₂.comp_fst μ), integral_prod _ (h₂.comp_snd μ)]
  simp
  ring

theorem centered_objective_eq_pair_variance (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (hc : (∫ z : E, z ∂μ) = 0) :
    centeredVarianceObj μ =
      (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) - (innerSpaceMean μ μ)^2 := by
  rw [centeredVarianceObj, centered_pair_square μ h₁ h₂ hc]

end Rotation


section Capped

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure CenteredCappedLaw (c : ℝ≥0∞) (μ : Measure E) : Prop where
  probability : IsProbabilityMeasure μ
  cap : μ ≤ c • (volume : Measure E)
  h₂ : Integrable (fun z : E => ‖z‖^2) μ
  centered : (∫ z : E, z ∂μ) = 0

theorem CenteredCappedLaw.firstMoment {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) : Integrable (fun z : E => ‖z‖) μ := by
  let := h.probability
  apply ((integrable_const (1:ℝ)).add h.h₂).mono' (by fun_prop)
  exact Filter.Eventually.of_forall (by
    intro z
    change ‖‖z‖‖ ≤ 1 + ‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg z)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)])

theorem CenteredCappedLaw.midpoint {c : ℝ≥0∞} {α β : Measure E}
    (ha : CenteredCappedLaw c α) (hb : CenteredCappedLaw c β) :
    CenteredCappedLaw c (midpointLaw α β) := by
  let := ha.probability
  let := hb.probability
  refine ⟨inferInstance, ?_, integrable_midpointLaw ha.h₂ hb.h₂, ?_⟩
  · apply Measure.le_iff.2
    intro s hs
    simp only [midpointLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    calc
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((c * volume s) + (c * volume s)) := by
        gcongr
        · exact Measure.le_iff.1 ha.cap s hs
        · exact Measure.le_iff.1 hb.cap s hs
      _ = _ := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · have ha' : Integrable (fun z : E => z) α :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 ha.firstMoment
    have hb' : Integrable (fun z : E => z) β :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 hb.firstMoment
    rw [integral_midpointLaw ha' hb', ha.centered, hb.centered, add_zero, smul_zero]

theorem CenteredCappedLaw.rotate {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) (L : E ≃ₗᵢ[ℝ] E) :
    CenteredCappedLaw c (μ.map L) := by
  let := h.probability
  have hm := L.continuous.measurable
  refine ⟨μ.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_, ?_⟩
  · calc
      _ ≤ (c • (volume : Measure E)).map L := Measure.map_mono h.cap hm
      _ = _ := by rw [Measure.map_smul, L.measurePreserving.map_eq]
  · apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    change Integrable (fun z => ‖L z‖^2) μ
    simpa only [LinearIsometryEquiv.norm_map] using h.h₂
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    exact (L.toLinearIsometry.integral_comp_comm (fun z : E => z)).trans (by
      rw [h.centered]
      exact map_zero L)

noncomputable def pairDistanceVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) - (innerSpaceMean μ μ)^2

theorem CenteredCappedLaw.objective_eq {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) : centeredVarianceObj μ = pairDistanceVariance μ := by
  let := h.probability
  exact centered_objective_eq_pair_variance μ h.firstMoment h.h₂ h.centered

/-- A minimizer of pair-distance variance among centered Borel probability laws
bounded by a fixed multiple of volume is invariant under every orthogonal
linear transformation. Minimizer existence is not assumed or proved here. -/
theorem pair_variance_minimizer_rotation_invariant {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (L : E ≃ₗᵢ[ℝ] E) :
    μ.map L = μ := by
  let := h.probability
  apply minimizer_invariant_of_midpoint μ h.firstMoment h.h₂
    (CenteredCappedLaw c) (f := (L : E → E)) (hf := L.isometry) (h0 := map_zero L)
  · intro ν hν
    rw [h.objective_eq, hν.objective_eq]
    exact hmin ν hν
  · exact h.midpoint (h.rotate L)

end Capped


section Blend

variable {X : Type*} [MeasurableSpace X]

noncomputable def blendLaw (t : ℝ) (α β : Measure X) : Measure X :=
  ENNReal.ofReal (1-t) • α + ENNReal.ofReal t • β

theorem blendLaw_probability (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsProbabilityMeasure (blendLaw t α β) := ⟨by
  simp [blendLaw]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht') ht]
  simp⟩

theorem integrable_blendLaw {Y : Type*} [NormedAddCommGroup Y] {f : X → Y}
    {α β : Measure X} (t : ℝ) (ha : Integrable f α) (hb : Integrable f β) :
    Integrable f (blendLaw t α β) :=
  (ha.smul_measure ENNReal.ofReal_ne_top).add_measure (hb.smul_measure ENNReal.ofReal_ne_top)

theorem integral_blendLaw {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {α β : Measure X} (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : Integrable f α) (hb : Integrable f β) :
    (∫ x, f x ∂(blendLaw t α β)) =
      (1-t) • (∫ x, f x ∂α) + t • (∫ x, f x ∂β) := by
  rw [blendLaw, integral_add_measure (ha.smul_measure ENNReal.ofReal_ne_top)
    (hb.smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht')]

end Blend

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem CenteredCappedLaw.blend {c : ℝ≥0∞} {α β : Measure E}
    (ha : CenteredCappedLaw c α) (hb : CenteredCappedLaw c β)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    CenteredCappedLaw c (blendLaw t α β) := by
  let := ha.probability
  let := hb.probability
  refine ⟨blendLaw_probability α β t ht ht', ?_, integrable_blendLaw t ha.h₂ hb.h₂, ?_⟩
  · apply Measure.le_iff.2
    intro s hs
    simp only [blendLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    calc
      _ ≤ ENNReal.ofReal (1-t) * (c * volume s) + ENNReal.ofReal t * (c * volume s) := by
        gcongr
        · exact Measure.le_iff.1 ha.cap s hs
        · exact Measure.le_iff.1 hb.cap s hs
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht') ht]
        simp
  · have ha' : Integrable (fun z : E => z) α :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 ha.firstMoment
    have hb' : Integrable (fun z : E => z) β :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 hb.firstMoment
    rw [integral_blendLaw t ht ht' ha' hb', ha.centered, hb.centered]
    simp

theorem blend_mean_formula (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean (blendLaw t α β) (blendLaw t α β) =
      (1-t)^2 * innerSpaceMean α α + 2*t*(1-t)*innerSpaceMean α β +
        t^2 * innerSpaceMean β β := by
  let m := blendLaw t α β
  let : IsProbabilityMeasure m := blendLaw_probability α β t ht ht'
  have hm : Integrable (fun z : E => ‖z‖) m := integrable_blendLaw t ha hb
  change innerSpaceMean m m = _
  rw [← potential_integral m m hm hm]
  have hP (x : E) :
      distancePotential m x = (1-t)*distancePotential α x + t*distancePotential β x :=
    integral_blendLaw t ht ht' (integrable_potential_slice α x ha)
      (integrable_potential_slice β x hb)
  simp_rw [hP]
  rw [integral_add ((integrable_distancePotential m α hm ha).const_mul (1-t))
    ((integrable_distancePotential m β hm hb).const_mul t), integral_const_mul, integral_const_mul]
  rw [show (∫ x, distancePotential α x ∂m) = (1-t) *
      (∫ x, distancePotential α x ∂α) + t * (∫ x, distancePotential α x ∂β) from
      integral_blendLaw t ht ht' (integrable_distancePotential α α ha ha)
        (integrable_distancePotential β α hb ha),
    show (∫ x, distancePotential β x ∂m) = (1-t) *
      (∫ x, distancePotential β x ∂α) + t * (∫ x, distancePotential β x ∂β) from
      integral_blendLaw t ht ht' (integrable_distancePotential α β ha hb)
        (integrable_distancePotential β β hb hb)]
  rw [potential_integral α α ha ha, potential_integral β α hb ha,
    potential_integral α β ha hb, potential_integral β β hb hb,
    innerSpaceMean_symm β α]
  ring


/-- First-order optimality among all centered laws with the same density cap:
the minimizer minimizes the integrated potential-adjusted squared radius. -/
theorem pair_variance_minimizer_first_variation {c : ℝ≥0∞} {α β : Measure E}
    (ha : CenteredCappedLaw c α) (hb : CenteredCappedLaw c β)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance α ≤ pairDistanceVariance ν) :
    (∫ x, (‖x‖^2 - 2 * innerSpaceMean α α * distancePotential α x) ∂α) ≤
      (∫ x, (‖x‖^2 - 2 * innerSpaceMean α α * distancePotential α x) ∂β) := by
  let := ha.probability
  let := hb.probability
  let A := ∫ z, ‖z‖^2 ∂α
  let B := ∫ z, ‖z‖^2 ∂β
  let M := innerSpaceMean α α
  let K := innerSpaceMean α β
  let N := innerSpaceMean β β
  let d := 2*(K-M)
  let e := M-2*K+N
  let g (t : ℝ) := 2*(B-A)-2*M*d - (d^2+2*M*e)*t - 2*d*e*t^2 - e^2*t^3
  have hge (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 0 ≤ g t := by
    have hC := ha.blend hb t ht.le ht'
    have hle := hmin _ hC
    rw [← ha.objective_eq, ← hC.objective_eq] at hle
    have hdiff :
        centeredVarianceObj (blendLaw t α β) - centeredVarianceObj α = t * g t := by
      unfold centeredVarianceObj
      rw [integral_blendLaw t ht.le ht' ha.h₂ hb.h₂,
        blend_mean_formula α β t ht.le ht' ha.firstMoment hb.firstMoment]
      change 2*((1-t)*A+t*B) - ((1-t)^2*M+2*t*(1-t)*K+t^2*N)^2 -
        (2*A-M^2) = t*g t
      dsimp [g, d, e]
      ring
    have hg : 0 ≤ t * g t := hdiff ▸ sub_nonneg.mpr hle
    exact nonneg_of_mul_nonneg_right hg ht
  have hgc : Continuous g := by unfold g; fun_prop
  have hcl : (0:ℝ) ∈ closure (Ioc 0 1) := by
    rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]
    norm_num
  let : Filter.NeBot (𝓝[Ioc (0:ℝ) 1] 0) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hzero : 0 ≤ g 0 :=
    ge_of_tendsto (show ContinuousWithinAt g (Ioc (0:ℝ) 1) 0 from
      hgc.continuousAt.continuousWithinAt)
      (Filter.Eventually.mono self_mem_nhdsWithin (fun t ht => hge t ht.1 ht.2))
  rw [integral_sub ha.h₂ ((integrable_distancePotential α α ha.firstMoment
    ha.firstMoment).const_mul (2 * innerSpaceMean α α)),
    integral_sub hb.h₂ ((integrable_distancePotential β α hb.firstMoment
    ha.firstMoment).const_mul (2 * innerSpaceMean α α)),
    integral_const_mul, integral_const_mul, potential_integral α α ha.firstMoment ha.firstMoment,
    potential_integral β α hb.firstMoment ha.firstMoment, innerSpaceMean_symm β α]
  change A - 2*M*M ≤ B - 2*M*K
  simp [g, d] at hzero
  nlinarith

end FirstVariation

section Bathtub

variable {X : Type*} [MeasurableSpace X]

/-- The unique optimum of the linear cost under the cap `ω` is its
restriction to the sublevel set, whenever that restriction has mass one. -/
theorem capped_linear_cost_bathtub (α ω : Measure X) [IsProbabilityMeasure α]
    (S : Set X) (hS : MeasurableSet S) [IsProbabilityMeasure (ω.restrict S)]
    (hcap : α ≤ ω) (f : X → ℝ) (τ : ℝ)
    (hfa : Integrable f α) (hfs : Integrable f (ω.restrict S))
    (hIn : ∀ x ∈ S, f x ≤ τ) (hOut : ∀ x ∉ S, τ < f x) :
    (∫ x, f x ∂(ω.restrict S)) ≤ (∫ x, f x ∂α) ∧
    ((∫ x, f x ∂α) ≤ (∫ x, f x ∂(ω.restrict S)) → α = ω.restrict S) := by
  let p (x : X) := f x - τ
  have hpA : Integrable p α := hfa.sub (integrable_const τ)
  have hpS : Integrable p (ω.restrict S) := hfs.sub (integrable_const τ)
  have hsplit := integral_add_compl hS hpA
  have hin :
      (∫ x, p x ∂(ω.restrict S)) ≤ (∫ x, p x ∂(α.restrict S)) := by
    have hn : 0 ≤ᵐ[ω.restrict S] fun x => -p x := by
      filter_upwards [ae_restrict_mem (μ := ω) hS] with x hx
      exact neg_nonneg.mpr (sub_nonpos.mpr (hIn x hx))
    have h := integral_mono_measure (Measure.restrict_mono (by rfl) hcap)
      hn hpS.neg
    simpa only [integral_neg, neg_le_neg_iff] using h
  have hout : 0 ≤ᵐ[α.restrict Sᶜ] p := by
    filter_upwards [ae_restrict_mem (μ := α) hS.compl] with x hx
    exact sub_nonneg.mpr (hOut x hx).le
  have h0 := integral_nonneg_of_ae hout
  have hnorm (γ : Measure X) [IsProbabilityMeasure γ] (hf : Integrable f γ) :
      (∫ x, p x ∂γ) = (∫ x, f x ∂γ) - τ := by
    unfold p
    rw [integral_sub hf (integrable_const τ)]
    simp
  have hfA := hnorm α hfa
  have hfS := hnorm (ω.restrict S) hfs
  constructor
  · linarith
  · intro hle
    have hz : (∫ x, p x ∂(α.restrict Sᶜ)) = 0 := by linarith
    have hzae := (integral_eq_zero_iff_of_nonneg_ae hout hpA.restrict).1 hz
    have hfalse : ∀ᵐ x ∂(α.restrict Sᶜ), False := by
      filter_upwards [ae_restrict_mem (μ := α) hS.compl, hzae] with x hx hpx
      change f x - τ = 0 at hpx
      linarith [hOut x hx]
    have hR : α.restrict Sᶜ = 0 := by simpa using hfalse
    have hnull : α (Sᶜ) = 0 := by
      simpa using
        congrArg (fun γ : Measure X => γ univ) hR
    have hae : ∀ᵐ x ∂α, x ∈ S := by rwa [ae_iff]
    have hr : α.restrict S = α := Measure.restrict_eq_self_of_ae_mem hae
    apply Measure.eq_of_le_of_isProbabilityMeasure
    rw [← hr]
    exact Measure.restrict_mono (by rfl) hcap

end Bathtub

section SymmetricThreshold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem symmetric_cap_restrict_feasible
    (c : ℝ≥0∞) (S : Set E) (hS : MeasurableSet S) (R : ℝ)
    (hBound : ∀ x ∈ S, ‖x‖ ≤ R) (hSymm : ∀ x : E, -x ∈ S ↔ x ∈ S)
    (hMass : (c • (volume : Measure E)) S = 1) :
    CenteredCappedLaw c ((c • (volume : Measure E)).restrict S) := by
  let ω := c • (volume : Measure E)
  let μ := ω.restrict S
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rwa [Measure.restrict_apply_univ]⟩
  have hInt₂ : Integrable (fun x : E => ‖x‖^2) μ := by
    apply (integrable_const (R^2)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := ω) hS] with x hx
    change ‖‖x‖^2‖ ≤ R^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg x) (hBound x hx) _
  refine ⟨inferInstance, Measure.restrict_le_self, hInt₂, ?_⟩
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hm := L.continuous.measurable
  have hInv : ω.map L = ω := by unfold ω; rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hInvμ : μ.map L = μ := by
    apply Measure.ext
    intro U hU
    rw [Measure.map_apply hm hU]
    change ω.restrict S (L ⁻¹' U) = ω.restrict S U
    rw [Measure.restrict_apply (hm hU), Measure.restrict_apply hU]
    nth_rw 2 [← hInv]
    rw [Measure.map_apply hm (hU.inter hS)]
    congr 1
    ext x
    exact and_congr_right fun _ => (hSymm x).symm
  have hcent : (∫ x : E, x ∂μ) = -(∫ x : E, x ∂μ) := calc
    _ = ∫ x : E, x ∂(μ.map L) := by rw [hInvμ]
    _ = ∫ x : E, -x ∂μ := integral_map hm.aemeasurable continuous_id.aestronglyMeasurable
    _ = _ := integral_neg _
  have hs : (2 : ℝ) • (∫ x : E, x ∂μ) = 0 := by
    rw [two_smul]
    nth_rw 2 [hcent]
    simp
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

end SymmetricThreshold

section RadialPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem potential_isometry (μ : Measure E) (L : E ≃ₗᵢ[ℝ] E) (hL : μ.map L = μ)
    (x : E) :
    distancePotential μ (L x) = distancePotential μ x := by
  calc
    _ = ∫ y, ‖L x-y‖ ∂(μ.map L) := by rw [hL]; rfl
    _ = ∫ y, ‖L x-L y‖ ∂μ :=
      integral_map L.continuous.measurable.aemeasurable (by fun_prop)
    _ = _ := by
      unfold distancePotential
      simp_rw [← L.map_sub, L.norm_map]

theorem potential_eq_of_norm_eq (μ : Measure E)
    (h : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    distancePotential μ x = distancePotential μ y := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x - y} : Set E)).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub hxy
  simpa only [hL] using (potential_isometry μ L (h L) x).symm

theorem potential_lipschitz (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E => ‖z‖) μ) : LipschitzWith 1 (distancePotential μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [← Real.norm_eq_abs]
  unfold distancePotential
  rw [← integral_sub (integrable_potential_slice μ x hμ) (integrable_potential_slice μ y hμ)]
  refine (norm_integral_le_of_norm_le_const (C := dist x y) ?_).trans_eq (by simp)
  exact Filter.Eventually.of_forall (by
    intro z
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    calc
      _ ≤ dist (x-z) (y-z) := by
        simpa only [dist_eq_norm] using dist_norm_norm_le (x-z) (y-z)
      _ = _ := dist_sub_right _ _ _)

theorem potential_radial_profile (μ : Measure E) [IsProbabilityMeasure μ] [Nontrivial E]
    (hm : Integrable (fun z : E => ‖z‖) μ)
    (h : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ∀ x : E, distancePotential μ x = ψ (‖x‖^2) := by
  obtain ⟨e, he⟩ := exists_norm_eq E (by norm_num : 0 ≤ (1:ℝ))
  let ψ (s : ℝ) := distancePotential μ (Real.sqrt s • e)
  refine ⟨ψ, (potential_lipschitz μ hm).continuous.comp (by fun_prop), ?_⟩
  intro x
  apply potential_eq_of_norm_eq μ h
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

end RadialPotential

section Shell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If the potential-adjusted radial cost has a compact, convex squared-radius
sublevel whose capped volume is one, the minimizing measure is precisely the
capped volume on the associated concentric shell. -/
theorem minimizing_law_eq_shell_of_radial_sublevel {c : ℝ≥0∞} {μ : Measure E}
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (ψ : ℝ → ℝ) (τ : ℝ)
    (hcost : ∀ x : E,
      ‖x‖^2 - 2 * innerSpaceMean μ μ * distancePotential μ x = ψ (‖x‖^2))
    (hconv : ConvexOn ℝ (Ici 0) ψ)
    (hTcompact : IsCompact {s ∈ Ici (0:ℝ) | ψ s ≤ τ})
    (hTnonempty : {s ∈ Ici (0:ℝ) | ψ s ≤ τ}.Nonempty)
    (hMass : (c • (volume : Measure E)) {x : E | ψ (‖x‖^2) ≤ τ} = 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let T := {s ∈ Ici (0:ℝ) | ψ s ≤ τ}
  obtain ⟨a,ha⟩ := hTcompact.exists_isLeast hTnonempty
  obtain ⟨b,hb⟩ := hTcompact.exists_isGreatest hTnonempty
  have heq : T = Icc a b := by
    apply subset_antisymm
    · exact fun x hx => ⟨ha.2 hx, hb.2 hx⟩
    · exact (hconv.convex_le τ).ordConnected.out ha.1 hb.1
  let S := {x : E | ψ (‖x‖^2) ≤ τ}
  have hS : S = {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
    ext x
    change ψ (‖x‖^2) ≤ τ ↔ ‖x‖^2 ∈ Icc a b
    rw [← heq]
    exact ⟨fun hx => ⟨show ‖x‖^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg ‖x‖), hx⟩, fun hx => hx.2⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : E => ‖x‖^2))).measurableSet
  have hν := symmetric_cap_restrict_feasible c S hSm (Real.sqrt b)
    (fun x hx => by
      rw [hS] at hx
      exact Real.le_sqrt_of_sq_le hx.2)
    (fun x => by simp [S]) hMass
  let f (x : E) := ‖x‖^2 - 2 * innerSpaceMean μ μ * distancePotential μ x
  let := hμ.probability
  let := hν.probability
  have hfa : Integrable f μ := hμ.h₂.sub
    ((integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment).const_mul _)
  have hfb : Integrable f ((c • (volume : Measure E)).restrict S) := hν.h₂.sub
    ((integrable_distancePotential _ μ hν.firstMoment hμ.firstMoment).const_mul _)
  have hbt := capped_linear_cost_bathtub μ (c • volume) S hSm hμ.cap f τ hfa hfb
    (fun x hx => (hcost x).trans_le hx)
    (fun x hx => lt_of_not_ge (fun hh => hx ((hcost x).symm.trans_le hh)))
  have hEq := hbt.2 (pair_variance_minimizer_first_variation hμ hν hmin)
  exact ⟨a,b,ha.1.1,hb.2 ha.1,hEq.trans (congrArg ((c • volume).restrict) hS)⟩

end Shell

theorem continuous_cdf_of_no_singleton_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x, μ {x} = 0) : Continuous (cdf μ : ℝ → ℝ) := by
  apply continuous_iff_continuousAt.2
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have hm := StieltjesFunction.measure_singleton (cdf μ) x
  rw [measure_cdf, h x, eq_comm, ENNReal.ofReal_eq_zero] at hm
  have hl := (monotone_cdf μ).leftLim_le (le_refl x)
  linarith

theorem level_for_atomless_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x, μ {x} = 0) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ x, μ (Iic x) = ENNReal.ofReal p := by
  have hc := continuous_cdf_of_no_singleton_mass μ h
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hp')).exists
  have hab : a ≤ b := by
    by_contra! hba
    have hcomp := monotone_cdf μ hba.le
    exact (not_le_of_gt (ha.trans hb)) hcomp
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le,hb.le⟩
  exact ⟨x, (ofReal_cdf μ x).symm.trans (congrArg ENNReal.ofReal hx)⟩


theorem unit_prefix_of_atomless_finite (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ x, μ {x} = 0) (hMass : 1 < μ univ) :
    ∃ x, μ (Iic x) = 1 := by
  let m := μ univ
  have hm₀ : m ≠ 0 := (zero_lt_one.trans hMass).ne'
  have hmT : m ≠ ∞ := measure_ne_top μ univ
  let ν := m⁻¹ • μ
  let : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm₀ hmT⟩
  let p := (m⁻¹).toReal
  have hp₀ : 0 < p :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hmT) (ENNReal.inv_ne_top.mpr hm₀)
  have hp₁ : p < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hm₀) (by simp)).2
      (ENNReal.inv_lt_one.2 hMass)
  obtain ⟨x,hx⟩ := level_for_atomless_probability ν (by
    intro x
    change (m⁻¹ • μ) {x} = 0
    simp [h x]) p hp₀ hp₁
  have hx' : m⁻¹ * μ (Iic x) = m⁻¹ := by
    change (m⁻¹ • μ) (Iic x) = ENNReal.ofReal (m⁻¹).toReal at hx
    rwa [Measure.smul_apply, smul_eq_mul,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hm₀)] at hx
  refine ⟨x, ?_⟩
  calc
    _ = m * (m⁻¹ * μ (Iic x)) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hm₀ hmT, one_mul]
    _ = 1 := by rw [hx', ENNReal.mul_inv_cancel hm₀ hmT]

theorem threshold_of_finite_upper_sublevel {X : Type*} [MeasurableSpace X]
    (ω : Measure X) (f : X → ℝ) (hf : Measurable f) (T : ℝ)
    [IsFiniteMeasure (ω.restrict {x | f x ≤ T})]
    (hNull : ∀ τ, ω {x | f x = τ} = 0) (hMore : 1 < ω {x | f x ≤ T}) :
    ∃ τ < T, ω {x | f x ≤ τ} = 1 := by
  let S := {x | f x ≤ T}
  let ν := (ω.restrict S).map f
  have hν : 1 < ν univ := by
    unfold ν
    rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hn (t : ℝ) : ν {t} = 0 := by
    unfold ν
    rw [Measure.map_apply hf (measurableSet_singleton t),
      Measure.restrict_apply (hf (measurableSet_singleton t))]
    exact measure_mono_null (fun x hx => hx.1) (hNull t)
  obtain ⟨τ,hτ⟩ := unit_prefix_of_atomless_finite ν hn hν
  unfold ν at hτ
  rw [Measure.map_apply hf measurableSet_Iic, Measure.restrict_apply (hf measurableSet_Iic)] at hτ
  have hlt : τ < T := by
    by_contra! hle
    rw [inter_eq_right.mpr (show S ⊆ f ⁻¹' Iic τ from fun x hx => hx.trans hle)] at hτ
    exact (ne_of_gt hMore) hτ
  rw [inter_eq_left.mpr (show f ⁻¹' Iic τ ⊆ S from fun x hx => hx.trans hlt.le)] at hτ
  exact ⟨τ,hlt,hτ⟩


theorem nonnegative_strictConvex_fiber_two (ψ : ℝ → ℝ) (τ : ℝ)
    (hψ : StrictConvexOn ℝ (Ici 0) ψ) :
    ∃ a b : ℝ, ∀ x : ℝ, 0 ≤ x → ψ x = τ → x = a ∨ x = b := by
  have hno {l m r : ℝ} (h₀ : 0 ≤ l) (hlm : l < m) (hmr : m < r)
      (hl : ψ l = τ) (hm : ψ m = τ) (hr : ψ r = τ) : False := by
    have hs : m ∈ openSegment ℝ l r := by
      rw [openSegment_eq_Ioo (hlm.trans hmr)]
      exact ⟨hlm,hmr⟩
    have h := hψ.lt_on_openSegment (mem_Ici.mpr h₀)
      (mem_Ici.mpr (h₀.trans (hlm.trans hmr).le)) (hlm.trans hmr).ne hs
    rw [hl,hm,hr,max_self] at h
    exact (lt_irrefl _) h
  by_cases ha : ∃ a : ℝ, 0 ≤ a ∧ ψ a = τ
  · obtain ⟨a,ha₀,haτ⟩ := ha
    by_cases hb : ∃ b : ℝ, 0 ≤ b ∧ ψ b = τ ∧ b ≠ a
    · obtain ⟨b,hb₀,hbτ,hba⟩ := hb
      refine ⟨a,b,?_⟩
      intro x hx₀ hxτ
      by_contra! h
      rcases lt_or_gt_of_ne hba with hba' | hab'
      · rcases lt_or_gt_of_ne h.1 with hxa | hax
        · rcases lt_or_gt_of_ne h.2 with hxb | hbx
          · exact hno hx₀ hxb hba' hxτ hbτ haτ
          · exact hno hb₀ hbx hxa hbτ hxτ haτ
        · exact hno hb₀ hba' hax hbτ haτ hxτ
      · rcases lt_or_gt_of_ne h.2 with hxb | hbx
        · rcases lt_or_gt_of_ne h.1 with hxa | hax
          · exact hno hx₀ hxa hab' hxτ haτ hbτ
          · exact hno ha₀ hax hxb haτ hxτ hbτ
        · exact hno ha₀ hab' hbx haτ hbτ hxτ
    · refine ⟨a,a,?_⟩
      intro x hx₀ hxτ
      by_contra! h
      exact hb ⟨x,hx₀,hxτ,h.1⟩
  · exact ⟨0,0,fun x hx₀ hxτ => (ha ⟨x,hx₀,hxτ⟩).elim⟩

section Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_strictConvex_levels_null (ψ : ℝ → ℝ)
    (hψ : StrictConvexOn ℝ (Ici 0) ψ) (τ : ℝ) :
    volume {x : E | ψ (‖x‖^2) = τ} = 0 := by
  obtain ⟨a,b,hab⟩ := nonnegative_strictConvex_fiber_two ψ τ hψ
  have hs : {x : E | ψ (‖x‖^2) = τ} ⊆ Metric.sphere 0 (Real.sqrt a) ∪
      Metric.sphere 0 (Real.sqrt b) := by
    intro x hx
    obtain h | h := hab (‖x‖^2) (sq_nonneg _) hx
    · left
      rw [Metric.mem_sphere, dist_zero_right, ← h, Real.sqrt_sq (norm_nonneg _)]
    · right
      rw [Metric.mem_sphere, dist_zero_right, ← h, Real.sqrt_sq (norm_nonneg _)]
  exact measure_mono_null hs (measure_union_null
    (Measure.addHaar_sphere volume _ _) (Measure.addHaar_sphere volume _ _))


/-- Any continuous, coercive, strictly convex squared-radius profile has
a probability-volume sublevel under a finite positive cap of infinite total mass. -/
theorem radial_coercive_unit_threshold (c : ℝ≥0∞) (hc : c < ∞)
    (hc₀ : c ≠ 0)
    (ψ : ℝ → ℝ) (hcont : Continuous ψ) (hcoerce : Tendsto ψ atTop atTop)
    (hψ : StrictConvexOn ℝ (Ici 0) ψ) :
    ∃ τ : ℝ, (c • (volume : Measure E)) {x | ψ (‖x‖^2) ≤ τ} = 1 ∧
      IsCompact {s ∈ Ici (0:ℝ) | ψ s ≤ τ} ∧
      {s ∈ Ici (0:ℝ) | ψ s ≤ τ}.Nonempty := by
  let ω := c • (volume : Measure E)
  have hinf : ω univ = ∞ := by
    unfold ω
    rw [Measure.smul_apply, smul_eq_mul, measure_univ_of_isAddLeftInvariant,
      ENNReal.mul_top hc₀]
  let f (x : E) := ψ (‖x‖^2)
  have hf : Continuous f := hcont.comp (by fun_prop)
  have hmono : Monotone (fun t : ℝ => {x | f x ≤ t}) := fun a b hab x hx => hx.trans hab
  have hUnion : (⋃ t : ℝ, {x | f x ≤ t}) = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨f x, show f x ≤ f x from le_rfl⟩⟩
  have hlim : Tendsto (fun t : ℝ => ω {x | f x ≤ t}) atTop (𝓝 ∞) := by
    rw [← hinf, ← hUnion]
    exact tendsto_measure_iUnion_atTop hmono
  obtain ⟨T,hT⟩ := (hlim.eventually (Ioi_mem_nhds (by simp : (1:ℝ≥0∞) < ∞))).exists
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hcoerce.eventually (eventually_gt_atTop T))
  let S := {x | f x ≤ T}
  have hSBound : S ⊆ Metric.closedBall 0 (Real.sqrt (max R 0)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    by_contra! hr
    exact not_lt_of_ge hx (hR _ ((le_max_left R 0).trans hr.le))
  have hScompact : IsCompact S :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_Iic.preimage hf) hSBound
  let : IsFiniteMeasure (ω.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    change c * volume S < ∞
    exact ENNReal.mul_lt_top hc hScompact.measure_lt_top⟩
  obtain ⟨τ,hτT,hτ⟩ := threshold_of_finite_upper_sublevel ω f hf.measurable T
    (by intro τ; simp [ω, f, radial_strictConvex_levels_null ψ hψ τ]) hT
  refine ⟨τ,hτ,?_,?_⟩
  · have hClosed : IsClosed {s ∈ Ici (0:ℝ) | ψ s ≤ τ} :=
      isClosed_Ici.inter (isClosed_Iic.preimage hcont)
    refine (isCompact_Icc (a := (0:ℝ)) (b := R)).of_isClosed_subset hClosed ?_
    intro s hs
    refine ⟨hs.1,?_⟩
    by_contra! hr
    exact not_lt_of_ge hs.2 (hτT.trans (hR s hr.le))
  · have hne : {x | f x ≤ τ}.Nonempty := by
      by_contra! hn
      rw [hn, measure_empty] at hτ
      exact zero_ne_one hτ
    obtain ⟨x,hx⟩ := hne
    exact ⟨‖x‖^2,mem_Ici.mpr (sq_nonneg _),hx⟩

end Radial


section FinalShapeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
theorem potential_upper_by_first_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun z : E => ‖z‖) μ) (x : E) :
    distancePotential μ x ≤ ‖x‖ + ∫ z, ‖z‖ ∂μ := by
  unfold distancePotential
  have hi := integral_mono (integrable_potential_slice μ x hm)
    ((integrable_const ‖x‖).add hm) (fun y => norm_sub_le x y)
  change (∫ y, ‖x-y‖ ∂μ) ≤ (∫ y, ‖x‖ + ‖y‖ ∂μ) at hi
  rw [integral_add (integrable_const ‖x‖) hm, integral_const] at hi
  simpa using hi

theorem coercive_adjusted_radial_profile (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun z : E => ‖z‖) μ) (ψ : ℝ → ℝ)
    (hcost : ∀ x : E, ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x = ψ (‖x‖^2)) :
    Tendsto ψ atTop atTop := by
  obtain ⟨u,hu⟩ := exists_norm_eq E (by norm_num : (0:ℝ) ≤ 1)
  let M := innerSpaceMean μ μ
  let A := ∫ z, ‖z‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  refine tendsto_atTop.2 fun T => Filter.eventually_atTop.2 ⟨max ((4*M+1)^2) (2*(T+2*M*A)),?_⟩
  intro s hs
  have hs₀ : 0 ≤ s := (sq_nonneg (4*M+1)).trans ((le_max_left _ _).trans hs)
  let r := Real.sqrt s
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 4*M+1 ≤ r := Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hs)
  have hrs : r^2 = s := Real.sq_sqrt hs₀
  let x := r • u
  have hx : ‖x‖ = r := by simp [x, norm_smul, hu, Real.norm_of_nonneg hr₀]
  have hc := hcost x
  rw [hx, hrs] at hc
  have hp := potential_upper_by_first_moment μ hm x
  rw [hx] at hp
  have hp' : distancePotential μ x ≤ r + A := hp
  have hbound : 2*M*r ≤ s/2 := by
    nlinarith [mul_nonneg hr₀ (show 0 ≤ r-4*M by linarith)]
  have hst : 2*(T+2*M*A) ≤ s := (le_max_right _ _).trans hs
  change s - 2*M*distancePotential μ x = ψ s at hc
  nlinarith [mul_le_mul_of_nonneg_left hp' (show 0 ≤ 2*M by positivity)]

/-- The shell shape follows from strict convexity of the adjusted
squared-radius profile. The proof itself supplies radiality, sublevel
existence, uniqueness of the bathtub minimizer, and the shell reduction. -/
theorem pair_variance_minimizer_shell_if_profile_strictly_convex
    {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hconv : ∀ ψ : ℝ → ℝ, Continuous ψ →
      (∀ x : E, ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x = ψ (‖x‖^2)) →
      StrictConvexOn ℝ (Ici 0) ψ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let := hμ.probability
  obtain ⟨φ,hCont,hProfile⟩ := potential_radial_profile μ hμ.firstMoment
    (pair_variance_minimizer_rotation_invariant hμ hmin)
  let ψ (s : ℝ) := s - 2*innerSpaceMean μ μ*φ s
  have hψ : Continuous ψ := by
    unfold ψ
    exact continuous_id.sub (continuous_const.mul hCont)
  have hcost (x : E) : ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x =
      ψ (‖x‖^2) := by rw [hProfile x]
  have hcoerce := coercive_adjusted_radial_profile μ hμ.firstMoment ψ hcost
  have hsconv := hconv ψ hψ hcost
  obtain ⟨τ,hMass,hCompact,hNonempty⟩ :=
    radial_coercive_unit_threshold (E := E) c hc hc₀ ψ hψ hcoerce hsconv
  exact minimizing_law_eq_shell_of_radial_sublevel hμ hmin ψ τ hcost hsconv.convexOn
    hCompact hNonempty hMass

end FinalShapeBridge

end VarianceCut
#print axioms VarianceCut.pair_variance_minimizer_rotation_invariant
#print axioms VarianceCut.pair_variance_minimizer_first_variation
#print axioms VarianceCut.radial_coercive_unit_threshold
#print axioms VarianceCut.pair_variance_minimizer_shell_if_profile_strictly_convex


namespace VarianceCut

open scoped ENNReal
open VarianceKernelAverage VarianceRegularizedAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem innerSpaceMean_pos_of_centeredCappedLaw {c : ℝ≥0∞} {μ : Measure E}
    (hμ : CenteredCappedLaw c μ) :
    0 < innerSpaceMean μ μ := by
  let := hμ.probability
  have hsing (x : E) : μ {x} = 0 := by
    apply le_antisymm ((hμ.cap {x}).trans_eq ?_) bot_le
    simp
  have hPotentialPos (x : E) : 0 < distancePotential μ x := by
    unfold distancePotential
    apply (integral_pos_iff_support_of_nonneg (fun y => norm_nonneg (x-y))
      (integrable_potential_slice μ x hμ.firstMoment)).2
    have hs : Function.support (fun y : E => ‖x-y‖) = {x}ᶜ := by
      ext y
      simp [sub_eq_zero, ne_comm]
    rw [hs, measure_compl (measurableSet_singleton x) (measure_ne_top μ _), hsing, measure_univ, tsub_zero]
    simp
  rw [← potential_integral μ μ hμ.firstMoment hμ.firstMoment]
  apply (integral_pos_iff_support_of_nonneg (fun x => (hPotentialPos x).le)
    (integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment)).2
  have hs : Function.support (distancePotential μ) = Set.univ := by
    ext x
    simp [Function.mem_support, (hPotentialPos x).ne']
  rw [hs, measure_univ]
  simp

omit [Nontrivial E] in
/-- Every centered minimizer under a finite nonzero density cap in dimension at least four
is the capped Euclidean volume restricted to a concentric spherical shell; the inner
radius is allowed to be zero. This theorem does not claim minimizer existence. -/
theorem pair_variance_minimizer_shell_dim_ge_four
    {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 4 ≤ Module.finrank ℝ E) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let := hμ.probability
  apply pair_variance_minimizer_shell_if_profile_strictly_convex hc hc₀ hμ hmin
  intro ψ _ hψ
  obtain ⟨e,he⟩ := exists_norm_eq E (by norm_num : 0 ≤ (1:ℝ))
  let p (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let K := 2*innerSpaceMean μ μ
  have hK : 0 < K := mul_pos (by norm_num) (innerSpaceMean_pos_of_centeredCappedLaw hμ)
  have hp : StrictConcaveOn ℝ (Ici 0) p :=
    strictConcaveOn_kernelAverage_norm_squared_radius μ hμ.firstMoment hd
      (pair_variance_minimizer_rotation_invariant hμ hmin) e he
  have hEq {s : ℝ} (hs : 0 ≤ s) : ψ s = s - K * p s := by
    have hn : ‖Real.sqrt s • e‖^2 = s := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    have hh := hψ (Real.sqrt s • e)
    rw [hn] at hh
    exact hh.symm
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Ici (0:ℝ)) hx hy ha.le hb.le hab
  have hp' := hp.2 hx hy hxy ha hb hab
  rw [hEq hz, hEq hx, hEq hy]
  simp only [smul_eq_mul] at hp' ⊢
  nlinarith [mul_lt_mul_of_pos_left hp' hK]

end VarianceCut
#print axioms VarianceCut.pair_variance_minimizer_shell_dim_ge_four

namespace VarianceCut

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pair_variance_minimizer_shell_dim_ge_four_pos_width
    {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 4 ≤ Module.finrank ℝ E) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  obtain ⟨a,b,ha,hab,hEq⟩ := pair_variance_minimizer_shell_dim_ge_four hc hc₀ hμ hmin hd
  refine ⟨a,b,ha,lt_of_le_of_ne hab ?_,hEq⟩
  intro hab'
  subst b
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let := hμ.probability
  let S : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ a}
  have hS : S ⊆ Metric.sphere 0 (Real.sqrt a) := by
    intro x hx
    have hx' : a = ‖x‖^2 := le_antisymm hx.1 hx.2
    rw [Metric.mem_sphere, dist_zero_right, hx', Real.sqrt_sq (norm_nonneg _)]
  have hvol : (volume : Measure E) S = 0 :=
    measure_mono_null hS (Measure.addHaar_sphere volume _ _)
  have hMass := congrArg (fun ν : Measure E => ν Set.univ) hEq
  change μ Set.univ = ((c • (volume : Measure E)).restrict S) Set.univ at hMass
  rw [measure_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.smul_apply, hvol, smul_zero] at hMass
  exact one_ne_zero hMass

end VarianceCut
#print axioms VarianceCut.pair_variance_minimizer_shell_dim_ge_four_pos_width

open MeasureTheory Set

namespace DistanceVarianceGini

noncomputable def ranks : Measure ℝ := volume.restrict (Ioc 0 1)

theorem kernel_sq :
    (∫ u : ℝ, (2*u-1)^2 ∂ranks) = 1/3 := by
  change (∫ u : ℝ in Ioc 0 1, (2*u-1)^2) = 1/3
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  calc
    _ = ∫ u : ℝ in 0..1, 4 * u^2 - 4*u + 1 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((show Continuous _ by fun_prop).intervalIntegrable _ _) ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_sub ((show Continuous _ by fun_prop).intervalIntegrable _ _) ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
      norm_num

theorem gini_rank_kernel (q : ℝ → ℝ) (m : ℝ)
    (hq : MemLp (fun u ↦ q u - m) 2 ranks) :
    2 * (∫ u : ℝ, (2*u-1) * (q u-m) ∂ranks) ≤
      2 * Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
  have hk : MemLp (fun u : ℝ ↦ 2*u-1) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have H := integral_mul_norm_le_Lp_mul_Lq
    (show Real.HolderConjugate (2:ℝ) 2 by exact Real.HolderConjugate.two_two)
    (by simpa using hk) (by simpa using hq)
  have H' : (∫ u : ℝ, ‖2*u-1‖ * ‖q u-m‖ ∂ranks) ≤
      Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
    calc
      _ ≤ _ := H
      _ = _ := by
        simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [kernel_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3)]
        congr 1
        ring
  have hI : Integrable (fun u : ℝ ↦ ‖2*u-1‖ * ‖q u-m‖) ranks := by
    exact hk.norm.integrable_mul hq.norm
  apply mul_le_mul_of_nonneg_left (_ : _ ≤ _) (by norm_num)
  exact (integral_mono_ae (hk.integrable_mul hq) hI (by
      filter_upwards [] with u
      change (2*u-1) * (q u-m) ≤ _
      exact le_trans (le_abs_self _) (by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))).trans H'

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank_kernel
open MeasureTheory Set
namespace DistanceVarianceGini

noncomputable def rankPart (q : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (Iic x).indicator (fun _ ↦ q x) y - (Ici x).indicator (fun _ ↦ q x) y

instance : IsFiniteMeasure ranks := by
  constructor
  simp [ranks, Real.volume_Ioc]

theorem rankPart_inner (q : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ v, rankPart q u v ∂ranks) = (2*u-1) * q u := by
  unfold rankPart
  have Hlo : Iic u ∩ Ioc (0:ℝ) 1 = Ioc 0 u := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor <;> intro h
    · exact ⟨h.2.1,h.1⟩
    · exact ⟨h.2,h.1,h.2.trans hu.2⟩
  have Hhi : Ici u ∩ Ioc (0:ℝ) 1 = Icc u 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor <;> intro h
    · exact ⟨h.1,h.2.2⟩
    · exact ⟨h.1,hu.1.trans_le h.1,h.2⟩
  rw [integral_sub ((integrable_const _).indicator measurableSet_Iic)
     ((integrable_const _).indicator measurableSet_Ici),
     integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ici,
     integral_const, integral_const]
  simp only [ranks, Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Ici, Hlo, Hhi, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Icc,
    ENNReal.toReal_ofReal (le_of_lt hu.1), ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2),
    sub_zero, smul_eq_mul]
  ring

theorem rankPart_integrable {q : ℝ → ℝ} (hq : Integrable q ranks) :
    Integrable (fun xy : ℝ × ℝ ↦ rankPart q xy.1 xy.2) (ranks.prod ranks) := by
  have h₁ : MeasurableSet {xy : ℝ × ℝ | xy.2 ≤ xy.1} :=
    measurableSet_le measurable_snd measurable_fst
  have h₂ : MeasurableSet {xy : ℝ × ℝ | xy.1 ≤ xy.2} :=
    measurableSet_le measurable_fst measurable_snd
  exact (((hq.comp_fst ranks).indicator h₁).sub ((hq.comp_fst ranks).indicator h₂))

theorem gini_rank_identity {q : ℝ → ℝ} (hq : Integrable q ranks)
    (hm : MonotoneOn q (Ioo (0:ℝ) 1)) :
    (∫ u, ∫ v, |q u-q v| ∂ranks ∂ranks) =
        2 * (∫ u, (2*u-1)*q u ∂ranks) := by
  have hp := rankPart_integrable hq
  have hp₂ : Integrable (fun xy : ℝ × ℝ ↦ rankPart q xy.2 xy.1) (ranks.prod ranks) :=
    hp.swap
  have ha : ∀ᵐ x ∂ranks, x ∈ Ioo (0:ℝ) 1 := by
    rw [ranks, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hh : (∫ u, ∫ v, |q u-q v| ∂ranks ∂ranks) =
      ∫ u, ∫ v, (rankPart q u v + rankPart q v u) ∂ranks ∂ranks := by
    apply integral_congr_ae
    filter_upwards [ha] with u hu
    apply integral_congr_ae
    filter_upwards [ha] with v hv
    rcases lt_trichotomy u v with huv | rfl | huv
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm hu hv huv.le))]
      simp [rankPart, Set.indicator, huv.le, not_le.mpr huv]
      ring
    · simp [rankPart]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm hv hu huv.le))]
      simp [rankPart, Set.indicator, huv.le, not_le.mpr huv, sub_eq_add_neg]
  rw [hh]
  have hF := integral_prod _ (hp.add hp₂)
  simp only [Pi.add_apply] at hF
  rw [← hF, integral_add hp hp₂, integral_prod _ hp, integral_prod_symm _ hp₂]
  have he : (∫ u, ∫ v, rankPart q u v ∂ranks ∂ranks) = ∫ u, (2*u-1)*q u ∂ranks := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact rankPart_inner q hu
  rw [he]
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank_identity
namespace DistanceVarianceGini

/-- Sharp one-dimensional Gini bound for an increasing rank representation. -/
theorem gini_rank (q : ℝ → ℝ) (m : ℝ) (hm : MonotoneOn q (Ioo (0:ℝ) 1))
    (hq : MemLp (fun u ↦ q u - m) 2 ranks) :
    (∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks) ≤
      2 * Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
  have hi : Integrable (fun u ↦ q u - m) ranks := hq.integrable (by norm_num)
  have hmono : MonotoneOn (fun u ↦ q u - m) (Ioo (0:ℝ) 1) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hm hx hy hxy) m
  have H := gini_rank_identity hi hmono
  have E : (∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks) =
      ∫ u : ℝ, ∫ v : ℝ, |(q u-m)-(q v-m)| ∂ranks ∂ranks := by
    congr with u
    congr with v
    congr 1
    ring
  exact E.le.trans (H.le.trans (gini_rank_kernel q m hq))

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank
namespace DistanceVarianceGini

/-- The Gini bound for the pushforward of uniform ranks by a monotone quantile. -/
theorem gini_of_rank_pushforward (q : ℝ → ℝ) (μ : Measure ℝ) (m : ℝ)
    (hq : Measurable q) (hm : MonotoneOn q (Ioo (0:ℝ) 1))
    (hmap : Measure.map q ranks = μ)
    (hL : MemLp (fun x : ℝ ↦ x-m) 2 μ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ x : ℝ, (x-m)^2 ∂μ) / 3) := by
  subst μ
  have : IsFiniteMeasure (Measure.map q ranks) := Measure.isFiniteMeasure_map ranks q
  have hL' : MemLp (fun u ↦ q u - m) 2 ranks := hL.comp_of_map hq.aemeasurable
  have Houter : StronglyMeasurable (fun x : ℝ ↦
      ∫ y : ℝ, |x-y| ∂Measure.map q ranks) :=
    StronglyMeasurable.integral_prod_right (f := fun x y : ℝ ↦ |x-y|) ((show Continuous (Function.uncurry (fun x y : ℝ ↦ |x-y|)) by fun_prop).stronglyMeasurable)
  rw [integral_map hq.aemeasurable Houter.aestronglyMeasurable,
      integral_map hq.aemeasurable (show AEStronglyMeasurable (fun x : ℝ ↦ (x-m)^2)
        (Measure.map q ranks) by fun_prop)]
  have E : (∫ u : ℝ, ∫ y : ℝ, |q u-y| ∂Measure.map q ranks ∂ranks) =
      ∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks := by
    apply integral_congr_ae
    filter_upwards [] with u
    exact integral_map hq.aemeasurable
      ((show Continuous (fun y : ℝ ↦ |q u-y|) by fun_prop).aestronglyMeasurable)
  exact E.le.trans (gini_rank q m hm hL')

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_of_rank_pushforward
open Filter ProbabilityTheory
open scoped Topology
namespace DistanceVarianceGini

noncomputable def rankQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

private theorem rank_tail_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ({x : ℝ | u ≤ cdf μ x} : Set ℝ).Nonempty := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)).exists
  exact ⟨x,(show u < cdf μ x from hx).le⟩

private theorem rank_tail_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    BddBelow {x : ℝ | u ≤ cdf μ x} := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)).exists
  refine ⟨x, fun y hy ↦ ?_⟩
  by_contra! h
  exact ((show cdf μ x < u from hx).not_ge (hy.trans ((monotone_cdf μ) h.le)))

theorem rankQuantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    rankQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [rankQuantile, if_pos hu]
  constructor
  · intro h
    have hh : ∀ y ∈ Ioi x, u ≤ cdf μ y := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt (rank_tail_nonempty μ hu) (h.trans_lt hy)
      exact hz.trans ((monotone_cdf μ) hzy.le)
    have hc : ContinuousWithinAt (cdf μ) (Ioi x) x :=
      (cdf μ).right_continuous x |>.mono Ioi_subset_Ici_self
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall hh)
  · intro h
    exact csInf_le (rank_tail_bddBelow μ hu) h

theorem rankQuantile_mono (μ : Measure ℝ) :
    MonotoneOn (rankQuantile μ) (Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  apply (rankQuantile_le_iff μ hu _).2
  exact huv.trans ((rankQuantile_le_iff μ hv _).1 le_rfl)

private theorem rankQuantile_preimage (μ : Measure ℝ) (x : ℝ) :
    rankQuantile μ ⁻¹' Iic x =
      (Ioo 0 1 ∩ Iic (cdf μ x)) ∪ (if 0 ≤ x then (Ioo 0 1)ᶜ else ∅) := by
  ext u
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · simp [hu, rankQuantile_le_iff μ hu x]
  · by_cases hx : 0 ≤ x <;> simp [rankQuantile, hu, hx]

theorem rankQuantile_measurable (μ : Measure ℝ) : Measurable (rankQuantile μ) := by
  refine measurable_of_Iic (fun x ↦ ?_)
  rw [rankQuantile_preimage μ x]
  apply MeasurableSet.union (measurableSet_Ioo.inter measurableSet_Iic)
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

theorem rankQuantile_pushforward (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (rankQuantile μ) ranks = μ := by
  rw [ranks, ← restrict_Ioo_eq_restrict_Ioc]
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by
    simp [Real.volume_Ioo]⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (rankQuantile_measurable μ) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (rankQuantile_measurable μ)),
    ← ofReal_cdf μ x]
  have hs : (rankQuantile μ ⁻¹' Iic x) ∩ Ioo 0 1 =
      Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    constructor
    · intro h
      exact ⟨⟨h.2.1,(rankQuantile_le_iff μ h.2 x).1 h.1⟩,h.2⟩
    · intro h
      exact ⟨(rankQuantile_le_iff μ h.2 x).2 h.1.2,h.2⟩
  rw [hs]
  have he : Ioc 0 (cdf μ x) ∩ Ioo 0 1 = Ioo 0 (cdf μ x) ∪
      (if cdf μ x < 1 ∧ 0 < cdf μ x then {cdf μ x} else ∅) := by
    ext u
    by_cases h : cdf μ x < 1 ∧ 0 < cdf μ x
    · simp only [h, mem_inter_iff, mem_union, mem_Ioo, mem_Ioc]
      constructor
      · intro H
        rcases H.1.2.lt_or_eq with hlt | heq
        · exact Or.inl ⟨H.1.1,hlt⟩
        · exact Or.inr heq
      · rintro (⟨H0,H1⟩ | rfl)
        · exact ⟨⟨H0,H1.le⟩,H0,H1.trans h.1⟩
        · exact ⟨⟨h.2,le_rfl⟩,h.2,h.1⟩
    · simp only [h, if_false, union_empty, mem_inter_iff, mem_Ioo, mem_Ioc]
      constructor
      · intro H
        refine ⟨H.1.1, lt_of_le_of_ne H.1.2 ?_⟩
        rintro rfl
        exact h ⟨H.2.2,H.2.1⟩
      · intro H
        exact ⟨⟨H.1,H.2.le⟩,H.1,H.2.trans_le (cdf_le_one μ x)⟩
  rw [he]
  split_ifs
  · have hd : Disjoint (Ioo (0:ℝ) (cdf μ x)) {cdf μ x} := by
      rw [disjoint_singleton_right]
      simp
    rw [measure_union hd (measurableSet_singleton _), measure_singleton,
      add_zero, Real.volume_Ioo, sub_zero]
  · rw [union_empty, Real.volume_Ioo, sub_zero]

/-- The sharp Gini bound for every real probability measure with finite second moment. -/
theorem gini_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (hL : MemLp (fun x : ℝ ↦ x-m) 2 μ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ x : ℝ, (x-m)^2 ∂μ) / 3) :=
  gini_of_rank_pushforward (rankQuantile μ) μ m (rankQuantile_measurable μ)
    (rankQuantile_mono μ) (rankQuantile_pushforward μ) hL

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_real
namespace DistanceVarianceGini

variable {A : Type*} [MeasurableSpace A]

/-- Angular aggregation given the standard projected distance and projected variance
averaging identities. No geometric facts about a particular sphere are assumed implicitly. -/
theorem directional_gini (σ : Measure A) [IsProbabilityMeasure σ] (V G : A → ℝ)
    (hV : Integrable V σ) (hn : 0 ≤ᵐ[σ] V) (hG : Integrable G σ)
    (hpoint : ∀ᵐ a ∂σ, G a ≤ 2 * Real.sqrt (V a / 3))
    (M Q c d : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (hd : 0 < d)
    (hmean : (∫ a, G a ∂σ) = c * M)
    (hvariance : (∫ a, V a ∂σ) = Q / (2*d)) :
    M^2 ≤ 2 / (3*d*c^2) * Q := by
  have hS : MemLp (fun a ↦ Real.sqrt (V a / 3)) 2 σ := by
    apply (memLp_two_iff_integrable_sq
      ((show Continuous (fun t : ℝ ↦ Real.sqrt (t/3)) by fun_prop).comp_aestronglyMeasurable hV.aestronglyMeasurable)).2
    apply (hV.div_const 3).congr
    filter_upwards [hn] with a ha
    exact (Real.sq_sqrt (div_nonneg ha (by norm_num))).symm
  have hOne : MemLp (fun _ : A ↦ (1:ℝ)) 2 σ := memLp_const _
  have hI : Integrable (fun a ↦ Real.sqrt (V a / 3)) σ := hS.integrable (by norm_num)
  have C := integral_mul_norm_le_Lp_mul_Lq
    (f := fun a : A ↦ Real.sqrt (V a / 3)) (g := fun _ : A ↦ (1:ℝ))
    Real.HolderConjugate.two_two (by simpa using hS) (by simpa using hOne)
  have hS2 : (∫ a, (Real.sqrt (V a / 3))^2 ∂σ) = (Q / (2*d))/3 := by
    rw [← hvariance, ← integral_div]
    apply integral_congr_ae
    filter_upwards [hn] with a ha
    exact Real.sq_sqrt (div_nonneg ha (by norm_num))
  have CS : (∫ a, Real.sqrt (V a / 3) ∂σ) ≤ Real.sqrt ((Q / (2*d))/3) := by
    have HN (a : A) : ‖Real.sqrt (V a / 3)‖ = Real.sqrt (V a / 3) :=
      Real.norm_of_nonneg (Real.sqrt_nonneg _)
    have Hu : σ.real univ = 1 := by simp [Measure.real]
    simpa only [norm_one, mul_one, HN, Real.rpow_two,
      one_pow, integral_const, Hu, smul_eq_mul, Real.one_rpow, hS2,
      ← Real.sqrt_eq_rpow, Real.sqrt_one] using C
  have hMain : c*M ≤ 2 * Real.sqrt ((Q / (2*d))/3) := calc
    _ = ∫ a, G a ∂σ := hmean.symm
    _ ≤ ∫ a, 2 * Real.sqrt (V a / 3) ∂σ := integral_mono_ae hG (hI.const_mul _) hpoint
    _ ≤ _ := by rw [integral_const_mul]; linarith
  have hQ : 0 ≤ Q := by
    have hj : 0 ≤ ∫ a, V a ∂σ := integral_nonneg_of_ae hn
    rw [hvariance] at hj
    rcases div_nonneg_iff.mp hj with h | h
    · exact h.1
    · linarith [h.2]
  have hSq : (c*M)^2 ≤ (2*Real.sqrt (Q / (2*d) / 3))^2 :=
    pow_le_pow_left₀ (by positivity) hMain 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hSq
  have D : 0 < 3*d := by positivity
  have E : (2:ℝ)^2 * (Q / (2*d) / 3) = (2*Q)/(3*d) := by
    field_simp
  rw [E] at hSq
  have hSq' := (le_div_iff₀ D).1 hSq
  have X : M^2 ≤ (2*Q)/(3*d*c^2) :=
    (le_div_iff₀ (by positivity)).2 (by convert hSq' using 1; ring)
  convert X using 1
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.directional_gini
namespace DistanceVarianceGini

open scoped Real
open intervalIntegral

noncomputable def planarProj (θ : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos θ + z.im * Real.sin θ

theorem planarProj_eq (θ : ℝ) (z : ℂ) :
    planarProj θ z = ‖z‖ * Real.cos (θ - z.arg) := by
  calc
    _ = Real.cos θ * (‖z‖ * Real.cos z.arg) +
        Real.sin θ * (‖z‖ * Real.sin z.arg) := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      unfold planarProj
      ring
    _ = _ := by rw [Real.cos_sub]; ring

private theorem integral_abs_cos_pi :
    (∫ θ in (0:ℝ)..Real.pi, |Real.cos θ|) = 2 := by
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) Real.pi := by
    intro x
    simp [Real.cos_add_pi]
  have hp := hper.intervalIntegral_add_eq 0 (-(Real.pi/2))
  have hpi : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
  rw [zero_add, hpi] at hp
  rw [hp]
  calc
    _ = ∫ θ in -(Real.pi/2)..Real.pi/2, Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
    _ = 2 := by rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num

private theorem integral_abs_cos_two_pi :
    (∫ θ in (0:ℝ)..(2*Real.pi), |Real.cos θ|) = 4 := by
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) Real.pi := by
    intro x
    simp [Real.cos_add_pi]
  have h := hper.intervalIntegral_add_eq Real.pi 0
  rw [zero_add, integral_abs_cos_pi] at h
  have H : (∫ θ in (0:ℝ)..Real.pi, |Real.cos θ|) +
      (∫ θ in Real.pi..(Real.pi+Real.pi), |Real.cos θ|) =
        ∫ θ in (0:ℝ)..(Real.pi+Real.pi), |Real.cos θ| :=
    integral_add_adjacent_intervals
      ((Real.continuous_cos.abs).intervalIntegrable _ _)
      ((Real.continuous_cos.abs).intervalIntegrable _ _)
  rw [integral_abs_cos_pi, h] at H
  rw [two_mul]
  linarith

theorem integral_abs_planarProj (z : ℂ) :
    (∫ θ in (0:ℝ)..(2*Real.pi), |planarProj θ z|) = 4 * ‖z‖ := by
  have hp : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) (2*Real.pi) := by
    intro x
    simp [Real.cos_add_two_pi]
  simp_rw [planarProj_eq, abs_mul, abs_of_nonneg (norm_nonneg z)]
  rw [intervalIntegral.integral_const_mul]
  have H := intervalIntegral.integral_comp_sub_right (f := (fun θ : ℝ ↦ |Real.cos θ|))
    (a := (0:ℝ)) (b := 2*Real.pi) z.arg
  rw [H]
  have L : 2*Real.pi-z.arg = -z.arg + 2*Real.pi := by ring
  rw [zero_sub, L, hp.intervalIntegral_add_eq (-z.arg) 0, zero_add, integral_abs_cos_two_pi]
  ring

theorem integral_sq_planarProj (z : ℂ) :
    (∫ θ in (0:ℝ)..(2*Real.pi), (planarProj θ z)^2) = Real.pi * ‖z‖^2 := by
  have hp : Function.Periodic (fun θ : ℝ ↦ (Real.cos θ)^2) (2*Real.pi) := by
    intro x
    simp [Real.cos_add_two_pi]
  simp_rw [planarProj_eq, mul_pow]
  rw [intervalIntegral.integral_const_mul]
  have H := intervalIntegral.integral_comp_sub_right (f := (fun θ : ℝ ↦ (Real.cos θ)^2))
    (a := (0:ℝ)) (b := 2*Real.pi) z.arg
  rw [H]
  have L : 2*Real.pi-z.arg = -z.arg + 2*Real.pi := by ring
  rw [zero_sub, L, hp.intervalIntegral_add_eq (-z.arg) 0, zero_add, integral_cos_sq]
  simp [Real.sin_two_pi]
  ring

end DistanceVarianceGini

#print axioms DistanceVarianceGini.integral_abs_planarProj
#print axioms DistanceVarianceGini.integral_sq_planarProj
namespace DistanceVarianceGini

noncomputable def planarAngles : Measure ℝ :=
  ENNReal.ofReal ((2*Real.pi)⁻¹) • volume.restrict (Ioc 0 (2*Real.pi))

instance : IsProbabilityMeasure planarAngles := by
  constructor
  have hp : 0 < 2*Real.pi := by positivity
  rw [planarAngles, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne',
    ENNReal.ofReal_one]

theorem integral_planarAngles (f : ℝ → ℝ) :
    (∫ θ, f θ ∂planarAngles) = (2*Real.pi)⁻¹ * ∫ θ in 0..2*Real.pi, f θ := by
  unfold planarAngles
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity)]

theorem planarProj_abs_le (θ : ℝ) (z : ℂ) : |planarProj θ z| ≤ ‖z‖ := by
  rw [planarProj_eq, abs_mul, abs_of_nonneg (norm_nonneg z)]
  exact mul_le_of_le_one_right (norm_nonneg z) (abs_le.mpr
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem planarProj_sub (θ : ℝ) (x y : ℂ) :
    planarProj θ (x-y) = planarProj θ x-planarProj θ y := by
  simp only [planarProj, Complex.sub_re, Complex.sub_im]
  ring

private theorem continuous_planarProj : Continuous (fun p : ℝ × ℂ ↦ planarProj p.1 p.2) := by
  unfold planarProj
  fun_prop

private theorem continuous_planarProj_fixed (θ : ℝ) : Continuous (planarProj θ) :=
  continuous_planarProj.comp (continuous_const.prodMk continuous_id)

theorem integral_abs_planarProj_avg (z : ℂ) :
    (∫ θ, |planarProj θ z| ∂planarAngles) = (2/Real.pi) * ‖z‖ := by
  rw [integral_planarAngles, integral_abs_planarProj]
  field_simp
  norm_num

theorem integral_sq_planarProj_avg (z : ℂ) :
    (∫ θ, (planarProj θ z)^2 ∂planarAngles) = ‖z‖^2 / 2 := by
  rw [integral_planarAngles, integral_sq_planarProj]
  field_simp

/-- Planar Gini bound for actual Borel laws. The squared norm is measured about zero;
translate the law first when a tighter centered form is desired. -/
theorem gini_complex (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hZ : MemLp (fun z : ℂ ↦ ‖z‖) 2 μ) :
    (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖ ∂μ.prod μ)^2 ≤
      (Real.pi^2/6) * (∫ z : ℂ, ‖z‖^2 ∂μ) := by
  let μ₂ := μ.prod μ
  let K : ℝ × (ℂ × ℂ) → ℝ :=
    fun p ↦ |planarProj p.1 (p.2.1-p.2.2)|
  let L : ℝ × ℂ → ℝ := fun p ↦ (planarProj p.1 p.2)^2
  let G : ℝ → ℝ := fun θ ↦ ∫ xy : ℂ × ℂ, K (θ,xy) ∂μ₂
  let V : ℝ → ℝ := fun θ ↦ ∫ z : ℂ, L (θ,z) ∂μ
  let M : ℝ := ∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖ ∂μ₂
  let Q : ℝ := 2 * ∫ z : ℂ, ‖z‖^2 ∂μ
  have hZ2 : Integrable (fun z : ℂ ↦ ‖z‖^2) μ :=
    (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).1 hZ
  have hZ1 : Integrable (fun z : ℂ ↦ ‖z‖) μ := hZ.integrable (by norm_num)
  have hPair : Integrable (fun xy : ℂ × ℂ ↦ ‖xy.1-xy.2‖) μ₂ := by
    refine ((hZ1.comp_fst μ).add (hZ1.comp_snd μ)).mono' (by fun_prop) ?_
    filter_upwards [] with p
    change |‖p.1-p.2‖| ≤ ‖p.1‖+‖p.2‖
    rw [abs_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _
  have hL : Integrable L (planarAngles.prod μ) := by
    refine (hZ2.comp_snd planarAngles).mono'
      ((continuous_planarProj.pow 2).aestronglyMeasurable) ?_
    filter_upwards [] with p
    change |(planarProj p.1 p.2)^2| ≤ ‖p.2‖^2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (planarProj p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (planarProj_abs_le _ _) 2
  have hK : Integrable K (planarAngles.prod μ₂) := by
    refine (hPair.comp_snd planarAngles).mono' ?_ ?_
    · exact (continuous_planarProj.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd |>.sub (continuous_snd.comp continuous_snd)))).abs.aestronglyMeasurable
    · filter_upwards [] with p
      change |(|planarProj p.1 (p.2.1-p.2.2)|)| ≤ ‖p.2.1-p.2.2‖
      rw [abs_abs]
      exact planarProj_abs_le _ _
  have hmean : (∫ θ, G θ ∂planarAngles) = (2/Real.pi)*M := by
    unfold G M
    rw [integral_integral_swap hK]
    simp_rw [show ∀ θ xy, K (θ,xy) = |planarProj θ (xy.1-xy.2)| from fun _ _ ↦ rfl,
      integral_abs_planarProj_avg, MeasureTheory.integral_const_mul]
  have hvar : (∫ θ, V θ ∂planarAngles) = Q/(2*2) := by
    unfold V Q
    rw [integral_integral_swap hL]
    simp_rw [show ∀ θ z, L (θ,z) = (planarProj θ z)^2 from fun _ _ ↦ rfl,
      integral_sq_planarProj_avg, integral_div]
    ring
  have hpoint (θ : ℝ) : G θ ≤ 2*Real.sqrt (V θ/3) := by
    let f := planarProj θ
    let ν := Measure.map f μ
    have hf : Measurable f := (continuous_planarProj_fixed θ).measurable
    have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
    have hF2 : Integrable (fun z ↦ (f z)^2) μ := by
      refine hZ2.mono' ((continuous_planarProj_fixed θ).pow 2).aestronglyMeasurable ?_
      filter_upwards [] with p
      change |(f p)^2| ≤ ‖p‖^2
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (planarProj_abs_le _ _) 2
    have hν2 : MemLp (fun x : ℝ ↦ x - 0) 2 ν := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).2
      apply (integrable_map_measure (by fun_prop) hf.aemeasurable).2
      change Integrable (fun z : ℂ ↦ (f z - 0)^2) μ
      simpa only [sub_zero] using hF2
    have Hg := gini_real ν 0 hν2
    have hZouter : StronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ, |x-y| ∂ν) :=
      StronglyMeasurable.integral_prod_right (f := fun x y : ℝ ↦ |x-y|)
        ((show Continuous (Function.uncurry (fun x y : ℝ ↦ |x-y|)) by fun_prop).stronglyMeasurable)
    simp only [sub_zero] at Hg
    rw [integral_map hf.aemeasurable hZouter.aestronglyMeasurable,
      integral_map hf.aemeasurable (show AEStronglyMeasurable (fun x : ℝ ↦ x^2) ν by fun_prop)] at Hg
    have Hmap (z : ℂ) : (∫ y : ℝ, |f z-y| ∂ν) = ∫ w : ℂ, |f z-f w| ∂μ :=
      integral_map hf.aemeasurable
        ((show Continuous (fun y : ℝ ↦ |f z-y|) by fun_prop).aestronglyMeasurable)
    simp_rw [Hmap] at Hg
    change (∫ z : ℂ, ∫ w : ℂ, |planarProj θ z-planarProj θ w| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ a : ℂ, f a ^ 2 ∂μ) / 3) at Hg
    simp_rw [← planarProj_sub θ] at Hg
    have hFixed : Integrable (fun xy : ℂ × ℂ ↦ |f (xy.1-xy.2)|) μ₂ := by
      refine hPair.mono' (((continuous_planarProj_fixed θ).comp
        (continuous_fst.sub continuous_snd)).abs.aestronglyMeasurable) ?_
      filter_upwards [] with xy
      rw [Real.norm_eq_abs, abs_abs]
      exact planarProj_abs_le _ _
    have hGF : (∫ z : ℂ, ∫ w : ℂ, |f (z-w)| ∂μ ∂μ) = G θ :=
      (integral_prod _ hFixed).symm
    change (∫ z : ℂ, ∫ w : ℂ, |f (z-w)| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ a : ℂ, f a ^ 2 ∂μ) / 3) at Hg
    rwa [hGF] at Hg
  have hN : ∀ᵐ θ ∂planarAngles, 0 ≤ V θ :=
    Filter.Eventually.of_forall fun θ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)
  have h := directional_gini planarAngles V G hL.integral_prod_left hN
    hK.integral_prod_left (Filter.Eventually.of_forall hpoint) M Q
    (2/Real.pi) 2 (by positivity)
    (integral_nonneg (fun _ ↦ norm_nonneg _)) (by norm_num) hmean hvar
  convert h using 1
  dsimp [Q]
  field_simp
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_complex
namespace DistanceVarianceGini
open scoped ComplexConjugate

theorem complex_dist_sq_moment (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hZ : MemLp (fun z : ℂ ↦ ‖z‖) 2 μ) :
    (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖^2 ∂μ.prod μ) =
      2 * (∫ z : ℂ, ‖z‖^2 ∂μ) - 2 * ‖∫ z : ℂ, z ∂μ‖^2 := by
  have hZ2 : Integrable (fun z : ℂ ↦ ‖z‖^2) μ :=
    (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).1 hZ
  have hL : MemLp (fun z : ℂ ↦ z) 2 μ := (memLp_norm_iff (by fun_prop)).1 hZ
  have hI : Integrable (fun z : ℂ ↦ z) μ := hL.integrable (by norm_num)
  have hJ : Integrable (fun z : ℂ ↦ conj z) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
  have hL2 : Integrable (fun xy : ℂ × ℂ ↦ xy.1 * conj xy.2) (μ.prod μ) :=
    hI.smul_prod hJ
  have hLR : Integrable (fun xy : ℂ × ℂ ↦ (xy.1 * conj xy.2).re) (μ.prod μ) :=
    Complex.reCLM.integrable_comp hL2
  simp_rw [Complex.sq_norm (_-_), Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  have A := integral_sub ((hZ2.comp_fst μ).add (hZ2.comp_snd μ)) (hLR.const_mul 2)
  simp only [Pi.add_apply] at A
  rw [A, integral_add (hZ2.comp_fst μ) (hZ2.comp_snd μ), (integral_fun_fst (μ := μ) (ν := μ) (fun z : ℂ ↦ ‖z‖^2)),
    (integral_fun_snd (μ := μ) (ν := μ) (fun z : ℂ ↦ ‖z‖^2)),
    MeasureTheory.integral_const_mul]
  have hR : (∫ xy : ℂ × ℂ, (xy.1 * conj xy.2).re ∂μ.prod μ) =
      (∫ xy : ℂ × ℂ, xy.1 * conj xy.2 ∂μ.prod μ).re :=
    Complex.reCLM.integral_comp_comm hL2
  rw [hR, integral_prod_mul (fun z : ℂ ↦ z) (fun z : ℂ ↦ conj z), integral_conj]
  have H (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [H]
  simp [Measure.real]
  ring

theorem gini_complex_centered (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hZ : MemLp (fun z : ℂ ↦ ‖z‖) 2 μ) (hmean : (∫ z : ℂ, z ∂μ) = 0) :
    (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖ ∂μ.prod μ)^2 ≤
      (Real.pi^2/12) * (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖^2 ∂μ.prod μ) := by
  rw [complex_dist_sq_moment μ hZ, hmean]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero]
  convert gini_complex μ hZ using 1
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_complex_centered

open MeasureTheory Set Metric
open scoped ENNReal

namespace VarianceCut

theorem capped_integral_ge_restrict_of_threshold
    {X : Type*} [MeasurableSpace X] {α ω : Measure X} [IsProbabilityMeasure α]
    (S : Set X) (hS : MeasurableSet S) [IsProbabilityMeasure (ω.restrict S)]
    (hcap : α ≤ ω) (f : X → ℝ) (τ : ℝ)
    (hfa : Integrable f α) (hfs : Integrable f (ω.restrict S))
    (hIn : ∀ x ∈ S, f x ≤ τ) (hOut : ∀ x ∉ S, τ ≤ f x) :
    (∫ x, f x ∂(ω.restrict S)) ≤ (∫ x, f x ∂α) := by
  let p (x : X) := f x - τ
  have hpA : Integrable p α := hfa.sub (integrable_const τ)
  have hpS : Integrable p (ω.restrict S) := hfs.sub (integrable_const τ)
  have hsplit := integral_add_compl hS hpA
  have hin :
      (∫ x, p x ∂(ω.restrict S)) ≤ (∫ x, p x ∂(α.restrict S)) := by
    have hn : 0 ≤ᵐ[ω.restrict S] fun x => -p x := by
      filter_upwards [ae_restrict_mem (μ := ω) hS] with x hx
      exact neg_nonneg.mpr (sub_nonpos.mpr (hIn x hx))
    have h := integral_mono_measure (Measure.restrict_mono (by rfl) hcap) hn hpS.neg
    simpa only [integral_neg, neg_le_neg_iff] using h
  have hout : 0 ≤ᵐ[α.restrict Sᶜ] p := by
    filter_upwards [ae_restrict_mem (μ := α) hS.compl] with x hx
    exact sub_nonneg.mpr (hOut x hx)
  have h0 := integral_nonneg_of_ae hout
  have hnorm (γ : Measure X) [IsProbabilityMeasure γ] (hf : Integrable f γ) :
      (∫ x, p x ∂γ) = (∫ x, f x ∂γ) - τ := by
    unfold p
    rw [integral_sub hf (integrable_const τ)]
    simp
  have hfA := hnorm α hfa
  have hfS := hnorm (ω.restrict S) hfs
  linarith only [hin, hsplit, h0, hfA, hfS]

theorem planar_ball_strict_of_secants_and_reference_moments
    {c : ℝ≥0∞} {α : Measure ℂ}
    (hα : CenteredCappedLaw c α)
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (T : ℝ)
    (hin : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖z‖^2 - 2 * distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) z ≤ T)
    (hout : ∀ z : ℂ, 1 < ‖z‖ →
      T ≤ ‖z‖^2 - 2 * distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) z)
    (hsecond : (∫ z : ℂ, ‖z‖^2 ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) = 1/2)
    (hmeanlo : 17/20 ≤ innerSpaceMean ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
      ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (hmeanhi : innerSpaceMean ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
      ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) ≤ 91/100)
    (hne : α ≠ (c • (volume : Measure ℂ)).restrict (closedBall 0 1)) :
    pairDistanceVariance ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) <
      pairDistanceVariance α := by
  let S : Set ℂ := closedBall 0 1
  let ν : Measure ℂ := (c • (volume : Measure ℂ)).restrict S
  let _ : IsProbabilityMeasure α := hα.probability
  let _ : IsProbabilityMeasure ν := hν.probability
  let A : ℝ := ∫ z : ℂ, ‖z‖^2 ∂α
  let M := innerSpaceMean α α
  let m := innerSpaceMean ν ν
  change (∫ z : ℂ, ‖z‖^2 ∂ν) = 1/2 at hsecond
  change 17/20 ≤ m at hmeanlo
  change m ≤ 91/100 at hmeanhi
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hpA := integrable_distancePotential α ν hα.firstMoment hν.firstMoment
  have hpN := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have hlin := capped_integral_ge_restrict_of_threshold S isClosed_closedBall.measurableSet hα.cap
    (fun z : ℂ => ‖z‖^2 - 2 * distancePotential ν z) T (hα.h₂.sub (hpA.const_mul 2))
    (hν.h₂.sub (hpN.const_mul 2))
    (fun z hz => hin z (by simpa [S, mem_closedBall, dist_zero_right] using hz))
    (fun z hz => hout z (lt_of_not_ge (fun h => hz (by simpa [S, mem_closedBall, dist_zero_right] using h))))
  rw [integral_sub hν.h₂ (hpN.const_mul 2), integral_sub hα.h₂ (hpA.const_mul 2),
    integral_const_mul, integral_const_mul, hsecond] at hlin
  have hdef := distance_mean_deficit_strict α ν hα.firstMoment hν.firstMoment hne
  change M - m < _ at hdef
  have hdef' : M - m < A - 1/2 := by dsimp [A]; linarith
  change pairDistanceVariance ν < pairDistanceVariance α
  unfold pairDistanceVariance
  rw [centered_pair_square ν hν.firstMoment hν.h₂ hν.centered,
    centered_pair_square α hα.firstMoment hα.h₂ hα.centered, hsecond]
  change 2 * (1/2) - m^2 < 2 * A - M^2
  by_cases hsmall : M + m ≤ 2
  · have hδ := capped_linear_cost_bathtub α (c • (volume : Measure ℂ)) S
      isClosed_closedBall.measurableSet hα.cap (fun z : ℂ => ‖z‖^2) 1 hα.h₂ hν.h₂
      (fun z hz => by have hh : ‖z‖ ≤ 1 := by simpa [S, mem_closedBall, dist_zero_right] using hz
                      nlinarith [norm_nonneg z])
      (fun z hz => by
        have hh : 1 < ‖z‖ := lt_of_not_ge (fun h => hz (by simpa [S, mem_closedBall, dist_zero_right] using h))
        nlinarith)
    have hδ' := hδ.1
    change (∫ z : ℂ, ‖z‖^2 ∂ν) ≤ A at hδ'
    rw [hsecond] at hδ'
    have hmul := mul_lt_mul_of_pos_right hdef' (show 0 < M+m by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ') (sub_nonneg.mpr hsmall)]
  · have h2 : MemLp (fun z : ℂ => ‖z‖) 2 α := by
      apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1
      simpa [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_natCast] using hα.h₂
    have hG := DistanceVarianceGini.gini_complex_centered α h2 hα.centered
    rw [centered_pair_square α hα.firstMoment hα.h₂ hα.centered] at hG
    change M^2 ≤ Real.pi^2/12 * (2*A) at hG
    have hpi : Real.pi^2 / 12 ≤ 121/147 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d4]
    have hsum : 2-m < M := by linarith
    have hx : M^2 ≤ (121/147) * (2*A) := hG.trans (mul_le_mul_of_nonneg_right hpi (by
      dsimp [A]; positivity))
    have hy : (2-m)^2 < M^2 := by nlinarith
    have hz : 0 ≤ (m-17/20)*((1+26/121)*(m+17/20)-4*(26/121)) :=
      mul_nonneg (by linarith) (by linarith)
    have hcmp : 1-m^2 < (26/121)*(2-m)^2 := by nlinarith
    linarith

end VarianceCut
#print axioms VarianceCut.planar_ball_strict_of_secants_and_reference_moments

open MeasureTheory Set Filter
open scoped Laplacian Topology ENNReal

namespace VarianceRadialCalculus

/-- A smooth radial function with Laplacian at most two in the plane,
after subtracting half the squared radius, decreases in radius. -/
theorem planar_radial_secants_of_laplacian (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f)
    (hrad : ∀ z : ℂ, f z = f (‖z‖ • (1 : ℂ))) (hΔ : ∀ z : ℂ, Δ f z ≤ 2) :
    ∀ r s : ℝ, 0 ≤ r → r ≤ s →
      f (s • (1 : ℂ)) - s^2/2 ≤ f (r • (1 : ℂ)) - r^2/2 := by
  let F (r : ℝ) := f (r • (1 : ℂ))
  let G (r : ℝ) := F r - r^2/2
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.smul contDiff_const)
  have hG : Differentiable ℝ G := (hF.differentiable (by norm_num)).sub
    (((differentiable_id.pow 2).div_const 2))
  have hfc : Continuous (deriv F) :=
    (hF.continuous_deriv (by norm_num))
  have hg' (r : ℝ) : deriv G r = deriv F r - r := by
    have hD : HasDerivAt (fun t : ℝ => t^2/2) r r := by
      have hp : HasDerivAt (fun t : ℝ => t*t) (r+r) r := by
        simpa only [id_eq, mul_one, one_mul] using (hasDerivAt_id r).fun_mul (hasDerivAt_id r)
      have hdp := hp.div_const 2
      rw [show (r+r)/2 = r by ring] at hdp
      simpa only [pow_two] using hdp
    exact (((hF.differentiable (by norm_num) r).hasDerivAt).sub hD).deriv
  have hg (T : ℝ) : ∀ r : ℝ, 0 < r → r ≤ T → deriv F r - r ≤ 0 := by
    apply scalar_nonpos_of_weighted_deriv (k := 1) one_pos (fun r => deriv F r - r) (hfc.sub continuous_id).continuousOn
    intro r hr _
    have eq := laplacian_radial_restriction f hf (1 : ℂ) (by simp) hrad r hr
    change Δ f (r • (1 : ℂ)) = deriv (deriv F) r +
      ((Module.finrank ℝ ℂ : ℝ)-1)/r*deriv F r at eq
    rw [Complex.finrank_real_complex] at eq
    norm_num at eq
    have hm := hΔ (r • (1 : ℂ))
    norm_num at hm
    rw [eq] at hm
    have hm' := mul_le_mul_of_nonneg_left hm hr.le
    have hr' : r * (r⁻¹ * deriv F r) = deriv F r := by field_simp
    have hh : deriv F r - r + r*(deriv (deriv F) r - 1) ≤ 0 := by
      rw [mul_add, hr'] at hm'
      linarith
    refine ⟨_, hh, ?_⟩
    have hF' : Differentiable ℝ (deriv F) := hF.differentiable_deriv_two
    simp only [Real.rpow_one]
    simpa only [id_eq, one_mul] using (hasDerivAt_id r).fun_mul (((hF' r).hasDerivAt).fun_sub (hasDerivAt_id r))
  intro r s hr hrs
  change G s ≤ G r
  apply (antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) s) hG.continuous.continuousOn
    (fun x _ => (hG x).differentiableWithinAt) ?_) ⟨hr,hrs⟩ ⟨hr.trans hrs,le_rfl⟩ hrs
  intro x hx
  rw [interior_Icc] at hx
  rw [hg']
  exact hg s x hx.1 hx.2.le

end VarianceRadialCalculus
#print axioms VarianceRadialCalculus.planar_radial_secants_of_laplacian

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem disk_radial_weighted_integral (f : ℝ → ℝ) :
    (∫ z : ℂ in ball 0 1, f ‖z‖) =
       2 * Real.pi * (∫ r : ℝ in (0:ℝ)..1, r * f r) := by
  rw [← integral_indicator isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let A : Set (ℝ × ℝ) := Iio (1 : ℝ) ×ˢ (Set.univ : Set ℝ)
  let B : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hA : MeasurableSet A := measurableSet_Iio.prod MeasurableSet.univ
  change (∫ p : ℝ × ℝ in B,
      p.1 • (ball (0 : ℂ) 1).indicator (fun z => f ‖z‖) (Complex.polarCoord.symm p)) = _
  have hEq : (∫ p : ℝ × ℝ in B,
      p.1 • (ball (0 : ℂ) 1).indicator (fun z => f ‖z‖) (Complex.polarCoord.symm p)) =
      ∫ p : ℝ × ℝ in B, A.indicator (fun p => p.1 * f p.1) p := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hz : (Complex.polarCoord.symm p) ∈ ball (0 : ℂ) 1 ↔ p ∈ A := by
      simp [A, mem_ball, dist_zero_right, abs_of_pos hp1]
    change p.1 • (ball (0 : ℂ) 1).indicator (fun z => f ‖z‖) (Complex.polarCoord.symm p) =
      A.indicator (fun p => p.1 * f p.1) p
    by_cases hpa : p ∈ A
    · rw [indicator_of_mem hpa, indicator_of_mem (hz.mpr hpa)]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul]
    · rw [indicator_of_notMem hpa, indicator_of_notMem (mt hz.mp hpa), smul_zero]
  rw [hEq, integral_indicator hA, Measure.restrict_restrict hA]
  have hab : A ∩ B = Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    simp [A, B, Set.prod_inter_prod, Iio_inter_Ioi]
  rw [hab, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heq : (∫ p : ℝ × ℝ, p.1 * f p.1
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi)))) =
      (∫ r : ℝ in Ioo 0 1, r * f r) * (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    simpa using (integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi)) (fun r => r * f r) (fun _ => (1 : ℝ)))
  rw [heq, setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  rw [show (∫ r : ℝ in Ioo 0 1, r * f r) = ∫ r : ℝ in (0 : ℝ)..1, r * f r by
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioo_eq_restrict_Ioc]]
  simp
  ring

end VarianceCut
#print axioms VarianceCut.disk_radial_weighted_integral

open MeasureTheory Set Metric Filter
open scoped ENNReal Laplacian Topology
namespace VarianceCut
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage

theorem closedDisk_restrict_eq_open :
    (volume : Measure ℂ).restrict (closedBall 0 1) = volume.restrict (ball 0 1) := by
  have h := Measure.addHaar_sphere (volume : Measure ℂ) 0 1
  apply Measure.restrict_congr_set
  have hnot : ∀ᵐ x : ℂ ∂volume, x ∉ sphere 0 1 := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure ℂ) (sphere 0 1) = 0
    exact h
  filter_upwards [hnot] with x hx
  have hne : dist x 0 ≠ 1 := hx
  exact propext ⟨fun hl => lt_of_le_of_ne hl hne, le_of_lt⟩

theorem disk_weighted_normalized
    {c : ℝ≥0∞} (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (f : ℝ → ℝ) :
    (∫ z : ℂ, f ‖z‖ ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) =
       2 * (∫ r : ℝ in (0:ℝ)..1, r * f r) := by
  have hVolume : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    have hh := disk_radial_weighted_integral (fun _ => 1)
    simp only [mul_one] at hh
    rw [show (∫ r : ℝ in (0:ℝ)..1, r) = 1/2 by
      simpa only [pow_one] using (show (∫ r : ℝ in (0:ℝ)..1, r^1) = 1/2 by rw [integral_pow]; norm_num)] at hh
    simp only [integral_const, smul_eq_mul, mul_one] at hh
    rw [measureReal_def, Measure.restrict_apply_univ] at hh
    rw [measureReal_def]
    linarith
  have hMass := hν.probability.measure_univ
  rw [Measure.restrict_smul, closedDisk_restrict_eq_open, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ] at hMass
  have hm' := congrArg ENNReal.toReal hMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_one, ← measureReal_def, hVolume] at hm'
  rw [Measure.restrict_smul, closedDisk_restrict_eq_open, integral_smul_measure,
    disk_radial_weighted_integral]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_comm (2:ℝ) Real.pi, ← mul_assoc, hm', one_mul]

theorem planar_regularized_radial_laplacian_bound
    {c : ℝ≥0∞}
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (ε : ℝ) (he : 0 < ε) (x : ℂ) :
      Δ (kernelAverage ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
       (radialPower ε (1/2))) x ≤ 2 := by
  let B : Set ℂ := closedBall 0 1
  let ω := c • (volume : Measure ℂ)
  let ν := ω.restrict B
  let _ : IsProbabilityMeasure ν := hν.probability
  let k (r : ℝ) := (r^2+ε)^(-1/2:ℝ) + ε*(r^2+ε)^(-3/2:ℝ)
  let K (z : ℂ) := k ‖z‖
  have hKc : Continuous K := by
    change Continuous (radialPower (E := ℂ) ε (-1/2) + ε • radialPower ε (-3/2))
    exact (radialPower_smooth ε _ he).continuous.add ((radialPower_smooth ε _ he).continuous.const_smul ε)
  have hKm {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : k s ≤ k r := by
    have hq : r^2+ε ≤ s^2+ε := by nlinarith
    exact add_le_add (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num)) he.le)
  have hI (x : ℂ) : Integrable (fun y : ℂ => K (x-y)) ν :=
    (integrable_negative_radial_translate ε he (-1/2) (by norm_num) x).add
      ((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul ε)
  have hI₀ : Integrable K ν := by
    simpa only [K, zero_sub, norm_neg] using hI 0
  let g (y : ℂ) := x-y
  have hg : Measurable g := (continuous_const.sub continuous_id).measurable
  let γ := ν.map g
  let _ : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hpres : MeasurePreserving g (volume : Measure ℂ) volume := volume.measurePreserving_sub_left x
  have hcap : γ ≤ ω := by
    unfold γ ω
    calc
      ν.map g ≤ (c • (volume : Measure ℂ)).map g := Measure.map_mono hν.cap hg
      _ = _ := by rw [Measure.map_smul, hpres.map_eq]
  have hIγ : Integrable K γ :=
    (integrable_map_measure hKc.aestronglyMeasurable hg.aemeasurable).2 (hI x)
  have hcomp := capped_integral_ge_restrict_of_threshold B isClosed_closedBall.measurableSet hcap
    (-K) (-k 1) hIγ.neg hI₀.neg
    (fun z hz => neg_le_neg (hKm (norm_nonneg _) (by simpa [B, mem_closedBall, dist_zero_right] using hz)))
    (fun z hz => neg_le_neg (hKm zero_le_one (by
      by_contra! h
      exact hz (by simpa [B, mem_closedBall, dist_zero_right] using h.le))))
  change (∫ z : ℂ, -K z ∂ν) ≤ (∫ z : ℂ, -K z ∂γ) at hcomp
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hcomp
  have hval : (∫ z, K z ∂ν) ≤ 2 := by
    change (∫ z : ℂ, k ‖z‖ ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) ≤ 2
    rw [disk_weighted_normalized hν k]
    let F (r : ℝ) := r^2 * (r^2+ε)^(-1/2:ℝ)
    have hder (r : ℝ) : HasDerivAt F (r * k r) r := by
      have ht : 0 < r^2+ε := by positivity
      have hh := (((hasDerivAt_id r).fun_pow 2).add_const ε).rpow_const (p := (-1/2:ℝ))
        (Or.inl ht.ne')
      have hh' := ((hasDerivAt_id r).fun_pow 2).fun_mul hh
      have hk := Real.rpow_add ht (-3/2:ℝ) 1
      rw [show (-3/2:ℝ)+1 = -1/2 by ring, Real.rpow_one] at hk
      norm_num at hk
      convert hh' using 1 <;> try rfl
      norm_num [k]
      rw [hk]
      ring
    have hI : IntervalIntegrable (fun r : ℝ => r*k r) volume 0 1 := by
      apply Continuous.intervalIntegrable
      have hC (q : ℝ) : Continuous (fun r : ℝ => (r^2+ε)^q) :=
        have hb : Continuous (fun r : ℝ => r^2+ε) := (continuous_pow 2).add continuous_const
        hb.rpow_const (fun r => Or.inl (show r^2+ε ≠ 0 by positivity))
      exact continuous_id.mul ((hC _).add (continuous_const.mul (hC _)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r) hI]
    simp [F]
    have h : (1+ε)^(-1/2:ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num)
        (show (1:ℝ)≤1+ε by linarith) (show (-1/2:ℝ)≤0 by norm_num)
    linarith
  change Δ (kernelAverage ν (radialPower ε (1/2))) x ≤ 2
  rw [(laplacian_radialPower_average ν ε (1/2) he le_rfl
    (regularized_norm_translate_integrable ν ε he hν.firstMoment)).2,
      laplacian_regularized_norm ε he]
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat] 
  norm_num
  have hKeq : (radialPower (E := ℂ) ε (-(1/2)) + ε • radialPower ε (-(3/2))) = K := by
    funext z
    change (‖z‖^2+ε)^(-(1/2):ℝ) + ε*(‖z‖^2+ε)^(-(3/2):ℝ) = k ‖z‖
    unfold k
    rw [show (-(1/2):ℝ) = -1/2 by ring, show (-(3/2):ℝ) = -3/2 by ring]
  rw [hKeq]
  change (∫ y : ℂ, K (x-y) ∂ν) ≤ 2
  rw [← integral_map (μ := ν) hg.aemeasurable hKc.aestronglyMeasurable]
  exact hcomp.trans hval

end VarianceCut
#print axioms VarianceCut.planar_regularized_radial_laplacian_bound

open MeasureTheory Set Metric Filter
open scoped ENNReal Laplacian Topology
namespace VarianceCut
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage

theorem planar_disk_cap_invariant (c : ℝ≥0∞) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)).map L =
      (c • (volume : Measure ℂ)).restrict (closedBall 0 1) := by
  let B : Set ℂ := closedBall 0 1
  let ω := c • (volume : Measure ℂ)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  change (ω.restrict B).map L = ω.restrict B
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isClosed_closedBall.measurableSet)]
  congr 1
  ext z
  simp [B, mem_closedBall, dist_zero_right]

theorem planar_disk_potential_minus_quadratic_antitone
    {c : ℝ≥0∞}
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) (s • (1 : ℂ))
       - s^2/2 ≤
    distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) (r • (1 : ℂ))
       - r^2/2 := by
  let ν : Measure ℂ := (c • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let _ : IsProbabilityMeasure ν := hν.probability
  let P := distancePotential ν
  have hPr : ∀ z : ℂ, P z = kernelAverage ν (fun w : ℂ => ‖w‖) z := fun _ => rfl
  change P (s • (1:ℂ)) - s^2/2 ≤ P (r • (1:ℂ)) - r^2/2
  by_contra! h
  let d : ℝ := (P (s • (1:ℂ)) - s^2/2) - (P (r • (1:ℂ)) - r^2/2)
  have hd : 0 < d := sub_pos.mpr h
  let ε := (d/2)^2
  have he : 0 < ε := by dsimp [ε]; positivity
  have hsqrt : Real.sqrt ε = d/2 := Real.sqrt_sq (by positivity)
  let f := kernelAverage ν (radialPower ε (1/2))
  have hf : ContDiff ℝ 2 f := (laplacian_radialPower_average ν ε (1/2) he le_rfl
    (regularized_norm_translate_integrable ν ε he hν.firstMoment)).1
  have hfR : ∀ z : ℂ, f z = f (‖z‖ • (1:ℂ)) := by
    intro z
    apply kernelAverage_radial ν _ (radialPower_smooth ε _ he).continuous
    · intro a b hab
      simp [radialPower, hab]
    · exact planar_disk_cap_invariant c
    · simp
  have hΔ : ∀ z : ℂ, Δ f z ≤ 2 := planar_regularized_radial_laplacian_bound hν ε he
  have hG := planar_radial_secants_of_laplacian f hf hfR hΔ r s hr hrs
  have h₁ := (regularized_norm_kernel_average_bound ν ε he hν.firstMoment (s • (1:ℂ))).1
  have h₂ := (regularized_norm_kernel_average_bound ν ε he hν.firstMoment (r • (1:ℂ))).2
  rw [← hPr] at h₁ h₂
  simp only [probReal_univ, one_mul, hsqrt] at h₂
  change P (s • (1:ℂ)) ≤ f (s • (1:ℂ)) at h₁
  change f (r • (1:ℂ)) ≤ P (r • (1:ℂ)) + d/2 at h₂
  have h₂' : f (r • (1:ℂ)) ≤ P (r • (1:ℂ)) +
       ((P (s • (1:ℂ)) - s^2/2) - (P (r • (1:ℂ)) - r^2/2))/2 := h₂
  linarith only [hG, h₁, h₂', h]

end VarianceCut
#print axioms VarianceCut.planar_disk_potential_minus_quadratic_antitone

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem planar_disk_second_reference
    {c : ℝ≥0∞}
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) :
    (∫ z : ℂ, ‖z‖^2 ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) = 1/2 := by
  rw [disk_weighted_normalized hν (fun r : ℝ => r^2)]
  have hh : (∫ r : ℝ in (0 : ℝ)..1, r * r^2) = 1/4 := by
    simp only [← pow_succ']
    rw [integral_pow]
    norm_num
  rw [hh]
  norm_num

theorem planar_disk_strict_optimality_of_mean_lower
    {c : ℝ≥0∞} {α : Measure ℂ}
    (hα : CenteredCappedLaw c α)
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (hmeanlo : 17/20 ≤ innerSpaceMean ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
      ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (hne : α ≠ (c • (volume : Measure ℂ)).restrict (closedBall 0 1)) :
    pairDistanceVariance ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) <
      pairDistanceVariance α := by
  let ν : Measure ℂ := (c • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let _ : IsProbabilityMeasure ν := hν.probability
  let P := distancePotential ν
  have hs := planar_disk_second_reference hν
  have h2 : MemLp (fun z : ℂ => ‖z‖) 2 ν := by
    apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1
    simpa [ν, Real.norm_of_nonneg (norm_nonneg _), Real.rpow_natCast] using hν.h₂
  have hG := DistanceVarianceGini.gini_complex_centered ν h2 hν.centered
  rw [centered_pair_square ν hν.firstMoment hν.h₂ hν.centered, hs] at hG
  have hmhi : innerSpaceMean ν ν ≤ 91/100 := by
    have hpi : Real.pi^2/12 < (91/100)^2 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d4]
    have hG' : (innerSpaceMean ν ν)^2 ≤ Real.pi^2/12 := by simpa [innerSpaceMean] using hG
    by_contra! hh
    nlinarith
  have hrad (z : ℂ) : P z = P (‖z‖ • (1:ℂ)) :=
    potential_eq_of_norm_eq ν (planar_disk_cap_invariant c) (by simp)
  refine planar_ball_strict_of_secants_and_reference_moments hα hν (1 - 2 * P 1)
    (fun z hz => ?_) (fun z hz => ?_) hs hmeanlo hmhi hne
  · have h := planar_disk_potential_minus_quadratic_antitone hν ‖z‖ 1 (norm_nonneg z) hz
    change P ((1:ℝ) • (1:ℂ)) - 1^2/2 ≤ P (‖z‖ • (1:ℂ)) - ‖z‖^2/2 at h
    rw [one_smul, ← hrad] at h
    change ‖z‖^2 - 2 * P z ≤ 1 - 2 * P 1
    linarith
  · have h := planar_disk_potential_minus_quadratic_antitone hν 1 ‖z‖ zero_le_one hz.le
    change P (‖z‖ • (1:ℂ)) - ‖z‖^2/2 ≤ P ((1:ℝ) • (1:ℂ)) - 1^2/2 at h
    rw [one_smul, ← hrad] at h
    change 1 - 2 * P 1 ≤ ‖z‖^2 - 2 * P z
    linarith

end VarianceCut
#print axioms VarianceCut.planar_disk_strict_optimality_of_mean_lower

namespace VarianceCut

/-- A uniformly capped unit disk, when normalized, is centered and has a finite second moment. -/
theorem planar_disk_centered_capped_of_probability {c : ℝ≥0∞}
    [IsProbabilityMeasure ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))] :
    CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) := by
  let B : Set ℂ := closedBall 0 1
  let ω := c • (volume : Measure ℂ)
  let ν := ω.restrict B
  refine ⟨inferInstance, Measure.restrict_le_self, ?_, ?_⟩
  · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := ω) (show MeasurableSet B from isClosed_closedBall.measurableSet)] with z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z]
  · let L : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ
    have hEq : ν.map L = ν := planar_disk_cap_invariant c L
    have hMap := integral_map (μ := ν) (f := (fun z : ℂ => z)) L.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [hEq] at hMap
    change (∫ z : ℂ, z ∂ν) = (∫ z : ℂ, -z ∂ν) at hMap
    rw [integral_neg] at hMap
    exact eq_of_sub_eq_zero (by
      calc
        (∫ z : ℂ, z ∂ν) - 0 = (1/2:ℂ) * ((∫ z : ℂ, z ∂ν) + (∫ z : ℂ, z ∂ν)) := by ring
        _ = 0 := by nth_rw 2 [hMap]; simp)
end VarianceCut
#print axioms VarianceCut.planar_disk_centered_capped_of_probability

namespace VarianceCut

theorem planar_closed_unit_disk_volume :
    (volume : Measure ℂ) (closedBall 0 1) = ENNReal.ofReal Real.pi := by
  have hVolOpen : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    have hh := disk_radial_weighted_integral (fun _ => 1)
    simp only [mul_one] at hh
    rw [show (∫ r : ℝ in (0:ℝ)..1, r) = 1/2 by
      simpa only [pow_one] using (show (∫ r : ℝ in (0:ℝ)..1, r^1) = 1/2 by rw [integral_pow]; norm_num)] at hh
    simp only [integral_const, smul_eq_mul, mul_one] at hh
    rw [measureReal_def, Measure.restrict_apply_univ] at hh
    rw [measureReal_def]
    linarith
  have hOpenEq : (volume : Measure ℂ) (closedBall 0 1) = volume (ball (0:ℂ) 1) := by
    have hh := congrArg (fun μ : Measure ℂ => μ univ) closedDisk_restrict_eq_open
    simpa only [Measure.restrict_apply_univ] using hh
  rw [hOpenEq, ← hVolOpen]
  exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm

theorem planar_normalized_disk_probability :
    IsProbabilityMeasure (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)) := by
  constructor
  rw [Measure.restrict_smul, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    planar_closed_unit_disk_volume]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos) ENNReal.ofReal_ne_top

theorem planar_normalized_disk_centered_capped :
    CenteredCappedLaw (ENNReal.ofReal Real.pi)⁻¹
      (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)) := by
  let _ := planar_normalized_disk_probability
  exact planar_disk_centered_capped_of_probability

end VarianceCut
#print axioms VarianceCut.planar_normalized_disk_centered_capped

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

section PlanarCenter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A capped probability law with finite second moment becomes a centered
capped law after translating its mean to the origin. -/
theorem center_capped_law {α : Measure E} [IsProbabilityMeasure α] {c : ℝ≥0∞}
    (hcap : α ≤ c • (volume : Measure E)) (h₂ : Integrable (fun z : E => ‖z‖^2) α) :
    CenteredCappedLaw c (α.map (fun z : E => -(∫ x : E, x ∂α) + z)) := by
  let m := ∫ z : E, z ∂α
  let g (z : E) := -m+z
  let ω := c • (volume : Measure E)
  have hg : Measurable g := (continuous_const.add continuous_id).measurable
  have ih₁ : Integrable (fun z : E => ‖z‖) α := by
    apply ((integrable_const (1:ℝ)).add h₂).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun z => ?_)
    change ‖‖z‖‖ ≤ 1 + ‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  have hi : Integrable (fun z : E => z) α :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 ih₁
  change CenteredCappedLaw c (α.map g)
  refine ⟨α.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · have hpr : MeasurePreserving g (volume : Measure E) volume :=
      measurePreserving_add_left volume (-m)
    change α.map g ≤ ω
    exact (Measure.map_mono hcap hg).trans (by
      unfold ω
      rw [Measure.map_smul, hpr.map_eq])
  · apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
    change Integrable (fun z : E => ‖g z‖^2) α
    apply ((h₂.const_mul (2:ℝ)).add (integrable_const (2*‖m‖^2))).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun z => ?_)
    change ‖‖g z‖^2‖ ≤ 2*‖z‖^2+2*‖m‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hz : ‖g z‖ ≤ ‖m‖+‖z‖ := by simpa [g] using norm_add_le (-m) z
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ ‖m‖+‖z‖+‖g z‖ by positivity),
      sq_nonneg (‖m‖-‖z‖)]
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    change (∫ z : E, -m+z ∂α) = 0
    rw [integral_add (integrable_const _) hi, MeasureTheory.integral_const]
    simp [m]

theorem pairDistanceVariance_map_add_left (α : Measure E) [IsProbabilityMeasure α] (a : E) :
    pairDistanceVariance (α.map (fun z => a+z)) = pairDistanceVariance α := by
  let g (z : E) := a+z
  have hg : Measurable g := (continuous_const.add continuous_id).measurable
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  have hdist : ∀ p : E × E, g p.1 - g p.2 = p.1-p.2 := by
    intro p
    exact add_sub_add_left_eq_sub p.1 p.2 a
  change pairDistanceVariance (α.map g) = pairDistanceVariance α
  unfold pairDistanceVariance innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop), integral_map hg₂ (by fun_prop)]
  change (∫ p : E × E, ‖g p.1-g p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖g p.1-g p.2‖ ∂α.prod α)^2 =
   (∫ p : E × E, ‖p.1-p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖p.1-p.2‖ ∂α.prod α)^2
  simp only [hdist]

end PlanarCenter
end VarianceCut

#print axioms VarianceCut.center_capped_law
#print axioms VarianceCut.pairDistanceVariance_map_add_left

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- Unit-disk optimality in the planar uncentered capped class, conditional only
on the scalar lower bound for the reference disk's mean pair distance. Equality
holds exactly when the competitor becomes the uniform disk after centering. -/
theorem planar_normalized_disk_optimality_of_mean_lower
    {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α)
    (hmeanlo : 17/20 ≤ innerSpaceMean
      (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1))
      (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1))) :
    let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z) = ν) := by
  let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let β := α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z)
  have hb : CenteredCappedLaw (ENNReal.ofReal Real.pi)⁻¹ β := center_capped_law hc h₂
  have hvariance : pairDistanceVariance β = pairDistanceVariance α :=
    pairDistanceVariance_map_add_left α _
  change pairDistanceVariance ν ≤ pairDistanceVariance α ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔ β = ν)
  by_cases hEq : β = ν
  · have hv : pairDistanceVariance ν = pairDistanceVariance α := by
      simpa only [hEq] using hvariance
    exact ⟨hv.le, fun _ => hEq, fun _ => hv⟩
  · have hlt := planar_disk_strict_optimality_of_mean_lower hb
        planar_normalized_disk_centered_capped hmeanlo hEq
    rw [hvariance] at hlt
    exact ⟨hlt.le, fun h => (hlt.ne h).elim, fun h => (hEq h).elim⟩

end VarianceCut
#print axioms VarianceCut.planar_normalized_disk_optimality_of_mean_lower

namespace GeometricDistanceVariance
open MeasureTheory Set
theorem disk_ball_moment_integral (n : ℕ) :
    (∫ z : ℂ in Metric.ball 0 1, ‖z‖^n) = 2 * Real.pi / (n + 2) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let A : Set (ℝ × ℝ) := Iio (1 : ℝ) ×ˢ (Set.univ : Set ℝ)
  let B : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hA : MeasurableSet A := measurableSet_Iio.prod MeasurableSet.univ
  change (∫ p : ℝ × ℝ in B,
      p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖z‖^n) (Complex.polarCoord.symm p)) = _
  have hEq : (∫ p : ℝ × ℝ in B,
      p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖z‖^n) (Complex.polarCoord.symm p)) =
      ∫ p : ℝ × ℝ in B, A.indicator (fun p => p.1 ^ (n+1)) p := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hz : (Complex.polarCoord.symm p) ∈ Metric.ball (0 : ℂ) 1 ↔ p ∈ A := by
      simp [A, Metric.mem_ball, dist_zero_right, abs_of_pos hp1]
    change p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖z‖^n) (Complex.polarCoord.symm p) =
      A.indicator (fun p => p.1 ^ (n+1)) p
    by_cases hpa : p ∈ A
    · rw [indicator_of_mem hpa, indicator_of_mem (hz.mpr hpa)]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul, pow_succ, mul_comm]
    · rw [indicator_of_notMem hpa, indicator_of_notMem (mt hz.mp hpa), smul_zero]
  rw [hEq, integral_indicator hA, Measure.restrict_restrict hA]
  have hab : A ∩ B = Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    simp [A, B, Set.prod_inter_prod, Iio_inter_Ioi]
  rw [hab, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heq : (∫ p : ℝ × ℝ, p.1 ^ (n + 1)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi)))) =
      (∫ r : ℝ in Ioo 0 1, r^(n+1)) * (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    simpa using (integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi)) (fun r => r^(n+1)) (fun _ => (1 : ℝ)))
  rw [heq, setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  rw [show (∫ r : ℝ in Ioo 0 1, r^(n+1)) = ∫ r : ℝ in (0 : ℝ)..1, r^(n+1) by
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioo_eq_restrict_Ioc]]
  rw [integral_pow]
  simp
  ring

end GeometricDistanceVariance


namespace PlanarDiskMoments

open MeasureTheory

noncomputable def lowerPolynomial (s : ℝ) :=
  (463/250)*s - (8623/6750)*s^2 + (1684/3375)*s^3 - (248/3375)*s^4

theorem lowerPolynomial_sq_le {x : ℝ} (hx : 0 ≤ x) :
    lowerPolynomial (x^2) ≤ x := by
  have heq : x - lowerPolynomial (x^2) =
      x*(x-1)^2*(2*x-3)^2*(1500+2222*x+1240*x^2+248*x^3)/13500 := by
    unfold lowerPolynomial
    ring
  have : 0 ≤ x - lowerPolynomial (x^2) := by rw [heq]; positivity
  linarith

theorem mean_lower_of_even_moments {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d : X → ℝ) (hn : 0 ≤ᵐ[μ] d) (hI : Integrable d μ)
    (hi : ∀ n : ℕ, n ∈ Finset.Icc 1 4 → Integrable (fun x => d x ^ (2*n)) μ)
    (h2 : ∫ x, d x ^ 2 ∂μ = 1) (h4 : ∫ x, d x ^ 4 ∂μ = 5/3)
    (h6 : ∫ x, d x ^ 6 ∂μ = 7/2) (h8 : ∫ x, d x ^ 8 ∂μ = 42/5) :
    (85/100 : ℝ) < ∫ x, d x ∂μ := by
  have i2 : Integrable (fun x => d x ^ 2) μ := hi 1 (by decide)
  have i4 : Integrable (fun x => d x ^ 4) μ := hi 2 (by decide)
  have i6 : Integrable (fun x => d x ^ 6) μ := hi 3 (by decide)
  have i8 : Integrable (fun x => d x ^ 8) μ := hi 4 (by decide)
  let f₂ := fun x => (463/250 : ℝ) * d x ^ 2
  let f₄ := fun x => (8623/6750 : ℝ) * d x ^ 4
  let f₆ := fun x => (1684/3375 : ℝ) * d x ^ 6
  let f₈ := fun x => (248/3375 : ℝ) * d x ^ 8
  have ih₂ : Integrable f₂ μ := i2.const_mul _
  have ih₄ : Integrable f₄ μ := i4.const_mul _
  have ih₆ : Integrable f₆ μ := i6.const_mul _
  have ih₈ : Integrable f₈ μ := i8.const_mul _
  have hl : ∀ᵐ x ∂μ, ((f₂ - f₄ + f₆ - f₈) x) ≤ d x := by
    filter_upwards [hn] with x hx
    convert lowerPolynomial_sq_le hx using 1
    unfold lowerPolynomial f₂ f₄ f₆ f₈
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hh := integral_mono_ae (((ih₂.sub ih₄).add ih₆).sub ih₈) hI hl
  rw [integral_sub' ((ih₂.sub ih₄).add ih₆) ih₈,
      integral_add' (ih₂.sub ih₄) ih₆, integral_sub' ih₂ ih₄] at hh
  dsimp [f₂, f₄, f₆, f₈] at hh
  simp only [integral_const_mul, h2, h4, h6, h8] at hh
  linarith

end PlanarDiskMoments

open MeasureTheory ComplexConjugate Finset
open scoped ENNReal
namespace PlanarDiskMoments

noncomputable def disk : Set ℂ := Metric.ball 0 1
noncomputable abbrev diskV : Measure ℂ := volume.restrict disk

theorem mixed_rotation (j k : ℕ) (h : j ≠ k) :
    (∫ z, z^j * conj z^k ∂diskV) = 0 := by
  let t := Real.pi / ((j : ℝ) - k)
  let a := Circle.exp t
  let e := rotation a
  have hjk : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hreal : (j : ℝ) * t + -(k * t) = Real.pi := by
    dsimp [t]
    field_simp
    ring
  have ha : (a : ℂ)^j * conj (a : ℂ)^k = -1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul]
    change (↑(Circle.exp t ^ j * (Circle.exp t)⁻¹ ^ k) : ℂ) = -1
    rw [← Circle.exp_neg, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul, ← Circle.exp_add]
    rw [mul_neg, hreal, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hp : e ⁻¹' disk = disk := by
    ext z
    simp [disk, Metric.mem_ball, dist_zero_right]
  have hh := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun z : ℂ => z^j * conj z^k) disk
  rw [hp] at hh
  change (∫ z, (e z)^j * conj (e z)^k ∂diskV) = _ at hh
  have hf (z : ℂ) : (e z)^j * conj (e z)^k = -(z^j * conj z^k) := by
    dsimp [e]
    simp only [map_mul, mul_pow]
    calc
      _ = ((a : ℂ)^j * conj (a : ℂ)^k) * (z^j * conj z^k) := by ring
      _ = _ := by rw [ha, neg_one_mul]
  simp_rw [hf, integral_neg] at hh
  exact CharZero.eq_neg_self_iff.mp hh.symm

theorem mixed_diagonal (j : ℕ) :
    (∫ z, z^j * conj z^j ∂diskV) = (Real.pi / (j + 1) : ℝ) := by
  have hf (z : ℂ) : z^j * conj z^j = ((‖z‖^(2*j) : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, ← pow_mul]
  simp_rw [hf, integral_complex_ofReal]
  unfold diskV disk
  rw [GeometricDistanceVariance.disk_ball_moment_integral]
  congr 1
  push_cast
  have hp : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
end PlanarDiskMoments

open MeasureTheory ComplexConjugate Finset
open scoped ENNReal
namespace PlanarDiskMoments

noncomputable def mon (j k : ℕ) (z : ℂ) := z^j * conj z^k
noncomputable def coef (n j k : ℕ) : ℂ :=
  (n.choose j : ℂ) * (n.choose k : ℂ) * (-1)^(n-j) * (-1)^(n-k)
noncomputable def term (n j k : ℕ) (z : ℂ × ℂ) : ℂ :=
  coef n j k * (mon j k z.1 * mon (n-j) (n-k) z.2)

theorem mon_integrable (j k : ℕ) : Integrable (mon j k) diskV := by
  unfold diskV disk
  apply IntegrableOn.mono_set (t := Metric.closedBall 0 1)
  · have hc : Continuous (mon j k) := by
      unfold mon
      fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · exact Metric.ball_subset_closedBall

theorem term_integrable (n j k : ℕ) : Integrable (term n j k) (diskV.prod diskV) := by
  exact ((mon_integrable j k).mul_prod (mon_integrable (n-j) (n-k))).const_mul _

theorem expansion (n : ℕ) (x y : ℂ) :
    ((‖x-y‖^(2*n) : ℝ) : ℂ) =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), term n j k (x,y) := by
  rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj,
    mul_pow, map_sub, sub_eq_add_neg x y, sub_eq_add_neg (conj x) (conj y),
    add_pow, add_pow, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [term, coef, mon]
  have hneg (u : ℂ) (r : ℕ) : (-u)^r = (-1 : ℂ)^r * u^r := by rw [← mul_pow, neg_one_mul]
  rw [hneg y (n-j), hneg (conj y) (n-k)]
  ring

theorem pair_disk_moment_complex (n : ℕ) :
    (∫ z : ℂ × ℂ, ((‖z.1-z.2‖^(2*n) : ℝ) : ℂ) ∂diskV.prod diskV) =
      ∑ j ∈ range (n+1),
        ((n.choose j : ℂ)^2 * (Real.pi / (j+1) : ℝ) *
            (Real.pi / ((↑(n-j) : ℝ)+1) : ℝ)) := by
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => term_integrable n j k))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum _ (fun k _ => term_integrable n j k)]
  rw [Finset.sum_eq_single j]
  · change (∫ z : ℂ × ℂ, coef n j j * (mon j j z.1 * mon (n-j) (n-j) z.2)
      ∂diskV.prod diskV) = _
    rw [integral_const_mul, integral_prod_mul]
    change coef n j j * ((∫ z, mon j j z ∂diskV) * ∫ z, mon (n-j) (n-j) z ∂diskV) = _
    unfold mon
    rw [mixed_diagonal, mixed_diagonal]
    unfold coef
    have he : ((-1 : ℂ) ^ (n-j))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    calc
      _ = (n.choose j : ℂ)^2 * (((-1 : ℂ) ^ (n-j))^2) *
        (Real.pi / (j+1) : ℝ) * (Real.pi / ((↑(n-j) : ℝ)+1) : ℝ) := by ring
      _ = _ := by rw [he, mul_one]
  · intro k hk hkj
    change (∫ z : ℂ × ℂ, coef n j k * (mon j k z.1 * mon (n-j) (n-k) z.2)
      ∂diskV.prod diskV) = _
    rw [integral_const_mul, integral_prod_mul]
    change coef n j k * ((∫ z, mon j k z ∂diskV) * ∫ z, mon (n-j) (n-k) z ∂diskV) = _
    rw [show (∫ z, mon j k z ∂diskV) = 0 from mixed_rotation j k hkj.symm, zero_mul, mul_zero]
  · intro h
    exact (h hj).elim

end PlanarDiskMoments

namespace PlanarDiskMoments

noncomputable abbrev uniformDisk : Measure ℂ := (ENNReal.ofReal Real.pi)⁻¹ • diskV

theorem pair_measure :
    uniformDisk.prod uniformDisk =
      ((ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal Real.pi)⁻¹) • diskV.prod diskV := by
  rw [uniformDisk, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

theorem pair_integrable (n : ℕ) :
    Integrable (fun z : ℂ × ℂ => ‖z.1-z.2‖^n) (uniformDisk.prod uniformDisk) := by
  rw [pair_measure]
  apply Integrable.smul_measure
  · unfold diskV disk
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set
      (t := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
    · have hc : Continuous (fun z : ℂ × ℂ => ‖z.1-z.2‖^n) := by fun_prop
      exact hc.continuousOn.integrableOn_compact
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    · exact Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  · exact ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos))

theorem pair_disk_moment (n : ℕ) :
    (∫ z : ℂ × ℂ, ‖z.1-z.2‖^(2*n) ∂uniformDisk.prod uniformDisk) =
      (Real.pi⁻¹ * Real.pi⁻¹) * ∑ j ∈ range (n+1),
        ((n.choose j : ℝ)^2 * (Real.pi / (j+1)) *
            (Real.pi / ((↑(n-j) : ℝ)+1))) := by
  rw [pair_measure, integral_smul_measure]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le,
    smul_eq_mul]
  congr 1
  have h := pair_disk_moment_complex n
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  simpa only [integral_complex_ofReal] using h

theorem actual_planar_disk_mean_lower :
    (85/100 : ℝ) < ∫ z : ℂ × ℂ, ‖z.1-z.2‖ ∂uniformDisk.prod uniformDisk := by
  apply mean_lower_of_even_moments
  · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  · simpa using pair_integrable 1
  · intro n _
    exact pair_integrable (2*n)
  all_goals
    first | rw [pair_disk_moment 1]
          | rw [pair_disk_moment 2]
          | rw [pair_disk_moment 3]
          | rw [pair_disk_moment 4]
    norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]
    field_simp [Real.pi_ne_zero]
    ring

end PlanarDiskMoments

#print axioms PlanarDiskMoments.actual_planar_disk_mean_lower

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem planar_reference_mean_lower :
    let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    (17/20 : ℝ) ≤ innerSpaceMean ν ν := by
  let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
  have hEq : ν = PlanarDiskMoments.uniformDisk := by
    unfold ν PlanarDiskMoments.uniformDisk PlanarDiskMoments.diskV PlanarDiskMoments.disk
    rw [Measure.restrict_smul, closedDisk_restrict_eq_open]
  change (17/20 : ℝ) ≤ innerSpaceMean ν ν
  rw [hEq]
  unfold innerSpaceMean
  linarith only [PlanarDiskMoments.actual_planar_disk_mean_lower]

theorem planar_normalized_disk_optimality
    {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z) = ν) :=
    planar_normalized_disk_optimality_of_mean_lower hc h₂ planar_reference_mean_lower

end VarianceCut
#print axioms VarianceCut.planar_normalized_disk_optimality

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

section Dilate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pairDistanceVariance_map_positive_smul (α : Measure E) [IsProbabilityMeasure α]
    {t : ℝ} (ht : 0 < t) :
    pairDistanceVariance (α.map (fun z : E => t • z)) = t^2 * pairDistanceVariance α := by
  let g (z : E) := t • z
  have hg : Measurable g := (continuous_const.smul continuous_id).measurable
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  have hdist : ∀ p : E × E, ‖g p.1 - g p.2‖ = t*‖p.1-p.2‖ := by
    intro p
    dsimp [g]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  change pairDistanceVariance (α.map g) = _
  unfold pairDistanceVariance innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop), integral_map hg₂ (by fun_prop)]
  change (∫ p : E × E, ‖g p.1-g p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖g p.1-g p.2‖ ∂α.prod α)^2 =
   t^2 * ((∫ p : E × E, ‖p.1-p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖p.1-p.2‖ ∂α.prod α)^2)
  simp_rw [hdist, mul_pow, MeasureTheory.integral_const_mul]
  ring

theorem finite_second_moment_map_positive_smul (α : Measure E) {t : ℝ} (ht : 0 < t)
    (h₂ : Integrable (fun z : E => ‖z‖^2) α) :
    Integrable (fun z : E => ‖z‖^2) (α.map (fun z : E => t • z)) := by
  have hg : Measurable (fun z : E => t • z) := (continuous_const.smul continuous_id).measurable
  apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
  change Integrable (fun z : E => ‖t • z‖^2) α
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] using h₂.const_mul (t^2)

end Dilate

theorem planar_map_radius_to_unit_cap {r : ℝ} (hr : 0 < r) :
    (((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).map
      (fun z : ℂ => r⁻¹ • z)) =
     (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) := by
  rw [Measure.map_smul, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _), smul_smul]
  have hprod : (ENNReal.ofReal (Real.pi*r^2))⁻¹ * ENNReal.ofReal (r^2) =
      (ENNReal.ofReal Real.pi)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (show 0 < Real.pi*r^2 by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (show 0 ≤ Real.pi*r^2 by positivity)),
      ← ENNReal.ofReal_inv_of_pos Real.pi_pos]
    congr 1
    field_simp [hr.ne', Real.pi_ne_zero]
  rw [hprod]

theorem planar_map_radius_to_unit_disk {r : ℝ} (hr : 0 < r) :
    ((((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict
      (closedBall 0 r)).map (fun z : ℂ => r⁻¹ • z)) =
     ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1) := by
  let g (z : ℂ) := r⁻¹ • z
  let ω := (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)
  let ω' := (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' (closedBall (0:ℂ) 1) = closedBall (0:ℂ) r := by
    ext z
    change dist (g z) 0 ≤ 1 ↔ dist z 0 ≤ r
    rw [dist_zero_right, dist_zero_right]
    change ‖(r⁻¹:ℝ) • z‖ ≤ 1 ↔ ‖z‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    constructor
    · intro h
      simpa only [one_mul] using (div_le_iff₀ hr).mp h
    · intro h
      apply (div_le_iff₀ hr).mpr
      simpa only [one_mul] using h
  change (ω.restrict (closedBall 0 r)).map g = ω'.restrict (closedBall 0 1)
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isClosed_closedBall.measurableSet)]
  rw [show ω.map g = ω' from planar_map_radius_to_unit_cap hr]

end VarianceCut
#print axioms VarianceCut.pairDistanceVariance_map_positive_smul
#print axioms VarianceCut.planar_map_radius_to_unit_disk

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem planar_disk_radius_transfer
    (hcore : ∀ {α : Measure ℂ} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) →
      Integrable (fun z : ℂ => ‖z‖^2) α →
      let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
      pairDistanceVariance ν ≤ pairDistanceVariance α ∧
        (pairDistanceVariance ν = pairDistanceVariance α ↔
          α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z) = ν))
    {r : ℝ} (hr : 0 < r) {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)
    let ν₁ := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    let α₁ := α.map (fun z : ℂ => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁) := by
  let ν := ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)
  let ν₁ := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let g (z : ℂ) := r⁻¹ • z
  let α₁ := α.map g
  have hmap : ν.map g = ν₁ := planar_map_radius_to_unit_disk hr
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure α₁ := α.isProbabilityMeasure_map hg.aemeasurable
  let _ : IsProbabilityMeasure ν := by
    have hp := planar_normalized_disk_probability.measure_univ
    change ν₁ univ = 1 at hp
    rw [← hmap, Measure.map_apply hg MeasurableSet.univ, preimage_univ] at hp
    exact ⟨hp⟩
  have hcap : α₁ ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) :=
    (Measure.map_mono hc hg).trans_eq (planar_map_radius_to_unit_cap hr)
  have h₂' : Integrable (fun z : ℂ => ‖z‖^2) α₁ :=
    finite_second_moment_map_positive_smul α (inv_pos.mpr hr) h₂
  have hαv : pairDistanceVariance α₁ = r⁻¹^2 * pairDistanceVariance α :=
    pairDistanceVariance_map_positive_smul α (inv_pos.mpr hr)
  have hνv : pairDistanceVariance ν₁ = r⁻¹^2 * pairDistanceVariance ν := by
    rw [← hmap]
    exact pairDistanceVariance_map_positive_smul ν (inv_pos.mpr hr)
  have hp : 0 < r⁻¹^2 := by positivity
  have opt := hcore hcap h₂'
  change (pairDistanceVariance ν₁ ≤ pairDistanceVariance α₁) ∧
    (pairDistanceVariance ν₁ = pairDistanceVariance α₁ ↔
      α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁) at opt
  rw [hνv, hαv] at opt
  change (pairDistanceVariance ν ≤ pairDistanceVariance α) ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔
      α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁)
  refine ⟨le_of_mul_le_mul_left opt.1 hp, ?_⟩
  rw [← opt.2]
  exact ⟨fun h => congrArg (fun t : ℝ => r⁻¹^2*t) h, mul_left_cancel₀ hp.ne'⟩

end VarianceCut
#print axioms VarianceCut.planar_disk_radius_transfer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- At every positive radius, the disk minimizes pair-distance variance in the
corresponding planar capped probability class. Equality means the normalized
competitor is the unit disk after centering. -/
theorem planar_disk_optimality_at_radius
    {r : ℝ} (hr : 0 < r) {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)
    let ν₁ := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    let α₁ := α.map (fun z : ℂ => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁) :=
  planar_disk_radius_transfer (fun {_} [_] => planar_normalized_disk_optimality) hr hc h₂

end VarianceCut
#print axioms VarianceCut.planar_disk_optimality_at_radius

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

noncomputable def planarUniformOn (S : Set ℂ) : Measure ℂ :=
  ((volume : Measure ℂ) S)⁻¹ • (volume : Measure ℂ).restrict S

theorem planarUniformOn_probability (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    IsProbabilityMeasure (planarUniformOn S) := by
  constructor
  rw [planarUniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hS0 hST

theorem planar_uniform_set_to_radius
    (hcore : ∀ {r : ℝ}, 0 < r → ∀ {α : Measure ℂ} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ) →
      Integrable (fun z : ℂ => ‖z‖^2) α →
      pairDistanceVariance (((ENNReal.ofReal (Real.pi*r^2))⁻¹ •
        (volume : Measure ℂ)).restrict (closedBall 0 r)) ≤ pairDistanceVariance α)
    (S : Set ℂ) (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞)
    (hS₂ : Integrable (fun z : ℂ => ‖z‖^2) ((volume : Measure ℂ).restrict S)) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      pairDistanceVariance (planarUniformOn S) := by
  let v := (volume : Measure ℂ) S
  let r := Real.sqrt (v.toReal / Real.pi)
  have h0 : 0 < v.toReal := ENNReal.toReal_pos hS0 hST
  have hq : 0 < v.toReal / Real.pi := div_pos h0 Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrv : Real.pi*r^2 = v.toReal := by
    unfold r
    rw [Real.sq_sqrt hq.le]
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal (Real.pi*r^2) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hdvol : (volume : Measure ℂ) (closedBall 0 r) = v := by
    rw [Measure.addHaar_closedBall' volume 0 hr.le, Complex.finrank_real_complex,
      planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm, hVr]
  let _ := planarUniformOn_probability S hS0 hST
  have hcap : planarUniformOn S ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ) := by
    rw [planarUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : ℂ => ‖z‖^2) (planarUniformOn S) :=
    hS₂.smul_measure (ENNReal.inv_ne_top.mpr hS0)
  have h := hcore hr hcap h₂
  change pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
    pairDistanceVariance (planarUniformOn S)
  rwa [planarUniformOn, hdvol, ← hVr, ← Measure.restrict_smul]

end VarianceCut

open MeasureTheory Set Metric
namespace VarianceCut

/-- Among bounded planar regions of given positive area, the equal-area disk
minimizes the variance of the distance between two independent uniform points. -/
theorem planar_bounded_set_disk_variance (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hbounded : Bornology.IsBounded S) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      pairDistanceVariance (planarUniformOn S) := by
  obtain ⟨R,hR⟩ := hbounded.subset_closedBall (0:ℂ)
  have hST := ne_of_lt ((measure_mono hR).trans_lt measure_closedBall_lt_top :
    (volume : Measure ℂ) S < ⊤)
  have hi : Integrable (fun z : ℂ => ‖z‖^2) ((volume : Measure ℂ).restrict S) := by
    have hh : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  exact planar_uniform_set_to_radius
    (fun {r} hr {α} [_] hc h₂ => (planar_disk_optimality_at_radius (r := r) (α := α) hr hc h₂).1)
    S hS0 hST hi

end VarianceCut
#print axioms VarianceCut.planar_bounded_set_disk_variance

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- Finite second moment of an independent pair distance implies finite
second moment of the law about the origin, with no bounded-support assumption. -/
theorem coordinate_second_moment_of_pair_second
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {α : Measure E} [IsProbabilityMeasure α]
    (h : Integrable (fun p : E × E => ‖p.1-p.2‖^2) (α.prod α)) :
    Integrable (fun z : E => ‖z‖^2) α := by
  obtain ⟨y,hy⟩ := h.prod_left_ae.exists
  apply ((hy.const_mul (2:ℝ)).add (integrable_const (2*‖y‖^2))).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun z => ?_)
  change ‖‖z‖^2‖ ≤ 2*‖z-y‖^2+2*‖y‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz : ‖z‖ ≤ ‖z-y‖+‖y‖ := by simpa using norm_add_le (z-y) y
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ ‖z-y‖+‖y‖+‖z‖ by positivity),
    sq_nonneg (‖z-y‖-‖y‖)]

end VarianceCut
#print axioms VarianceCut.coordinate_second_moment_of_pair_second

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- The source-shaped planar result: every positive-finite-area region with a
finite pair-distance second moment has variance at least that of the equal-area disk.
No boundedness or coordinate-moment hypothesis is imposed on the region. -/
theorem planar_finite_area_set_disk_variance (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞)
    (hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn S).prod (planarUniformOn S))) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      pairDistanceVariance (planarUniformOn S) := by
  let _ := planarUniformOn_probability S hS0 hST
  have hi := coordinate_second_moment_of_pair_second hpair
  unfold planarUniformOn at hi
  have hi' := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hST)
    (ENNReal.inv_ne_top.mpr hS0)).mp hi
  exact planar_uniform_set_to_radius
    (fun {r} hr {α} [_] hc h₂ => (planar_disk_optimality_at_radius (r := r) (α := α) hr hc h₂).1)
    S hS0 hST hi'

/-- Extended variance convention: if pair-distance squared is not integrable,
the variance functional is assigned the value ∞, rather than using the
totalized real-valued Bochner integral outside its finite-moment domain. -/
noncomputable def extendedPairDistanceVariance (α : Measure ℂ) : ℝ≥0∞ := by
  classical
  exact if Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (α.prod α)
    then ENNReal.ofReal (pairDistanceVariance α) else ∞

theorem pair_second_moment_of_coordinate_second
    {α : Measure ℂ} [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (α.prod α) := by
  apply (((h₂.comp_fst α).const_mul (2:ℝ)).add
    ((h₂.comp_snd α).const_mul (2:ℝ))).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun p => ?_)
  change ‖‖p.1-p.2‖^2‖ ≤ 2*‖p.1‖^2+2*‖p.2‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz := norm_sub_le p.1 p.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ ‖p.1‖+‖p.2‖+‖p.1-p.2‖ by positivity), sq_nonneg (‖p.1‖-‖p.2‖)]

/-- Positive finite area is enough for the planar region comparison when the
variance is extended by ∞ outside its finite-moment domain. -/
theorem planar_finite_area_set_disk_extended_variance (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    extendedPairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      extendedPairDistanceVariance (planarUniformOn S) := by
  classical
  let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos)
  let B : Set ℂ := closedBall 0 r
  let ν := planarUniformOn B
  let α := planarUniformOn S
  change extendedPairDistanceVariance ν ≤ extendedPairDistanceVariance α
  by_cases hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (α.prod α)
  · have hB0 : (volume : Measure ℂ) B ≠ 0 := (Metric.measure_closedBall_pos volume _ hr).ne'
    have hBT : (volume : Measure ℂ) B ≠ ∞ := measure_closedBall_lt_top.ne
    let _ : IsProbabilityMeasure ν := planarUniformOn_probability B hB0 hBT
    have hB₂ : Integrable (fun z : ℂ => ‖z‖^2) ((volume : Measure ℂ).restrict B) := by
      have hC : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
      exact hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
    have hν₂ : Integrable (fun z : ℂ => ‖z‖^2) ν := hB₂.smul_measure (ENNReal.inv_ne_top.mpr hB0)
    have hνp := pair_second_moment_of_coordinate_second hν₂
    simp only [extendedPairDistanceVariance, if_pos hνp, if_pos hpair]
    exact ENNReal.ofReal_le_ofReal (planar_finite_area_set_disk_variance S hS0 hST hpair)
  · simp [extendedPairDistanceVariance, hpair]

end VarianceCut
#print axioms VarianceCut.planar_finite_area_set_disk_variance
#print axioms VarianceCut.planar_finite_area_set_disk_extended_variance

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem restrict_eq_restrict_measurable_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    μ.restrict S = μ.restrict T ↔ S =ᵐ[μ] T := by
  refine ⟨?_, Measure.restrict_congr_set⟩
  intro e
  rw [ae_eq_set]
  constructor
  · have h := congrArg (fun (ν : Measure X) => ν (S \ T)) e
    rw [Measure.restrict_apply (hS.diff hT), Measure.restrict_apply (hS.diff hT)] at h
    have h₁ : (S \ T) ∩ S = S \ T := inter_eq_left.mpr sdiff_subset
    have h₂ : (S \ T) ∩ T = ∅ := by ext x; simp
    simpa only [h₁,h₂,measure_empty] using h
  · have h := congrArg (fun (ν : Measure X) => ν (T \ S)) e.symm
    rw [Measure.restrict_apply (hT.diff hS), Measure.restrict_apply (hT.diff hS)] at h
    have h₁ : (T \ S) ∩ T = T \ S := inter_eq_left.mpr sdiff_subset
    have h₂ : (T \ S) ∩ S = ∅ := by ext x; simp
    simpa only [h₁,h₂,measure_empty] using h

theorem planarUniformOn_ae_eq {S T : Set ℂ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hv : (volume : Measure ℂ) S = volume T)
    (h0 : (volume : Measure ℂ) S ≠ 0) (ht : (volume : Measure ℂ) S ≠ ∞) :
    planarUniformOn S = planarUniformOn T ↔ S =ᵐ[(volume : Measure ℂ)] T := by
  unfold planarUniformOn
  rw [← hv, ← restrict_eq_restrict_measurable_iff hS hT]
  refine ⟨?_, fun e => by rw [e]⟩
  intro e
  have h := congrArg (fun (ν : Measure ℂ) => (volume S : ℝ≥0∞) • ν) e
  simpa only [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul] using h

theorem planarUniformOn_closedBall_map_add_left (a : ℂ) (r : ℝ) :
    (planarUniformOn (closedBall 0 r)).map (fun z : ℂ => a + z) =
      planarUniformOn (closedBall a r) := by
  let g (z : ℂ) := a + z
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' closedBall a r = closedBall 0 r := by
    ext z
    change dist (a+z) a ≤ r ↔ dist z 0 ≤ r
    simp
  have hmap : (volume : Measure ℂ).map g = volume :=
    (measurePreserving_add_left volume a).map_eq
  have hvol : (volume : Measure ℂ) (closedBall a r) = volume (closedBall (0:ℂ) r) := by
    calc
      _ = ((volume : Measure ℂ).map g) (closedBall a r) := by rw [hmap]
      _ = _ := by rw [Measure.map_apply hg isClosed_closedBall.measurableSet, hpre]
  unfold planarUniformOn
  rw [hvol, Measure.map_smul]
  congr 1
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU,
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isClosed_closedBall.measurableSet),
    hmap]

end VarianceCut
#print axioms VarianceCut.planarUniformOn_ae_eq
#print axioms VarianceCut.planarUniformOn_closedBall_map_add_left

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- Equality at the planar optimum is precisely agreement almost everywhere
with a translated disk of the same area, in the finite-moment case. -/
theorem planar_finite_area_set_disk_variance_eq_iff (S : Set ℂ) (hS : MeasurableSet S)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞)
    (hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn S).prod (planarUniformOn S))) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) =
      pairDistanceVariance (planarUniformOn S) ↔
    ∃ a : ℂ, S =ᵐ[(volume : Measure ℂ)] closedBall a r := by
  let v := (volume : Measure ℂ) S
  let r := Real.sqrt (v.toReal / Real.pi)
  have hq : 0 < v.toReal / Real.pi := div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrv : Real.pi*r^2 = v.toReal := by
    unfold r
    rw [Real.sq_sqrt hq.le]
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal (Real.pi*r^2) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hvol (a : ℂ) : (volume : Measure ℂ) (closedBall a r) = v := by
    rw [Measure.addHaar_closedBall' volume a hr.le, Complex.finrank_real_complex,
      planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm, hVr]
  let α := planarUniformOn S
  let ν := planarUniformOn (closedBall 0 r)
  let g (z : ℂ) := r⁻¹ • z
  let h (z : ℂ) := r • z
  have hg : Measurable g := by unfold g; fun_prop
  have hh : Measurable h := by unfold h; fun_prop
  let μ := α.map g
  let m : ℂ := ∫ x : ℂ, x ∂μ
  let _ : IsProbabilityMeasure α := planarUniformOn_probability S hS0 hST
  let _ : IsProbabilityMeasure ν := planarUniformOn_probability _
    (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hcap : α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ) := by
    change planarUniformOn S ≤ _
    rw [planarUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : ℂ => ‖z‖^2) α := coordinate_second_moment_of_pair_second hpair
  have hν : ν = ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r) := by
    change planarUniformOn (closedBall 0 r) = _
    rw [planarUniformOn, hvol, hVr, Measure.restrict_smul]
  have hu := planar_map_radius_to_unit_disk hr
  change (((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)).map g = _ at hu
  rw [← hν] at hu
  have he := (planar_disk_optimality_at_radius (r := r) hr hcap h₂).2
  change pairDistanceVariance
      (((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r))
        = pairDistanceVariance α ↔ μ.map (fun z : ℂ => -m + z) = _ at he
  rw [← hν, ← hu] at he
  have hcomp : h ∘ g = id := by
    funext z
    change r • (r⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmap (ρ : Measure ℂ) : (ρ.map g).map h = ρ := by
    rw [Measure.map_map hh hg, hcomp, Measure.map_id]
  change pairDistanceVariance ν = pairDistanceVariance α ↔ _
  constructor
  · intro eq
    have eq' := he.mp eq
    let j (z : ℂ) := m + z
    let k (z : ℂ) := -m + z
    let t (z : ℂ) := r • m + z
    have hj : Measurable j := by unfold j; fun_prop
    have hk : Measurable k := by unfold k; fun_prop
    have ht : Measurable t := by unfold t; fun_prop
    have hcancel : j ∘ k = id := by funext z; simp [j, k, ← add_assoc]
    have hmove : h ∘ j = t ∘ h := by
      funext z
      change r • (m + z) = r • m + r • z
      exact smul_add r m z
    change μ.map k = ν.map g at eq'
    have hm : μ = (ν.map g).map j := by
      have q := congrArg (fun (ρ : Measure ℂ) => ρ.map j) eq'
      rwa [Measure.map_map hj hk, hcancel, Measure.map_id] at q
    have ha : α = ν.map t := by
      calc
        α = μ.map h := (hmap α).symm
        _ = ((ν.map g).map j).map h := congrArg (fun (ρ : Measure ℂ) => ρ.map h) hm
        _ = ((ν.map g).map h).map t := by
          rw [Measure.map_map hh hj, hmove, Measure.map_map ht hh]
        _ = ν.map t := by rw [hmap]
    have hb := planarUniformOn_closedBall_map_add_left (r • m) r
    change ν.map t = _ at hb
    rw [hb] at ha
    exact ⟨r • m, (planarUniformOn_ae_eq hS isClosed_closedBall.measurableSet
      (hvol _).symm hS0 hST).mp ha⟩
  · rintro ⟨a, ha⟩
    have hm := (planarUniformOn_ae_eq hS isClosed_closedBall.measurableSet
      (hvol a).symm hS0 hST).mpr ha
    have hb := planarUniformOn_closedBall_map_add_left a r
    rw [← hb] at hm
    rw [show α = ν.map (fun z : ℂ => a + z) from hm, pairDistanceVariance_map_add_left]

end VarianceCut
#print axioms VarianceCut.planar_finite_area_set_disk_variance_eq_iff

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace VarianceCut

theorem evariance_eq_extendedPairDistanceVariance (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    evariance (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) = extendedPairDistanceVariance μ := by
  classical
  have hM : AEStronglyMeasurable (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hI := memLp_two_iff_integrable_sq hM
  unfold extendedPairDistanceVariance
  split_ifs with h
  · have hp := hI.mpr h
    rw [← hp.ofReal_variance_eq, variance_eq_sub hp]
    rfl
  · exact evariance_eq_top hM (fun q => h (hI.mp q))

theorem pairDistanceVariance_nonneg_planar (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (μ.prod μ)) :
    0 ≤ pairDistanceVariance μ := by
  have hM : AEStronglyMeasurable (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hEq := variance_eq_sub ((memLp_two_iff_integrable_sq hM).mpr h)
  rw [← show variance (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) = pairDistanceVariance μ from hEq]
  exact variance_nonneg _ _

theorem planar_finite_area_set_disk_extended_variance_eq_iff (S : Set ℂ) (hS : MeasurableSet S)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    extendedPairDistanceVariance (planarUniformOn (closedBall 0 r)) =
      extendedPairDistanceVariance (planarUniformOn S) ↔
    ∃ a : ℂ, S =ᵐ[(volume : Measure ℂ)] closedBall a r := by
  classical
  let v := (volume : Measure ℂ) S
  let r := Real.sqrt (v.toReal / Real.pi)
  have hq : 0 < v.toReal / Real.pi := div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrv : Real.pi*r^2 = v.toReal := by
    unfold r
    rw [Real.sq_sqrt hq.le]
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal (Real.pi*r^2) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hvol (a : ℂ) : (volume : Measure ℂ) (closedBall a r) = v := by
    rw [Measure.addHaar_closedBall' volume a hr.le, Complex.finrank_real_complex,
      planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm, hVr]
  have prob (a : ℂ) : IsProbabilityMeasure (planarUniformOn (closedBall a r)) :=
    planarUniformOn_probability _ (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hpairB (a : ℂ) : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn (closedBall a r)).prod (planarUniformOn (closedBall a r))) := by
    let _ := prob a
    apply pair_second_moment_of_coordinate_second
    have hc : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall a r)).smul_measure
      (ENNReal.inv_ne_top.mpr (by rw [hvol]; exact hS0))
  let _ := prob 0
  let _ := planarUniformOn_probability S hS0 hST
  change extendedPairDistanceVariance (planarUniformOn (closedBall 0 r)) =
      extendedPairDistanceVariance (planarUniformOn S) ↔ _
  by_cases hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn S).prod (planarUniformOn S))
  · simp only [extendedPairDistanceVariance, if_pos (hpairB 0), if_pos hpair]
    rw [ENNReal.ofReal_eq_ofReal_iff (pairDistanceVariance_nonneg_planar _ (hpairB 0))
        (pairDistanceVariance_nonneg_planar _ hpair)]
    exact planar_finite_area_set_disk_variance_eq_iff S hS hS0 hST hpair
  · constructor
    · simp [extendedPairDistanceVariance, hpairB 0, hpair]
    · rintro ⟨a, ha⟩
      have hb := (planarUniformOn_ae_eq hS isClosed_closedBall.measurableSet
        (hvol a).symm hS0 hST).mpr ha
      exact False.elim (hpair (by rw [hb]; exact hpairB a))

end VarianceCut
#print axioms VarianceCut.evariance_eq_extendedPairDistanceVariance
#print axioms VarianceCut.planar_finite_area_set_disk_extended_variance_eq_iff

open MeasureTheory Set
open scoped ENNReal Polynomial
namespace DiskMeanProof

theorem integral_sqrt_eq_of_pow_moments {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hfb : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 4) (hgb : ∀ᵐ y ∂ν, g y ∈ Icc (0:ℝ) 4)
    (hm : ∀ n : ℕ, (∫ x, f x ^ n ∂μ) = ∫ y, g y ^ n ∂ν) :
    (∫ x, Real.sqrt (f x) ∂μ) = ∫ y, Real.sqrt (g y) ∂ν := by
  have aux {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4) :
      ∀ n : ℕ, Integrable (fun z => h z ^ n) ρ := by
    intro n
    apply (integrable_const (4^n : ℝ)).mono' (hh.pow_const n).aestronglyMeasurable
    filter_upwards [hb] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_pow_left₀ hz.1 hz.2 _
  have saux {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4) :
      Integrable (fun z => Real.sqrt (h z)) ρ := by
    apply (integrable_const (Real.sqrt 4)).mono'
      (Real.continuous_sqrt.measurable.comp_aemeasurable hh).aestronglyMeasurable
    filter_upwards [hb] with z hz
    change ‖Real.sqrt (h z)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hz.2
  have hpoly (p : ℝ[X]) :
      (∫ x, p.eval (f x) ∂μ) = ∫ y, p.eval (g y) ∂ν := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum (f := fun i x => p.coeff i * f x ^ i) _
      (fun i _ => (aux hf hfb i).const_mul _),
      integral_finsetSum (f := fun i y => p.coeff i * g y ^ i) _
      (fun i _ => (aux hg hgb i).const_mul _)]
    simp_rw [integral_const_mul, hm]
  have pai {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4)
      (p : ℝ[X]) : Integrable (fun z => p.eval (h z)) ρ := by
    simp only [Polynomial.eval_eq_sum_range]
    exact integrable_finsetSum _ (fun i _ => (aux hh hb i).const_mul _)
  have bound {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4)
      (p : ℝ[X]) {δ : ℝ}
      (hp : ∀ t ∈ Icc (0:ℝ) 4, |p.eval t - Real.sqrt t| < δ) :
      |(∫ z, p.eval (h z) ∂ρ) - (∫ z, Real.sqrt (h z) ∂ρ)| ≤ δ := by
    rw [← integral_sub (pai hh hb p) (saux hh hb), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ z, ‖p.eval (h z) - Real.sqrt (h z)‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Z, δ ∂ρ := by
        apply integral_mono_ae ((pai hh hb p).sub (saux hh hb)).norm (integrable_const _)
        filter_upwards [hb] with z hz
        exact (hp _ hz).le
      _ = δ := by simp
  by_contra H
  let ε := |(∫ x, Real.sqrt (f x) ∂μ) - (∫ y, Real.sqrt (g y) ∂ν)| / 2
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr H)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 4 Real.sqrt
    Real.continuous_sqrt.continuousOn (ε/2) (by positivity)
  have hx := abs_le.mp (bound hf hfb p hp)
  have hy := abs_le.mp (bound hg hgb p hp)
  rw [← hpoly p] at hy
  have ha : |(∫ x, Real.sqrt (f x) ∂μ) - (∫ y, Real.sqrt (g y) ∂ν)| ≤ ε :=
    abs_le.mpr ⟨by linarith [hx.2,hy.1], by linarith [hx.1,hy.2]⟩
  dsimp [ε] at ha hε
  linarith

end DiskMeanProof
open MeasureTheory Set Finset
open scoped ENNReal
namespace DiskMeanProof

theorem choose_central_step (n : ℕ) :
    (((2*(n+1)).choose (n+1) : ℕ) : ℝ) * ((n:ℝ)+1) =
      2 * (((2*n).choose n : ℕ) : ℝ) * (2*(n:ℝ)+1) := by
  have a := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1-n=n+1 by omega] at a
  have b := Nat.add_one_mul_choose_eq (2*n+1) n
  rw [show 2*n+1+1=2*(n+1) by omega] at b
  have A : ((2*n).choose n : ℝ) * ((2*(n:ℝ))+1) =
      ((2*n+1).choose n : ℝ) * ((n:ℝ)+1) := by exact_mod_cast a
  have B : (2*((n:ℝ)+1)) * ((2*n+1).choose n : ℝ) =
      ((2*(n+1)).choose (n+1) : ℝ) * ((n:ℝ)+1) := by exact_mod_cast b
  nlinarith only [A,B]

theorem sin_even_integral (n : ℕ) :
    (∫ x : ℝ in 0..Real.pi, Real.sin x ^ (2*n)) =
     Real.pi * ((2*n).choose n : ℝ) / 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, integral_sin_pow, ih]
    simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul,
      sub_self, zero_div, zero_add, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ]
    have H := choose_central_step n
    rw [show 2*(n+1) = 2*n+2 by omega] at H
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    have hn' : (2*(n:ℝ)+2) ≠ 0 := by positivity
    have hp : (4:ℝ)^n ≠ 0 := by positivity
    have hRatio : ((2*n+2).choose (n+1) : ℝ) =
        2 * ((2*n).choose n : ℝ) * (2*(n:ℝ)+1) / ((n:ℝ)+1) :=
      (eq_div_iff hn).2 H
    rw [hRatio]
    field_simp
    ring

theorem choose_weight_div (n j : ℕ) (hj : j ≤ n) :
    (n.choose j : ℝ) / ((j:ℝ)+1) = ((n+1).choose (n-j) : ℝ) / ((n:ℝ)+1) := by
  have a := Nat.add_one_mul_choose_eq n j
  rw [← Nat.choose_symm (show j+1 ≤ n+1 by omega),
    show n+1-(j+1) = n-j by omega] at a
  have aa : ((n:ℝ)+1) * (n.choose j : ℝ) =
      ((n+1).choose (n-j) : ℝ) * ((j:ℝ)+1) := by exact_mod_cast a
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linarith only [aa]

theorem disk_choose_sum (n : ℕ) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ)^2 / (((j:ℝ)+1) * (((n-j:ℕ):ℝ)+1))) =
     ((2*n+2).choose n : ℝ) / ((n:ℝ)+1)^2 := by
  have hV := Nat.add_choose_eq (n+1) (n+1) n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show n+1+(n+1)=2*n+2 by omega] at hV
  have hV' : ((2*n+2).choose n : ℝ) =
      ∑ j ∈ range (n+1), ((n+1).choose j : ℝ) * ((n+1).choose (n-j) : ℝ) := by
    exact_mod_cast hV
  rw [hV', Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  have hsym := Nat.choose_symm hj'
  calc
    _ = ((n.choose j : ℝ) / ((j:ℝ)+1)) *
          ((n.choose (n-j) : ℝ) / (((n-j:ℕ):ℝ)+1)) := by rw [hsym, div_mul_div_comm, sq]
    _ = _ := by
      rw [choose_weight_div n j hj', choose_weight_div n (n-j) (Nat.sub_le _ _),
        show n-(n-j)=j by omega, div_mul_div_comm, ← sq, mul_comm ((n+1).choose (n-j) : ℝ)]

end DiskMeanProof

open MeasureTheory Set
open scoped ENNReal
namespace DiskMeanProof

def radialWeight (u : ℝ) : ℝ := 4*u*(1-u^2)
noncomputable def angleWeight (t : ℝ) : ℝ := (2 / Real.pi) * Real.sin t^2
noncomputable def radialLaw : Measure ℝ :=
    ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity (fun u => ENNReal.ofReal (radialWeight u))
noncomputable def angleLaw : Measure ℝ :=
    ((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).withDensity (fun t => ENNReal.ofReal (angleWeight t))

theorem radialLaw_pow (k : ℕ) :
    (∫ u : ℝ, u^k ∂radialLaw) = 8 / ((k+2:ℝ) * (k+4:ℝ)) := by
  unfold radialLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold radialWeight; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  calc
    _ = ∫ u : ℝ in Ioc 0 1, 4*(u^(k+1)-u^(k+3)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hout : 0 ≤ radialWeight u := by
        unfold radialWeight
        exact mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr
          (by simpa only [one_pow] using pow_le_pow_left₀ hu.1.le hu.2 2))
      change (ENNReal.ofReal (radialWeight u)).toReal • u^k = 4*(u^(k+1)-u^(k+3))
      rw [ENNReal.toReal_ofReal hout, smul_eq_mul, radialWeight,
        show k+3 = (k+1)+2 by omega, pow_add u k 1, pow_add u (k+1) 2, pow_add u k 1]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
      simp only [one_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      rw [zero_pow (show k+1+1 ≠ 0 by omega), zero_pow (show k+3+1 ≠ 0 by omega)]
      have hv : 0 < (k:ℝ)+2 := by positivity
      have hw : 0 < (k:ℝ)+4 := by positivity
      field_simp
      ring

theorem angleLaw_sin_pow (k : ℕ) :
    (∫ t : ℝ, Real.sin t^k ∂angleLaw) =
      (2 / Real.pi) * (∫ t : ℝ in 0..Real.pi, Real.sin t^(k+2)) := by
  unfold angleLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold angleWeight; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _,
    intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  change (ENNReal.ofReal (angleWeight x)).toReal • Real.sin x^k =
    (2/Real.pi)*Real.sin x^(k+2)
  rw [ENNReal.toReal_ofReal (show 0 ≤ angleWeight x from by unfold angleWeight; positivity),
    angleWeight, smul_eq_mul, pow_add]
  ring

theorem withDensity_finite_of_ae_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : B ≠ ∞) (h : ∀ᵐ x ∂μ, f x ≤ B) :
    IsFiniteMeasure (μ.withDensity f) := by
  apply isFiniteMeasure_withDensity
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae h) (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hB.lt_top (measure_lt_top _ _)))

theorem radialLaw_prob : IsProbabilityMeasure radialLaw := by
  have hb : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 1),
      ENNReal.ofReal (radialWeight u) ≤ ENNReal.ofReal 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    unfold radialWeight
    have hx : 1-u^2 ≤ (1:ℝ) := sub_le_self _ (sq_nonneg _)
    calc
      _ ≤ (4*u)*1 := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) hu.1.le)
      _ ≤ 4 := by linarith [hu.2]
  let _ : IsFiniteMeasure radialLaw := withDensity_finite_of_ae_bound ENNReal.ofReal_ne_top hb
  have hm := radialLaw_pow 0
  simp only [pow_zero, Nat.cast_zero, zero_add, integral_const, smul_eq_mul, mul_one] at hm
  norm_num at hm
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp hm

theorem angleLaw_prob : IsProbabilityMeasure angleLaw := by
  have hb : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 Real.pi),
      ENNReal.ofReal (angleWeight u) ≤ ENNReal.ofReal (2/Real.pi) :=
    Filter.Eventually.of_forall fun u => ENNReal.ofReal_le_ofReal
      (by unfold angleWeight; exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _))
  let _ : IsFiniteMeasure angleLaw := withDensity_finite_of_ae_bound ENNReal.ofReal_ne_top hb
  have hm := angleLaw_sin_pow 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, zero_add, integral_sin_sq,
    Real.sin_zero, Real.sin_pi, zero_mul, sub_zero] at hm
  have h1 : angleLaw.real univ = 1 := hm.trans (by field_simp [Real.pi_ne_zero])
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp h1

noncomputable def modelDist (p : ℝ × ℝ) : ℝ := 2*p.1*Real.sin p.2

theorem modelDist_pow (k : ℕ) :
    (∫ p, modelDist p ^ k ∂radialLaw.prod angleLaw) =
    2^k * (8 / ((k+2:ℝ)*(k+4:ℝ))) *
      ((2/Real.pi) * (∫ t : ℝ in 0..Real.pi, Real.sin t^(k+2))) := by
  let _ := radialLaw_prob
  let _ := angleLaw_prob
  simp only [modelDist, mul_pow, ← mul_assoc]
  simp_rw [mul_assoc ((2:ℝ)^k)]
  rw [integral_const_mul, integral_prod_mul (fun u : ℝ => u^k)
    (fun t : ℝ => Real.sin t^k), radialLaw_pow, angleLaw_sin_pow]
  ring

theorem modelDist_nonneg_le_two : ∀ᵐ p ∂radialLaw.prod angleLaw, modelDist p ∈ Icc (0:ℝ) 2 := by
  let _ := radialLaw_prob
  let _ := angleLaw_prob
  have hu : ∀ᵐ u ∂radialLaw, u ∈ Ioc (0:ℝ) 1 := by
    unfold radialLaw
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem measurableSet_Ioc
  have ht : ∀ᵐ t ∂angleLaw, t ∈ Ioc (0:ℝ) Real.pi := by
    unfold angleLaw
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem measurableSet_Ioc
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : ℝ × ℝ | modelDist p ∈ Icc (0:ℝ) 2} by
    exact (show Measurable modelDist by unfold modelDist; fun_prop) measurableSet_Icc)).2
  filter_upwards [hu] with u hu
  filter_upwards [ht] with t ht
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2
  exact ⟨mul_nonneg (by linarith [hu.1]) hsin,
    (mul_le_of_le_one_right (by linarith [hu.1]) (Real.sin_le_one t)).trans (by linarith [hu.2])⟩

end DiskMeanProof

open MeasureTheory Set Metric Finset
open scoped ENNReal
namespace DiskMeanProof

theorem unitDisk_to_normalized :
    PlanarDiskMoments.uniformDisk =
      ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1) := by
  unfold PlanarDiskMoments.uniformDisk PlanarDiskMoments.diskV PlanarDiskMoments.disk
  rw [Measure.restrict_smul, VarianceCut.closedDisk_restrict_eq_open]

theorem disk_moment_simplified (n : ℕ) :
    (∫ z : ℂ × ℂ, ‖z.1-z.2‖^(2*n)
      ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk) =
      ((2*n+2).choose n : ℝ) / ((n:ℝ)+1)^2 := by
  rw [PlanarDiskMoments.pair_disk_moment, Finset.mul_sum, ← disk_choose_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h₁ : (j:ℝ)+1 ≠ 0 := by positivity
  have h₂ : ((↑(n-j) : ℝ)+1) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero]

theorem model_moment_simplified (n : ℕ) :
    (∫ p, modelDist p ^ (2*n) ∂radialLaw.prod angleLaw) =
      ((2*n+2).choose n : ℝ) / ((n:ℝ)+1)^2 := by
  rw [modelDist_pow, show 2*n+2=2*(n+1) by omega, sin_even_integral, pow_mul]
  norm_num only [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have h := Nat.choose_succ_right_eq (2*n+2) n
  rw [show 2*n+2-n=n+2 by omega] at h
  have h' : ((2*n+2).choose (n+1) : ℝ) * ((n:ℝ)+1) =
      ((2*n+2).choose n : ℝ) * ((n:ℝ)+2) := by exact_mod_cast h
  rw [show 2*(n+1)=2*n+2 by omega]
  have nz1 : (n:ℝ)+1 ≠ 0 := by positivity
  have nz2 : (n:ℝ)+2 ≠ 0 := by positivity
  have hp4 : (4:ℝ)^n ≠ 0 := by positivity
  have ha : 2*(n:ℝ)+2 = 2*((n:ℝ)+1) := by ring
  have hb : 2*(n:ℝ)+4 = 2*((n:ℝ)+2) := by ring
  rw [ha,hb]
  have hRatio : ((2*n+2).choose (n+1) : ℝ) =
      ((2*n+2).choose n : ℝ) * ((n:ℝ)+2) / ((n:ℝ)+1) :=
    (eq_div_iff nz1).2 h'
  rw [hRatio]
  field_simp [Real.pi_ne_zero]
  all_goals ring

theorem unitDisk_adist_le_two : ∀ᵐ z ∂PlanarDiskMoments.uniformDisk.prod
    PlanarDiskMoments.uniformDisk, ‖z.1-z.2‖ ≤ 2 := by
  let _ : IsProbabilityMeasure PlanarDiskMoments.uniformDisk := by
    rw [unitDisk_to_normalized]
    exact VarianceCut.planar_normalized_disk_probability
  have hm : ∀ᵐ z ∂PlanarDiskMoments.uniformDisk, z ∈ ball (0:ℂ) 1 := by
    unfold PlanarDiskMoments.uniformDisk PlanarDiskMoments.diskV PlanarDiskMoments.disk
    exact Measure.ae_smul_measure (ae_restrict_mem isOpen_ball.measurableSet) _
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet {z : ℂ × ℂ | ‖z.1-z.2‖ ≤ 2} by
    exact measurableSet_le (by fun_prop) (by fun_prop))).2
  filter_upwards [hm] with x hx
  filter_upwards [hm] with y hy
  have h₁ : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have h₂ : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
  exact (norm_sub_le x y).trans (by linarith)

theorem sin_cube_integral : (∫ x : ℝ in 0..Real.pi, Real.sin x^3) = 4/3 := by
  change (∫ x : ℝ in 0..Real.pi, Real.sin x^(1+2:ℕ)) = _
  rw [integral_sin_pow]
  norm_num [integral_sin]

/-- Exact mean distance for independent draws from the unit disk. -/
theorem unitDisk_exact_mean :
    (∫ z : ℂ × ℂ, ‖z.1-z.2‖
      ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk) = 128/(45*Real.pi) := by
  let _ : IsProbabilityMeasure PlanarDiskMoments.uniformDisk := by
    rw [unitDisk_to_normalized]
    exact VarianceCut.planar_normalized_disk_probability
  let _ := radialLaw_prob
  let _ := angleLaw_prob
  let μ := PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk
  let ν := radialLaw.prod angleLaw
  have hf : AEMeasurable (fun z : ℂ × ℂ => ‖z.1-z.2‖^2) μ :=
    (show Measurable (fun z : ℂ × ℂ => ‖z.1-z.2‖^2) by fun_prop).aemeasurable
  have hg : AEMeasurable (fun p : ℝ × ℝ => modelDist p^2) ν :=
    (show Measurable (fun p : ℝ × ℝ => modelDist p^2) by unfold modelDist; fun_prop).aemeasurable
  have hfb : ∀ᵐ z ∂μ, ‖z.1-z.2‖^2 ∈ Icc (0:ℝ) 4 := by
    filter_upwards [unitDisk_adist_le_two] with z hz
    refine ⟨sq_nonneg _, ?_⟩
    calc
      _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ = 4 := by norm_num
  have hgb : ∀ᵐ p ∂ν, modelDist p^2 ∈ Icc (0:ℝ) 4 := by
    filter_upwards [modelDist_nonneg_le_two] with p hp
    refine ⟨sq_nonneg _, ?_⟩
    calc
      _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ hp.1 hp.2 2
      _ = 4 := by norm_num
  have h := integral_sqrt_eq_of_pow_moments hf hg hfb hgb (by
    intro n
    simp only [← pow_mul]
    change (∫ z, ‖z.1-z.2‖^(2*n) ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk)
      = ∫ p, modelDist p^(2*n) ∂radialLaw.prod angleLaw
    rw [disk_moment_simplified, model_moment_simplified])
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  change (∫ z, ‖z.1-z.2‖ ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk) =
    ∫ p, Real.sqrt (modelDist p^2) ∂radialLaw.prod angleLaw at h
  rw [h]
  calc
    _ = ∫ p, modelDist p ∂radialLaw.prod angleLaw := by
      apply integral_congr_ae
      filter_upwards [modelDist_nonneg_le_two] with p hp
      exact Real.sqrt_sq hp.1
    _ = _ := by
      have hh := modelDist_pow 1
      norm_num only [Nat.reduceAdd, pow_one, Nat.cast_one] at hh
      rw [sin_cube_integral] at hh
      rw [hh]
      field_simp [Real.pi_ne_zero]
      all_goals ring

theorem unitDisk_exact_variance :
    VarianceCut.pairDistanceVariance PlanarDiskMoments.uniformDisk =
      1-(128/(45*Real.pi))^2 := by
  unfold VarianceCut.pairDistanceVariance VarianceCut.innerSpaceMean
  rw [unitDisk_exact_mean]
  have h := disk_moment_simplified 1
  norm_num at h
  rw [h]

end DiskMeanProof

#print axioms DiskMeanProof.unitDisk_exact_mean
#print axioms DiskMeanProof.unitDisk_exact_variance

open MeasureTheory Set Metric
open scoped ENNReal
namespace DiskMeanProof

noncomputable def planarC2 : ℝ := (1-(128/(45*Real.pi))^2)/Real.pi

theorem closedDisk_pairDistanceVariance_exact (r : ℝ) (hr : 0 < r) :
    VarianceCut.pairDistanceVariance (VarianceCut.planarUniformOn (closedBall 0 r)) =
      r^2 * (1-(128/(45*Real.pi))^2) := by
  let ν := VarianceCut.planarUniformOn (closedBall 0 r)
  have hv : (volume : Measure ℂ) (closedBall (0:ℂ) r) = ENNReal.ofReal (Real.pi*r^2) := by
    rw [Measure.addHaar_closedBall' volume 0 hr.le, Complex.finrank_real_complex,
      VarianceCut.planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
  let _ : IsProbabilityMeasure ν := VarianceCut.planarUniformOn_probability _
    (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  have hm : ν.map (fun z : ℂ => r⁻¹ • z) = PlanarDiskMoments.uniformDisk := by
    change (VarianceCut.planarUniformOn (closedBall 0 r)).map (fun z : ℂ => r⁻¹ • z) = _
    rw [VarianceCut.planarUniformOn, hv, ← Measure.restrict_smul, unitDisk_to_normalized]
    exact VarianceCut.planar_map_radius_to_unit_disk hr
  have eq := VarianceCut.pairDistanceVariance_map_positive_smul ν (inv_pos.mpr hr)
  rw [hm, unitDisk_exact_variance] at eq
  change VarianceCut.pairDistanceVariance ν = _
  rw [inv_pow] at eq
  have hd : VarianceCut.pairDistanceVariance ν / r^2 = 1-(128/(45*Real.pi))^2 := by
    rw [div_eq_mul_inv, mul_comm]
    exact eq.symm
  calc
    _ = (VarianceCut.pairDistanceVariance ν / r^2) * r^2 := by field_simp
    _ = _ := by rw [hd, mul_comm]

/-- The numerically explicit sharp planar coefficient in Steinerberger §28. -/
theorem sharp_planar_c2 (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    ENNReal.ofReal (planarC2 * (volume : Measure ℂ).real S) ≤
      VarianceCut.extendedPairDistanceVariance (VarianceCut.planarUniformOn S) := by
  classical
  let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
  have hq : 0 < (volume : Measure ℂ).real S / Real.pi :=
    div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  let B := closedBall (0:ℂ) r
  let ν := VarianceCut.planarUniformOn B
  let _ : IsProbabilityMeasure ν := VarianceCut.planarUniformOn_probability _
    (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  have hν : Integrable (fun z : ℂ => ‖z‖^2) ν := by
    have hC : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).smul_measure
      (ENNReal.inv_ne_top.mpr (Metric.measure_closedBall_pos volume _ hr).ne')
  have q := VarianceCut.planar_finite_area_set_disk_extended_variance S hS0 hST
  change VarianceCut.extendedPairDistanceVariance ν ≤ _ at q
  rw [VarianceCut.extendedPairDistanceVariance, if_pos
      (VarianceCut.pair_second_moment_of_coordinate_second hν)] at q
  have exactDisk := closedDisk_pairDistanceVariance_exact r hr
  change VarianceCut.pairDistanceVariance ν = _ at exactDisk
  rw [exactDisk, show r^2 = (volume : Measure ℂ).real S / Real.pi from Real.sq_sqrt hq.le] at q
  have hs : planarC2 * (volume : Measure ℂ).real S =
      ((volume : Measure ℂ).real S / Real.pi) * (1-(128/(45*Real.pi))^2) := by
    unfold planarC2
    ring
  rwa [← hs] at q

end DiskMeanProof
#print axioms DiskMeanProof.closedDisk_pairDistanceVariance_exact
#print axioms DiskMeanProof.sharp_planar_c2


open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace DiskMeanProof

/-- Sharp planar distance-variance inequality and all equality cases, using
Mathlib's extended variance. The area need not be supported in a bounded set. -/
theorem planar_area_evariance_sharp_iff (S : Set ℂ) (hS : MeasurableSet S)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    let α := VarianceCut.planarUniformOn S
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    let bound := ENNReal.ofReal (planarC2 * (volume : Measure ℂ).real S)
    let value := evariance (fun p : ℂ × ℂ => ‖p.1-p.2‖) (α.prod α)
    bound ≤ value ∧
      (bound = value ↔ ∃ a : ℂ, S =ᵐ[(volume : Measure ℂ)] closedBall a r) := by
  let α := VarianceCut.planarUniformOn S
  let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
  let ν := VarianceCut.planarUniformOn (closedBall 0 r)
  have hq : 0 < (volume : Measure ℂ).real S / Real.pi :=
    div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  let _ : IsProbabilityMeasure α := VarianceCut.planarUniformOn_probability S hS0 hST
  let _ : IsProbabilityMeasure ν := VarianceCut.planarUniformOn_probability _
    (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  have hν : Integrable (fun z : ℂ => ‖z‖^2) ν := by
    have hC : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).smul_measure
      (ENNReal.inv_ne_top.mpr (Metric.measure_closedBall_pos volume _ hr).ne')
  have hd : VarianceCut.extendedPairDistanceVariance ν =
      ENNReal.ofReal (planarC2 * (volume : Measure ℂ).real S) := by
    rw [VarianceCut.extendedPairDistanceVariance, if_pos
      (VarianceCut.pair_second_moment_of_coordinate_second hν)]
    have hx := closedDisk_pairDistanceVariance_exact r hr
    change VarianceCut.pairDistanceVariance ν = _ at hx
    rw [hx, show r^2 = (volume : Measure ℂ).real S / Real.pi from Real.sq_sqrt hq.le]
    congr 1
    unfold planarC2
    ring
  dsimp only
  rw [VarianceCut.evariance_eq_extendedPairDistanceVariance]
  refine ⟨sharp_planar_c2 S hS0 hST, ?_⟩
  rw [← hd]
  exact VarianceCut.planar_finite_area_set_disk_extended_variance_eq_iff S hS hS0 hST

end DiskMeanProof
#print axioms DiskMeanProof.planar_area_evariance_sharp_iff

