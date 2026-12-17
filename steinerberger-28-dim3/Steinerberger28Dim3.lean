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

end VarianceCut

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree

abbrev Space := WithLp 2 (ℂ × ℝ)
abbrev toSpace := @WithLp.toLp 2 (ℂ × ℝ)

theorem slice_mem_unit_ball (z : ℂ) (t : ℝ) :
    toSpace (z,t) ∈ ball (0:Space) 1 ↔
      t ∈ Ioo (-1:ℝ) 1 ∧ z ∈ ball (0:ℂ) (Real.sqrt (1-t^2)) := by
  have hn : ‖toSpace (z,t)‖^2 = ‖z‖^2 + t^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z‖^2 + ‖t‖^2 = ‖z‖^2 + t^2
    rw [Real.norm_eq_abs, sq_abs]
  simp only [mem_ball, dist_zero_right, mem_Ioo, Real.lt_sqrt (norm_nonneg z)]
  constructor
  · intro h
    have hs : ‖toSpace (z,t)‖^2 < 1 := by nlinarith [norm_nonneg (toSpace (z,t))]
    rw [hn] at hs
    have ht : t^2 < 1 := by nlinarith [sq_nonneg ‖z‖]
    have ht' : |t| < 1 := by nlinarith [abs_nonneg t, sq_abs t]
    exact ⟨abs_lt.mp ht', by linarith⟩
  · rintro ⟨_,hz⟩
    have hs : ‖toSpace (z,t)‖^2 < 1 := by rw [hn]; linarith
    nlinarith [norm_nonneg (toSpace (z,t))]

/-- Slicing the open Euclidean three-ball at real height t produces the open
complex disk of radius sqrt(1-t²). The formula includes the exact volume
preserving product normalization. -/
theorem volume_integral_unit_ball_slices (f : Space → ℝ) (hf : Continuous f) :
    (∫ p in ball (0:Space) 1, f p) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : ℂ in ball (0:ℂ) (Real.sqrt (1-t^2)), f (toSpace (z,t)) := by
  let g := toSpace
  let B := g ⁻¹' ball (0:Space) 1
  let K := closedBall (0:ℂ) 1 ×ˢ Icc (-1:ℝ) 1
  have hgp : MeasurePreserving g (volume : Measure (ℂ×ℝ)) (volume : Measure Space) :=
    WithLp.volume_preserving_toLp ℂ ℝ
  have hB : MeasurableSet B := hgp.measurable isOpen_ball.measurableSet
  have hF : Continuous (fun p : ℂ×ℝ => f (g p)) := hf.comp (WithLp.prod_continuous_toLp 2 ℂ ℝ)
  have hBK : B ⊆ K := by
    intro p hp
    obtain ⟨ht,hz⟩ := (slice_mem_unit_ball p.1 p.2).mp hp
    have hz' : ‖p.1‖^2 < 1-p.2^2 :=
      (Real.lt_sqrt (norm_nonneg _)).mp (by simpa only [mem_ball, dist_zero_right] using hz)
    have hz'' : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz'', ⟨ht.1.le,ht.2.le⟩⟩
  have hI : Integrable (B.indicator (fun p => f (g p))) (volume : Measure (ℂ×ℝ)) :=
    (integrable_indicator_iff hB).mpr
      ((hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set hBK)
  have hIP : Integrable (B.indicator (fun p => f (g p))) ((volume : Measure ℂ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, ← hgp.map_eq,
    integral_map hgp.measurable.aemeasurable (hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)]
  have hEq : (∫ p : ℂ×ℝ, (ball (0:Space) 1).indicator f (g p)) =
      ∫ p : ℂ×ℝ, B.indicator (fun p => f (g p)) p := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun p => ?_)
    change (ball (0:Space) 1).indicator f (g p) = B.indicator (fun p => f (g p)) p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem (show g p ∈ ball (0:Space) 1 from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show g p ∉ ball (0:Space) 1 from hp)]
  rw [hEq, Measure.volume_eq_prod, integral_prod_symm _ hIP,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem ht, ← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    have hiff : (z,t) ∈ B ↔ z ∈ ball (0:ℂ) (Real.sqrt (1-t^2)) :=
      (slice_mem_unit_ball z t).trans (by simp [ht])
    change B.indicator (fun p => f (g p)) (z,t) =
      (ball (0:ℂ) (Real.sqrt (1-t^2))).indicator (fun z => f (toSpace (z,t))) z
    by_cases hz : z ∈ ball (0:ℂ) (Real.sqrt (1-t^2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  · rw [indicator_of_notMem ht]
    have hZ (z : ℂ) : (z,t) ∉ B := fun hp => ht ((slice_mem_unit_ball z t).mp hp).1
    simp only [indicator_of_notMem (hZ _), integral_zero]

end VarianceDThree
#print axioms VarianceDThree.volume_integral_unit_ball_slices


open MeasureTheory Set intervalIntegral
namespace VarianceDThree

theorem axial_power_integral {r : ℝ} (hr : 0 < r) :
    (∫ z in (-1:ℝ)..1, (1+r^2-2*r*z)^(3/2:ℝ)) =
      ((r+1)^5 - |r-1|^5)/(5*r) := by
  let F (z : ℝ) := -((1+r^2-2*r*z)^(5/2:ℝ))/(5*r)
  have hd (z : ℝ) : HasDerivAt F ((1+r^2-2*r*z)^(3/2:ℝ)) z := by
    have hlin : HasDerivAt (fun z : ℝ => 1+r^2-2*r*z) (-2*r) z := by
      convert (((hasDerivAt_id z).const_mul (2*r)).const_sub (1+r^2)) using 1 <;> try rfl
      ring
    have hh := ((hlin.rpow_const (p := (5/2:ℝ)) (Or.inr (by norm_num))).neg).div_const (5*r)
    convert hh using 1 <;> try rfl
    rw [show (5/2:ℝ)-1 = 3/2 by norm_num]
    field_simp
  have hInt : IntervalIntegrable (fun z : ℝ => (1+r^2-2*r*z)^(3/2:ℝ)) volume (-1) 1 := by
    have hc : Continuous (fun z : ℝ => 1+r^2-2*r*z) := by fun_prop
    exact (hc.rpow_const (fun _ => Or.inr (by norm_num))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hInt]
  have hs (t : ℝ) : (t^2)^(5/2:ℝ) = |t|^5 := by
    rw [show (5/2:ℝ) = (1/2:ℝ)*5 by ring, Real.rpow_mul (sq_nonneg t), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
    simp
  unfold F
  rw [show (1+r^2-2*r*1) = (r-1)^2 by ring, show (1+r^2-2*r*(-1)) = (r+1)^2 by ring,
    hs, hs, abs_of_pos (show 0 < r+1 by linarith)]
  ring

theorem integral_abs_cube_of_above {a b r : ℝ} (hab : a ≤ b) (ha : r ≤ a) :
    (∫ z in a..b, |z-r|^3) = ((b-r)^4-(a-r)^4)/4 := by
  have hEq : (∫ z in a..b, |z-r|^3) = ∫ z in a..b, (z-r)^3 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    change |z-r|^3 = (z-r)^3
    rw [abs_of_nonneg (sub_nonneg.mpr (ha.trans hz.1))]
  rw [hEq]
  let F (z : ℝ) := (z-r)^4/4
  have hd (z : ℝ) : HasDerivAt F ((z-r)^3) z := by
    have hh := ((((hasDerivAt_id z).sub_const r).fun_pow 4).div_const 4)
    convert hh using 1 <;> try rfl
    norm_num
  have hI : IntervalIntegrable (fun z : ℝ => (z-r)^3) volume a b := by
    have hc : Continuous (fun z : ℝ => (z-r)^3) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hI]
  unfold F
  ring

theorem integral_abs_cube_of_below {a b r : ℝ} (hab : a ≤ b) (hb : b ≤ r) :
    (∫ z in a..b, |z-r|^3) = ((r-a)^4-(r-b)^4)/4 := by
  have hEq : (∫ z in a..b, |z-r|^3) = ∫ z in a..b, (r-z)^3 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    change |z-r|^3 = (r-z)^3
    rw [abs_of_nonpos (sub_nonpos.mpr (hz.2.trans hb)), neg_sub]
  rw [hEq]
  let F (z : ℝ) := -((r-z)^4)/4
  have hd (z : ℝ) : HasDerivAt F ((r-z)^3) z := by
    have hh := (((((hasDerivAt_id z).const_sub r).fun_pow 4).neg).div_const 4)
    convert hh using 1 <;> try rfl
    norm_num
  have hI : IntervalIntegrable (fun z : ℝ => (r-z)^3) volume a b := by
    have hc : Continuous (fun z : ℝ => (r-z)^3) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hI]
  unfold F
  ring

/-- Scalar evaluation of the axial integral obtained from slicing the uniform
three-dimensional ball into planar disks. This theorem does not itself prove the slicing identity. -/
theorem ball_axial_integral_formula {r : ℝ} (hr : 0 < r) :
    (1/2:ℝ) * (∫ z in (-1:ℝ)..1, (1+r^2-2*r*z)^(3/2:ℝ) - |z-r|^3) =
      if r ≤ 1 then 3/4+r^2/2-r^4/20 else r+1/(5*r) := by
  have hi₁ : IntervalIntegrable (fun z : ℝ => (1+r^2-2*r*z)^(3/2:ℝ)) volume (-1) 1 := by
    have hc : Continuous (fun z : ℝ => 1+r^2-2*r*z) := by fun_prop
    exact (hc.rpow_const (fun _ => Or.inr (by norm_num))).intervalIntegrable _ _
  have hc : Continuous (fun z : ℝ => |z-r|^3) := by fun_prop
  rw [intervalIntegral.integral_sub hi₁ (hc.intervalIntegrable _ _), axial_power_integral hr]
  split_ifs with h
  · have hneg : (-1:ℝ) ≤ r := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) r)
        (hc.intervalIntegrable r 1), integral_abs_cube_of_below hneg le_rfl,
      integral_abs_cube_of_above h le_rfl, abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp
    ring
  · have h' : (1:ℝ) ≤ r := le_of_not_ge h
    rw [integral_abs_cube_of_below (by norm_num) h', abs_of_nonneg (sub_nonneg.mpr h')]
    field_simp
    ring

end VarianceDThree
#print axioms VarianceDThree.ball_axial_integral_formula


open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDThree

theorem weighted_radial_complex_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : ℂ in ball 0 R, f ‖z‖) =
      2*Real.pi * ∫ u : ℝ in (0:ℝ)..R, u*f u := by
  have hv : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [measureReal_def, Complex.volume_ball]
  let F := (Iio R).indicator f
  have hEq : (∫ z : ℂ in ball 0 R, f ‖z‖) = ∫ z : ℂ, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : ℂ => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:ℂ) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:ℂ) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F, Complex.finrank_real_complex, hv]
  norm_num only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hI : (∫ u : ℝ in Ioi 0, u * F u) = (∫ u : ℝ in (0:ℝ)..R, u*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u*F u = (Iio R).indicator (fun u => u*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI, ← mul_assoc]

theorem weighted_sqrt_planar_radius_integral (a : ℝ) {R : ℝ} :
    (∫ u in (0:ℝ)..R, u*Real.sqrt (u^2+a^2)) =
      ((R^2+a^2)^(3/2:ℝ)-|a|^3)/3 := by
  let F (u : ℝ) := ((u^2+a^2)^(3/2:ℝ))/3
  have hd (u : ℝ) : HasDerivAt F (u*Real.sqrt (u^2+a^2)) u := by
    have hu := ((hasDerivAt_id u).fun_pow 2).add_const (a^2)
    have h := (hu.rpow_const (p := (3/2:ℝ)) (Or.inr (by norm_num))).div_const 3
    convert h using 1 <;> try rfl
    norm_num [Real.sqrt_eq_rpow]
    ring
  have hC : Continuous (fun u : ℝ => u*Real.sqrt (u^2+a^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hC.intervalIntegrable _ _)]
  have hpow : (a^2)^(3/2:ℝ) = |a|^3 := by
    rw [show (3/2:ℝ) = (1/2:ℝ)*3 by ring, Real.rpow_mul (sq_nonneg a), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
    simp
  unfold F
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, hpow]
  ring

end VarianceDThree
#print axioms VarianceDThree.weighted_radial_complex_ball_integral
#print axioms VarianceDThree.weighted_sqrt_planar_radius_integral


open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDThree

noncomputable def axis (r : ℝ) : Space := toSpace (0,r)

theorem norm_axis_sub_toSpace (r t : ℝ) (z : ℂ) :
    ‖axis r-toSpace (z,t)‖ = Real.sqrt (‖z‖^2+(r-t)^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (axis r-toSpace (z,t)))]
  congr 1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:ℂ)-z‖^2+‖r-t‖^2 = ‖z‖^2+(r-t)^2
  simp [Real.norm_eq_abs, sq_abs]

theorem ball_axis_potential_raw (r : ℝ) :
    (∫ p : Space in ball 0 1, ‖axis r-p‖) =
     (2*Real.pi/3) * (∫ t in (-1:ℝ)..1, (1+r^2-2*r*t)^(3/2:ℝ)-|t-r|^3) := by
  rw [volume_integral_unit_ball_slices _ (by fun_prop)]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : ℂ in ball (0:ℂ) (Real.sqrt (1-t^2)),
        ‖axis r-toSpace (z,t)‖) =
       ∫ t : ℝ in Ioo (-1:ℝ) 1, (2*Real.pi/3) * ((1+r^2-2*r*t)^(3/2:ℝ)-|t-r|^3) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp_rw [norm_axis_sub_toSpace]
    rw [weighted_radial_complex_ball_integral (fun u : ℝ => Real.sqrt (u^2+(r-t)^2))
      (Real.sqrt_nonneg _), weighted_sqrt_planar_radius_integral]
    have hrad : (Real.sqrt (1-t^2))^2+(r-t)^2=1+r^2-2*r*t := by
      have h' : |t| < 1 := abs_lt.mpr ht
      have ht' : t^2 < 1 := by nlinarith [abs_nonneg t, sq_abs t]
      rw [Real.sq_sqrt (by linarith : 0 ≤ 1-t^2)]
      ring
    rw [hrad, abs_sub_comm t r]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]

theorem finrank_space : Module.finrank ℝ Space = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ×ℝ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]
  
theorem volume_ball_three_unit : (volume : Measure Space) (ball 0 1) =
    ENNReal.ofReal (4*Real.pi/3) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) finrank_space]
  norm_num [finrank_space, Nat.doubleFactorial]
  congr 1
  ring

end VarianceDThree

#print axioms VarianceDThree.ball_axis_potential_raw
#print axioms VarianceDThree.volume_ball_three_unit

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDThree
theorem weighted_radial_three_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Space in ball 0 R, f ‖z‖) =
      4*Real.pi * ∫ u : ℝ in (0:ℝ)..R, u^2*f u := by
  have hv : (volume : Measure Space).real (ball 0 1) = 4*Real.pi/3 := by
    rw [measureReal_def, volume_ball_three_unit, ENNReal.toReal_ofReal (by positivity)]
  let F := (Iio R).indicator f
  have hEq : (∫ z : Space in ball 0 R, f ‖z‖) = ∫ z : Space, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : Space => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:Space) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:Space) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F, finrank_space, hv]
  norm_num only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hI : (∫ u : ℝ in Ioi 0, u^2 * F u) = (∫ u : ℝ in (0:ℝ)..R, u^2*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^2*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^2*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^2*F u = (Iio R).indicator (fun u => u^2*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring


noncomputable def normalizedBallThree : Measure Space :=
  (ENNReal.ofReal (4*Real.pi/3))⁻¹ • volume.restrict (ball (0:Space) 1)

theorem radial_integral_normalized_ball_three (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖ ∂normalizedBallThree) = 3 * (∫ u in (0:ℝ)..1, u^2*f u) := by
  rw [normalizedBallThree, MeasureTheory.integral_smul_measure, weighted_radial_three_ball_integral _ zero_le_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 4*Real.pi/3 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem radial_moment_normalized_ball_three (n : ℕ) :
    (∫ z : Space, ‖z‖^n ∂normalizedBallThree) = 3 / ((n:ℝ)+3) := by
  rw [radial_integral_normalized_ball_three (fun u : ℝ => u^n)]
  simp_rw [← pow_add]
  rw [integral_pow]
  norm_num
  congr 1
  ring

/-- Exact distance potential of the normalized three-ball at an axial point. -/
theorem normalized_ball_three_axis_potential {r : ℝ} (hr : 0 ≤ r) :
    (∫ p : Space, ‖axis r-p‖ ∂normalizedBallThree) =
      if r ≤ 1 then 3/4+r^2/2-r^4/20 else r+1/(5*r) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hAx : axis 0 = 0 := rfl
    rw [hAx]
    simp only [zero_sub, norm_neg]
    have h := radial_moment_normalized_ball_three 1
    norm_num at h ⊢
    exact h
  · have heq : (∫ p : Space, ‖axis r-p‖ ∂normalizedBallThree) =
        (1/2:ℝ) * (∫ t in (-1:ℝ)..1, (1+r^2-2*r*t)^(3/2:ℝ)-|t-r|^3) := by
      rw [normalizedBallThree, MeasureTheory.integral_smul_measure, ball_axis_potential_raw]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 4*Real.pi/3 by positivity), smul_eq_mul]
      field_simp [Real.pi_ne_zero]
      ring
    rw [heq, ball_axial_integral_formula hp]

end VarianceDThree
#print axioms VarianceDThree.radial_moment_normalized_ball_three
#print axioms VarianceDThree.normalized_ball_three_axis_potential


open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDThree

theorem vertical_integral_normalized_ball_three (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p : Space, f p.snd ∂normalizedBallThree) =
      (3/4:ℝ) * (∫ t in (-1:ℝ)..1, (1-t^2)*f t) := by
  rw [normalizedBallThree, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices (fun p : Space => f p.snd) (hf.comp (WithLp.continuous_snd 2 ℂ ℝ))]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : ℂ in ball (0:ℂ) (Real.sqrt (1-t^2)), f (toSpace (z,t)).snd) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, Real.pi*((1-t^2)*f t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hb : 0 ≤ 1-t^2 := by
      have ht' : |t| < 1 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    change (∫ z : ℂ in ball (0:ℂ) (Real.sqrt (1-t^2)), f t) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_ball, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hb]
    simp
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 4*Real.pi/3 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem vertical_moment_normalized_ball_three (n : ℕ) :
    (∫ p : Space, |p.snd|^n ∂normalizedBallThree) = 3 / (((n:ℝ)+1)*((n:ℝ)+3)) := by
  rw [vertical_integral_normalized_ball_three (fun t : ℝ => |t|^n) (by fun_prop)]
  let g (t : ℝ) := (1-t^2)*|t|^n
  change (3/4:ℝ)*(∫ t in (-1:ℝ)..1, g t) = _
  have hg : Continuous g := by unfold g; fun_prop
  have hneg (t : ℝ) : g (-t) = g t := by
    dsimp [g]
    simp
  have he :
      (∫ t in (-1:ℝ)..0, g t) = ∫ t in (0:ℝ)..1, g t := by
    have h := intervalIntegral.integral_comp_neg (f := g) (a := (0:ℝ)) (b := 1)
    simpa only [hneg, neg_zero] using h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-1) 0)
    (hg.intervalIntegrable 0 1), he]
  have hpos : (∫ t in (0:ℝ)..1, g t) = ∫ t in (0:ℝ)..1, t^n - t^(2+n) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change (1-t^2)*|t|^n = t^n - t^(2+n)
    rw [abs_of_nonneg ht.1, pow_add]
    ring
  rw [hpos, intervalIntegral.integral_sub (intervalIntegrable_pow _) (intervalIntegrable_pow _),
    integral_pow, integral_pow]
  norm_num
  field_simp
  ring

end VarianceDThree
#print axioms VarianceDThree.vertical_integral_normalized_ball_three
#print axioms VarianceDThree.vertical_moment_normalized_ball_three

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDThree

theorem normalized_ball_three_probability : IsProbabilityMeasure normalizedBallThree := by
  constructor
  rw [normalizedBallThree, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_ball_three_unit]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem normalized_ball_three_ae_unit :
    ∀ᵐ p ∂normalizedBallThree, p ∈ ball (0:Space) 1 := by
  rw [normalizedBallThree, ← Measure.restrict_smul]
  exact ae_restrict_mem isOpen_ball.measurableSet

theorem normalized_ball_three_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    normalizedBallThree.map L = normalizedBallThree := by
  let B : Set Space := ball 0 1
  let ω := (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hν : normalizedBallThree = ω.restrict B := by
    simp [normalizedBallThree, ω, B]
  rw [hν]
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isOpen_ball.measurableSet)]
  congr 1
  ext z
  simp [B, mem_ball, dist_zero_right]

theorem norm_axis (r : ℝ) : ‖axis r‖ = |r| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:ℂ)‖^2 + ‖r‖^2 = |r|^2
  simp [Real.norm_eq_abs]

theorem normalized_ball_three_potential (x : Space) :
    (∫ p : Space, ‖x-p‖ ∂normalizedBallThree) =
      if ‖x‖ ≤ 1 then 3/4+‖x‖^2/2-‖x‖^4/20 else ‖x‖+1/(5*‖x‖) := by
  let ν := normalizedBallThree
  have he : ‖x‖ = ‖axis ‖x‖‖ := by rw [norm_axis, abs_of_nonneg (norm_nonneg _)]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({x-axis ‖x‖} : Set Space)).orthogonal.reflection
  have hL : L x = axis ‖x‖ := Submodule.reflection_sub he
  have hnorm : ∀ z : Space, ‖x-z‖ = ‖L x - L z‖ := by
    intro z
    rw [← L.map_sub, L.norm_map]
  change (∫ p : Space, ‖x-p‖ ∂ν) = _
  calc
    _ = ∫ z, ‖L x-L z‖ ∂ν := by simp_rw [hnorm]
    _ = ∫ z, ‖L x-z‖ ∂(ν.map L) := by
      have hc : Continuous (fun z : Space => ‖L x-z‖) := by fun_prop
      exact (integral_map (μ := ν) L.continuous.measurable.aemeasurable hc.aestronglyMeasurable).symm
    _ = _ := by
      rw [show ν.map L = ν from normalized_ball_three_invariant L, hL]
      exact normalized_ball_three_axis_potential (norm_nonneg x)

theorem normalized_ball_three_pair_mean :
    (∫ p : Space × Space, ‖p.1-p.2‖ ∂normalizedBallThree.prod normalizedBallThree) = 36/35 := by
  let ν := normalizedBallThree
  let _ : IsProbabilityMeasure ν := normalized_ball_three_probability
  have h₁ : Integrable (fun p : Space => ‖p‖) ν := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_ball_three_ae_unit] with p hp
    have hh : ‖p‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hp
    change ‖‖p‖‖ ≤ 1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hh.le
  have hi : Integrable (fun p : Space × Space => ‖p.1-p.2‖) (ν.prod ν) := by
    apply ((h₁.comp_fst ν).add (h₁.comp_snd ν)).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun p => ?_)
    change ‖‖p.1-p.2‖‖ ≤ ‖p.1‖+‖p.2‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _
  change (∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) = _
  rw [integral_prod _ hi]
  have heq : (∫ x : Space, (∫ y : Space, ‖x-y‖ ∂ν) ∂ν)
      = ∫ x : Space, 3/4+‖x‖^2/2-‖x‖^4/20 ∂ν := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [normalized_ball_three_ae_unit] with x hx
    have hh : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa only [mem_ball,dist_zero_right] using hx).le
    exact (normalized_ball_three_potential x).trans (if_pos hh)
  rw [heq]
  rw [radial_integral_normalized_ball_three (fun t : ℝ => 3/4+t^2/2-t^4/20)]
  have hfun : (fun t : ℝ => t^2*(3/4+t^2/2-t^4/20)) =
      (fun t : ℝ => (3/4)*t^2+(1/2)*t^4-(1/20)*t^6) := by funext t; ring
  rw [hfun]
  have hc (a : ℝ) (n : ℕ) :
      IntervalIntegrable (fun t : ℝ => a*t^n) volume 0 1 := by
    have hC : Continuous (fun t : ℝ => a*t^n) := by fun_prop
    exact hC.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hc _ _).add (hc _ _)) (hc _ _),
    intervalIntegral.integral_add (hc _ _) (hc _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

end VarianceDThree
#print axioms VarianceDThree.normalized_ball_three_potential
#print axioms VarianceDThree.normalized_ball_three_pair_mean

namespace VarianceDThree

noncomputable def profile (r : ℝ) : ℝ :=
  if r ≤ 1 then 3/4+r^2/2-r^4/20 else r+1/(5*r)

noncomputable def scaledCore (R r : ℝ) : ℝ :=
  3/4*R^4+r^2*R^2/2-r^4/20

noncomputable def scaledExcess (R r : ℝ) : ℝ :=
  if r ≤ R then 0 else (r-R)^4*(r+4*R)/(20*r)

theorem scaled_profile_exact {R : ℝ} (hR : 0 < R) (r : ℝ) :
    R^4 * profile (r/R) = scaledCore R r + scaledExcess R r := by
  by_cases h : r ≤ R
  · have h' : r/R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using h)
    rw [profile, if_pos h', scaledExcess, if_pos h, add_zero]
    unfold scaledCore
    field_simp
  · have h' : ¬ r/R ≤ 1 := by
      intro hb
      exact h (by simpa using (div_le_iff₀ hR).mp hb)
    have hr : 0 < r := hR.trans (lt_of_not_ge h)
    rw [profile, if_neg h', scaledExcess, if_neg h]
    unfold scaledCore
    field_simp
    ring

theorem scaledExcess_le_one {R : ℝ} (hR : 1 ≤ R) (r : ℝ) :
    scaledExcess R r ≤ scaledExcess 1 r := by
  by_cases h₁ : r ≤ 1
  · simp [scaledExcess, h₁, h₁.trans hR]
  · have hr : 0 < r := by linarith [lt_of_not_ge h₁]
    by_cases h₂ : r ≤ R
    · rw [scaledExcess, if_pos h₂, scaledExcess, if_neg h₁]
      positivity
    · rw [scaledExcess, if_neg h₂, scaledExcess, if_neg h₁]
      apply div_le_div_of_nonneg_right _ (by positivity)
      let u := r-R
      let v := R-1
      have hu : 0 ≤ u := by dsimp [u]; linarith [lt_of_not_ge h₂]
      have hv : 0 ≤ v := by dsimp [v]; linarith
      have he : (r-1)^4*(r+4*1) - (r-R)^4*(r+4*R) =
          10*u^3*v^2 + 10*u^2*v^3 + 5*u*v^4 + v^5 +
          20*u^3*v + 30*u^2*v^2 + 20*u*v^3 + 5*v^4 := by dsimp [u,v]; ring
      apply sub_nonneg.mp
      rw [he]
      positivity

noncomputable def shellA (R : ℝ) : ℝ := (3/4)*(R^4-1)/(R^3-1)
noncomputable def shellB (R : ℝ) : ℝ := (1/2)*(R^2-1)/(R^3-1)
noncomputable def shellProfile (R r : ℝ) : ℝ :=
  (R^4 * profile (r/R) - profile r)/(R^3-1)

theorem shell_den_pos {R : ℝ} (hR : 1 < R) : 0 < R^3-1 := by
  have h : (1:ℝ)^3 < R^3 := pow_lt_pow_left₀ hR zero_le_one (by decide)
  linarith

theorem shellProfile_upper {R : ℝ} (hR : 1 < R) (r : ℝ) :
    shellProfile R r ≤ shellA R + shellB R*r^2 := by
  have hp := shell_den_pos hR
  have h1 := scaled_profile_exact (R := 1) (by norm_num) r
  simp only [one_pow, one_mul, div_one] at h1
  have hh := scaledExcess_le_one hR.le r
  unfold shellProfile shellA shellB
  rw [scaled_profile_exact (zero_lt_one.trans hR), h1]
  unfold scaledCore
  rw [div_le_iff₀ hp]
  field_simp
  nlinarith

theorem shellProfile_one {R : ℝ} (hR : 1 < R) :
    shellProfile R 1 = shellA R + shellB R := by
  have h1 := scaled_profile_exact (R := 1) (by norm_num) 1
  simp only [one_pow, one_mul, div_one, scaledExcess, le_rfl, if_true, add_zero] at h1
  unfold shellProfile shellA shellB
  rw [scaled_profile_exact (zero_lt_one.trans hR), h1, scaledExcess, if_pos hR.le]
  unfold scaledCore
  ring

theorem shellA_le_self {R : ℝ} (hR : 1 < R) : shellA R ≤ R := by
  unfold shellA
  rw [div_le_iff₀ (shell_den_pos hR)]
  nlinarith [mul_nonneg (sq_nonneg (R-1)) (show 0 ≤ R^2+2*R+3 by positivity)]

theorem shellB_le_third {R : ℝ} (hR : 1 < R) : shellB R ≤ 1/3 := by
  unfold shellB
  rw [div_le_iff₀ (shell_den_pos hR)]
  nlinarith [mul_nonneg (sq_nonneg (R-1)) (show 0 ≤ 2*R+1 by positivity)]

end VarianceDThree
#print axioms VarianceDThree.shellProfile_upper
#print axioms VarianceDThree.shellProfile_one
#print axioms VarianceDThree.shellA_le_self
#print axioms VarianceDThree.shellB_le_third

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal Pointwise
namespace VarianceDThree

theorem volume_three_ball {R : ℝ} (hR : 0 < R) :
    (volume : Measure Space) (ball 0 R) = ENNReal.ofReal (4*Real.pi/3*R^3) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hR, finrank_space, volume_ball_three_unit,
    ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  congr 1
  ring

theorem raw_ball_potential_radius {R : ℝ} (hR : 0 < R) (x : Space) :
    (∫ y in ball (0:Space) R, ‖x-y‖) =
      (4*Real.pi/3) * R^4 * profile (‖x‖/R) := by
  have hz : R • ball (0:Space) 1 = ball 0 R := by
    rw [_root_.smul_ball hR.ne' (0:Space) 1, smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hsc := Measure.setIntegral_comp_smul_of_pos (volume : Measure Space)
    (fun y : Space => ‖x-y‖) (ball (0:Space) 1) hR
  rw [hz, finrank_space, smul_eq_mul] at hsc
  have h₁ (z : Space) : ‖x-R • z‖ = R*‖(R⁻¹:ℝ) • x-z‖ := by
    calc
      _ = ‖R • ((R⁻¹:ℝ) • x-z)‖ := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have he : (∫ y : Space in ball 0 1, ‖x-R • y‖) =
      R * ∫ y : Space in ball 0 1, ‖(R⁻¹:ℝ) • x-y‖ := by
    simp_rw [h₁, MeasureTheory.integral_const_mul]
  change (∫ y : Space in ball 0 1, ‖x-R • y‖) =
    (R^3)⁻¹ * (∫ y : Space in ball 0 R, ‖x-y‖) at hsc
  rw [he] at hsc
  have hpot := normalized_ball_three_potential ((R⁻¹:ℝ) • x)
  change (∫ y : Space, ‖(R⁻¹:ℝ) • x-y‖ ∂normalizedBallThree) =
    profile ‖(R⁻¹:ℝ) • x‖ at hpot
  rw [normalizedBallThree, MeasureTheory.integral_smul_measure] at hpot
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 4*Real.pi/3 by positivity),
    smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul] at hpot
  calc
    _ = R^3 * ((R^3)⁻¹ * (∫ y : Space in ball 0 R, ‖x-y‖)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
    _ = _ := by
      rw [← hsc, ← hpot]
      field_simp [Real.pi_ne_zero]

noncomputable def annulus (R : ℝ) : Set Space := ball 0 R \ ball 0 1

noncomputable def normalizedAnnulus (R : ℝ) : Measure Space :=
  (ENNReal.ofReal (4*Real.pi/3*(R^3-1)))⁻¹ • volume.restrict (annulus R)

theorem annulus_volume {R : ℝ} (hR : 1 < R) :
    (volume : Measure Space) (annulus R) = ENNReal.ofReal (4*Real.pi/3*(R^3-1)) := by
  unfold annulus
  rw [measure_sdiff (ball_subset_ball hR.le) isOpen_ball.measurableSet.nullMeasurableSet
    measure_ball_lt_top.ne, volume_three_ball (zero_lt_one.trans hR), volume_ball_three_unit,
    ← ENNReal.ofReal_sub (4*Real.pi/3*R^3) (q := 4*Real.pi/3) (by positivity)]
  congr 1
  ring

theorem normalized_annulus_probability {R : ℝ} (hR : 1 < R) :
    IsProbabilityMeasure (normalizedAnnulus R) := by
  constructor
  rw [normalizedAnnulus, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, annulus_volume hR]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (by positivity) (shell_den_pos hR))) ENNReal.ofReal_ne_top

theorem normalized_annulus_ae {R : ℝ} :
    ∀ᵐ y ∂normalizedAnnulus R, y ∈ annulus R := by
  rw [normalizedAnnulus, ← Measure.restrict_smul]
  have h₁ : MeasurableSet (ball (0:Space) R) := isOpen_ball.measurableSet
  have h₂ : MeasurableSet (ball (0:Space) 1) := isOpen_ball.measurableSet
  exact ae_restrict_mem (MeasurableSet.diff h₁ h₂)

theorem normalized_annulus_potential {R : ℝ} (hR : 1 < R) (x : Space) :
    (∫ y : Space, ‖x-y‖ ∂normalizedAnnulus R) = shellProfile R ‖x‖ := by
  have he : IntegrableOn (fun y : Space => ‖x-y‖) (ball 0 R) volume := by
    have hC : Continuous (fun y : Space => ‖x-y‖) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [normalizedAnnulus, MeasureTheory.integral_smul_measure, annulus,
    setIntegral_sdiff isOpen_ball.measurableSet he (ball_subset_ball hR.le),
    raw_ball_potential_radius (zero_lt_one.trans hR), raw_ball_potential_radius one_pos]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (show 0 ≤ 4*Real.pi/3*(R^3-1) from (mul_pos (by positivity) (shell_den_pos hR)).le),
    smul_eq_mul, one_pow, mul_one, div_one]
  unfold shellProfile
  field_simp [Real.pi_ne_zero]

end VarianceDThree
#print axioms VarianceDThree.normalized_annulus_potential

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem mean_upper_normalized_coordinate_second_three
    (α : Measure Space) [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    (hA : (∫ z : Space, ‖z‖^2 ∂α) = 1) :
    innerSpaceMean α α ≤ 67/50 := by
  let R : ℝ := 1001/1000
  let ν := normalizedAnnulus R
  let P := distancePotential ν
  have hR : 1 < R := by norm_num [R]
  let _ : IsProbabilityMeasure ν := normalized_annulus_probability hR
  have hα₁ : Integrable (fun z : Space => ‖z‖) α := by
    apply ((integrable_const (1:ℝ)).add h₂).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun z => ?_)
    change ‖‖z‖‖ ≤ 1+‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  have hyIn {z : Space} (hz : z ∈ annulus R) : ‖z‖ < R := by
    simpa only [mem_ball, dist_zero_right] using hz.1
  have hyOut {z : Space} (hz : z ∈ annulus R) : 1 ≤ ‖z‖ :=
    le_of_not_gt (fun h => hz.2 (by simpa only [mem_ball, dist_zero_right] using h))
  have hν₁ : Integrable (fun z : Space => ‖z‖) ν := by
    apply (integrable_const R).mono' (by fun_prop)
    filter_upwards [normalized_annulus_ae (R := R)] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hyIn hz).le
  have hP (x : Space) : P x = shellProfile R ‖x‖ := normalized_annulus_potential hR x
  have hP1 : P (axis 1) = shellA R+shellB R := by
    rw [hP, norm_axis, abs_one, shellProfile_one hR]
  have hb (z : Space) : P z ≤ shellA R+shellB R*‖z‖^2 := by
    rw [hP]; exact shellProfile_upper hR _
  have hUpper : (∫ z : Space, P z ∂α) ≤ shellA R+shellB R := by
    have hh := integral_mono_ae (integrable_distancePotential α ν hα₁ hν₁)
      ((integrable_const (shellA R)).add (h₂.const_mul (shellB R)))
      (Filter.Eventually.of_forall hb)
    change (∫ z : Space, P z ∂α) ≤ ∫ z : Space, shellA R + shellB R * ‖z‖^2 ∂α at hh
    rw [MeasureTheory.integral_add (integrable_const _) (h₂.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, probReal_univ, one_smul, hA, mul_one] at hh
    exact hh
  have hLowerAE : ∀ᵐ z ∂ν, shellA R+shellB R-(R-1) ≤ P z := by
    filter_upwards [normalized_annulus_ae (R := R)] with z hz
    have hnorm : ‖z‖-1 ≤ R-1 := by linarith [hyIn hz]
    have hds : dist (axis 1) (axis ‖z‖) = ‖z‖-1 := by
      rw [dist_eq_norm]
      change ‖axis 1-toSpace (0,‖z‖)‖ = ‖z‖-1
      rw [norm_axis_sub_toSpace]
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hyOut hz)), neg_sub]
    have hLip := (potential_lipschitz ν hν₁).dist_le_mul (axis 1) (axis ‖z‖)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hds] at hLip
    change |P (axis 1)-P (axis ‖z‖)| ≤ ‖z‖-1 at hLip
    have hEq : P (axis ‖z‖) = P z := by
      rw [hP, hP, norm_axis, abs_of_nonneg (norm_nonneg _)]
    rw [hEq, hP1] at hLip
    linarith [le_abs_self (shellA R + shellB R - P z)]
  have hLower : shellA R+shellB R-(R-1) ≤ (∫ z : Space, P z ∂ν) := by
    have hi := integral_mono_ae (integrable_const _) (integrable_distancePotential ν ν hν₁ hν₁) hLowerAE
    rw [MeasureTheory.integral_const, probReal_univ, one_smul] at hi
    exact hi
  have hdef := distance_mean_deficit α ν hα₁ hν₁
  rw [← potential_integral ν ν hν₁ hν₁] at hdef
  change innerSpaceMean α α - (∫ z : Space, P z ∂ν) ≤
    2 * ((∫ z : Space, P z ∂α) - (∫ z : Space, P z ∂ν)) at hdef
  have hfin : innerSpaceMean α α ≤ R+1/3+(R-1) := by
    calc
      innerSpaceMean α α ≤
          2*(∫ z : Space, P z ∂α) - (∫ z : Space, P z ∂ν) := by linarith only [hdef]
      _ ≤ shellA R + shellB R + (R-1) := by linarith only [hUpper,hLower]
      _ ≤ R+1/3+(R-1) := add_le_add (add_le_add (shellA_le_self hR) (shellB_le_third hR)) le_rfl
  exact hfin.trans (by norm_num [R])

theorem innerSpaceMean_map_positive_smul (α : Measure Space) [IsProbabilityMeasure α]
    {t : ℝ} (ht : 0 < t) :
    innerSpaceMean (α.map (fun z : Space => t • z)) (α.map (fun z : Space => t • z)) =
      t*innerSpaceMean α α := by
  let g (z : Space) := t • z
  have hg : Measurable g := by unfold g; fun_prop
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  change innerSpaceMean (α.map g) (α.map g) = _
  unfold innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop)]
  have hdist (p : Space × Space) : ‖g p.1-g p.2‖ = t*‖p.1-p.2‖ := by
    change ‖t • p.1-t • p.2‖ = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  change (∫ p : Space × Space, ‖g p.1-g p.2‖ ∂α.prod α) = _
  simp_rw [hdist, MeasureTheory.integral_const_mul]

theorem three_mean_square_upper
    (α : Measure Space) [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    (hA : 0 < ∫ z : Space, ‖z‖^2 ∂α) :
    (innerSpaceMean α α)^2 ≤ (9/5)*(∫ z : Space, ‖z‖^2 ∂α) := by
  let a := ∫ z : Space, ‖z‖^2 ∂α
  let t := Real.sqrt a
  let g (z : Space) := t⁻¹ • z
  let β := α.map g
  have ht : 0 < t := Real.sqrt_pos.2 hA
  have hsq : t^2 = a := Real.sq_sqrt hA.le
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure β := α.isProbabilityMeasure_map hg.aemeasurable
  have hb₂ : Integrable (fun z : Space => ‖z‖^2) β :=
    finite_second_moment_map_positive_smul α (inv_pos.mpr ht) h₂
  have hbA : (∫ z : Space, ‖z‖^2 ∂β) = 1 := by
    rw [show β = α.map g from rfl, integral_map hg.aemeasurable (by fun_prop)]
    change (∫ z : Space, ‖t⁻¹ • z‖^2 ∂α) = _
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow,
      MeasureTheory.integral_const_mul, inv_pow]
    change (t^2)⁻¹ * a = 1
    rw [← hsq]
    exact inv_mul_cancel₀ (pow_ne_zero _ ht.ne')
  have hm := mean_upper_normalized_coordinate_second_three β hb₂ hbA
  rw [show innerSpaceMean β β = t⁻¹*innerSpaceMean α α from
    innerSpaceMean_map_positive_smul α (inv_pos.mpr ht), ← div_eq_inv_mul] at hm
  have h := (div_le_iff₀ ht).mp hm
  have hm0 : 0 ≤ innerSpaceMean α α := integral_nonneg (fun _ => norm_nonneg _)
  have hm' : (innerSpaceMean α α)^2 ≤ ((67/50)*t)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (67/50)*t+innerSpaceMean α α by positivity)]
  rw [mul_pow, hsq] at hm'
  nlinarith

end VarianceDThree
#print axioms VarianceDThree.three_mean_square_upper

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem profile_score_compare (r : ℝ) (hr : 0 ≤ r) :
    (r ≤ 1 → (9/10:ℝ)*r^2-2*profile r ≤ -3/2) ∧
    (1 ≤ r → -3/2 ≤ (9/10:ℝ)*r^2-2*profile r) := by
  constructor
  · intro h
    rw [profile, if_pos h]
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r^2 by nlinarith)]
  · intro h
    rcases h.eq_or_lt with he | hh
    · subst r; norm_num [profile]
    · rw [profile, if_neg (not_le_of_gt hh)]
      have h0 : 0 < r := zero_lt_one.trans hh
      have he : r*((9/10:ℝ)*r^2-2*(r+1/(5*r))+3/2) =
           (r-1)*((9/10)*(r-1)^2+(7/10)*(r-1)+1/5) := by
        field_simp
        ring
      have hp : 0 ≤ (r-1)*((9/10)*(r-1)^2+(7/10)*(r-1)+1/5) := by
        have hz : 0 ≤ r-1 := sub_nonneg.mpr hh.le
        positivity
      rw [← he] at hp
      have hq : 0 ≤ (9/10:ℝ)*r^2-2*(r+1/(5*r))+3/2 :=
        (mul_le_mul_iff_of_pos_left h0).mp (by simpa only [mul_zero] using hp)
      linarith

theorem normalized_ball_three_centered_capped :
    CenteredCappedLaw (ENNReal.ofReal (4*Real.pi/3))⁻¹ normalizedBallThree := by
  let ν := normalizedBallThree
  let _ : IsProbabilityMeasure ν := normalized_ball_three_probability
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [normalizedBallThree, ← Measure.restrict_smul]
    exact Measure.restrict_le_self
  · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_ball_three_ae_unit] with x hx
    change ‖‖x‖^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith [norm_nonneg x]
  · let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have hEq : ν.map L = ν := normalized_ball_three_invariant L
    have hMap := integral_map (μ := ν) (f := (fun z : Space => z)) L.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [hEq] at hMap
    change (∫ z : Space, z ∂ν) = (∫ z : Space, -z ∂ν) at hMap
    rw [MeasureTheory.integral_neg] at hMap
    have hsum : (∫ z : Space, z ∂ν) + (∫ z : Space, z ∂ν) = 0 := by
      nth_rw 2 [hMap]
      exact add_neg_cancel _
    have hz : (2:ℝ) • (∫ z : Space, z ∂ν) = 0 := by simpa only [two_smul] using hsum
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem normalized_three_ball_strict_optimum
    {α : Measure Space} (hα : CenteredCappedLaw (ENNReal.ofReal (4*Real.pi/3))⁻¹ α)
    (hne : α ≠ normalizedBallThree) :
    pairDistanceVariance normalizedBallThree < pairDistanceVariance α := by
  let ν := normalizedBallThree
  let ω := (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)
  let B := ball (0:Space) 1
  let A : ℝ := ∫ z : Space, ‖z‖^2 ∂α
  let M := innerSpaceMean α α
  let P := distancePotential ν
  let hν := normalized_ball_three_centered_capped
  let _ : IsProbabilityMeasure α := hα.probability
  let _ : IsProbabilityMeasure ν := hν.probability
  have hB : ν = ω.restrict B := by simp [ν, ω, B, normalizedBallThree]
  let _ : IsProbabilityMeasure (ω.restrict B) := hB ▸ hν.probability
  have hν₂ : Integrable (fun z : Space => ‖z‖^2) ν := hν.h₂
  have hs : (∫ z : Space, ‖z‖^2 ∂ν) = 3/5 := by
    change (∫ z : Space, ‖z‖^2 ∂normalizedBallThree) = 3/5
    rw [radial_moment_normalized_ball_three]
    norm_num
  have hm : innerSpaceMean ν ν = 36/35 := normalized_ball_three_pair_mean
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hA : 3/5 ≤ A := by
    have h := capped_integral_ge_restrict_of_threshold B isOpen_ball.measurableSet hα.cap
        (fun x : Space => ‖x‖^2) 1 hα.h₂ (hB ▸ hν₂)
        (fun z hz => by
          have hh : ‖z‖ < 1 := by simpa only [B, mem_ball, dist_zero_right] using hz
          nlinarith [norm_nonneg z])
        (fun z hz => by
          have hh : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (by simpa only [B, mem_ball, dist_zero_right] using h))
          nlinarith)
    rwa [← hB, hs] at h
  have hpA := integrable_distancePotential α ν hα.firstMoment hν.firstMoment
  have hpN := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have hScore (z : Space) : P z = profile ‖z‖ := normalized_ball_three_potential z
  have hPN : Integrable (fun z : Space => (9/10:ℝ)*‖z‖^2-2*P z) (ω.restrict B) := by
    rw [← hB]
    exact (hν₂.const_mul _).sub (hpN.const_mul _)
  have hlin := capped_integral_ge_restrict_of_threshold B isOpen_ball.measurableSet hα.cap
    (fun z : Space => (9/10:ℝ)*‖z‖^2 - 2 * P z) (-3/2)
    ((hα.h₂.const_mul (9/10:ℝ)).sub (hpA.const_mul 2))
    hPN
    (fun z hz => by
      rw [hScore]
      have hh : ‖z‖ < 1 := by simpa only [B,mem_ball,dist_zero_right] using hz
      exact (profile_score_compare ‖z‖ (norm_nonneg z)).1 hh.le)
    (fun z hz => by
      rw [hScore]
      have hh : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (by simpa only [B,mem_ball,dist_zero_right] using h))
      exact (profile_score_compare ‖z‖ (norm_nonneg z)).2 hh)
  rw [← hB, MeasureTheory.integral_sub (hν₂.const_mul _) (hpN.const_mul _),
    MeasureTheory.integral_sub (hα.h₂.const_mul _) (hpA.const_mul _)] at hlin
  simp only [MeasureTheory.integral_const_mul, hs] at hlin
  have hd := distance_mean_deficit_strict α ν hα.firstMoment hν.firstMoment hne
  have hdef : M-(36/35) < (9/10)*(A-3/5) := by
    rw [hm] at hd
    change M - 36/35 < _ at hd
    change (9/10)*(3/5)-2*(∫ z : Space, P z ∂ν) ≤
      (9/10)*A-2*(∫ z : Space, P z ∂α) at hlin
    linarith
  change pairDistanceVariance ν < pairDistanceVariance α
  unfold pairDistanceVariance
  rw [centered_pair_square ν hν.firstMoment hν.h₂ hν.centered,
    centered_pair_square α hα.firstMoment hα.h₂ hα.centered, hs, hm]
  change 2*(3/5)-(36/35:ℝ)^2 < 2*A-M^2
  by_cases hlo : M+(36/35) ≤ (20/9:ℝ)
  · have hplus : 0 < M+36/35 := by linarith
    have hmul := mul_lt_mul_of_pos_right hdef hplus
    nlinarith only [hmul, mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hlo)]
  · have hhi : 20/9-(36/35:ℝ) < M := by linarith
    have hG : M^2 ≤ (9/5)*A := three_mean_square_upper α hα.h₂ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/5) hA)
    have hsq : (20/9-(36/35:ℝ))^2 < M^2 := by nlinarith
    nlinarith only [hG, hsq]

end VarianceDThree
#print axioms VarianceDThree.normalized_three_ball_strict_optimum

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

namespace VarianceDThree
open VarianceCut
theorem three_map_radius_to_unit_cap {r : ℝ} (hr : 0 < r) :
    (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).map
      (fun z : Space => r⁻¹ • z)) =
     (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space) := by
  rw [Measure.map_smul, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    finrank_space, inv_pow, inv_inv, abs_of_pos (pow_pos hr _), smul_smul]
  have hprod : (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ * ENNReal.ofReal (r^3) =
      (ENNReal.ofReal (4*Real.pi/3))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (show 0 < (4*Real.pi/3)*r^3 by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (show 0 ≤ (4*Real.pi/3)*r^3 by positivity)),
      ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 4*Real.pi/3)]
    congr 1
    field_simp [hr.ne', Real.pi_ne_zero]
  rw [hprod]

theorem three_map_radius_to_unit_ball {r : ℝ} (hr : 0 < r) :
    ((((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict
      (ball 0 r)).map (fun z : Space => r⁻¹ • z)) =
     ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1) := by
  let g (z : Space) := r⁻¹ • z
  let ω := (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)
  let ω' := (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' (ball (0:Space) 1) = ball (0:Space) r := by
    ext z
    change dist (g z) 0 < 1 ↔ dist z 0 < r
    rw [dist_zero_right, dist_zero_right]
    change ‖(r⁻¹:ℝ) • z‖ < 1 ↔ ‖z‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    constructor
    · intro h
      simpa only [one_mul] using (div_lt_iff₀ hr).mp h
    · intro h
      apply (div_lt_iff₀ hr).mpr
      simpa only [one_mul] using h
  change (ω.restrict (ball 0 r)).map g = ω'.restrict (ball 0 1)
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet)]
  rw [show ω.map g = ω' from three_map_radius_to_unit_cap hr]

theorem three_unit_ball_optimality
    {α : Measure Space} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space))
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    :
    let ν := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α.map (fun z : Space => -(∫ x : Space, x ∂α) + z) = ν) := by
  let ν := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
  let β := α.map (fun z : Space => -(∫ x : Space, x ∂α) + z)
  have hb : CenteredCappedLaw (ENNReal.ofReal (4*Real.pi/3))⁻¹ β := center_capped_law hc h₂
  have hvariance : pairDistanceVariance β = pairDistanceVariance α :=
    pairDistanceVariance_map_add_left α _
  change pairDistanceVariance ν ≤ pairDistanceVariance α ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔ β = ν)
  by_cases hEq : β = ν
  · have hv : pairDistanceVariance ν = pairDistanceVariance α := by
      simpa only [hEq] using hvariance
    exact ⟨hv.le, fun _ => hEq, fun _ => hv⟩
  · have hνeq : normalizedBallThree = ν := by
      simp [normalizedBallThree, ν]
    have hlt := normalized_three_ball_strict_optimum hb (by rwa [hνeq])
    rw [hvariance, hνeq] at hlt
    exact ⟨hlt.le, fun h => (hlt.ne h).elim, fun h => (hEq h).elim⟩

end VarianceDThree

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem three_ball_radius_transfer
    (hcore : ∀ {α : Measure Space} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space) →
      Integrable (fun z : Space => ‖z‖^2) α →
      let ν := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
      pairDistanceVariance ν ≤ pairDistanceVariance α ∧
        (pairDistanceVariance ν = pairDistanceVariance α ↔
          α.map (fun z : Space => -(∫ x : Space, x ∂α) + z) = ν))
    {r : ℝ} (hr : 0 < r) {α : Measure Space} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space))
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)
    let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
    let α₁ := α.map (fun z : Space => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁) := by
  let ν := ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)
  let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
  let g (z : Space) := r⁻¹ • z
  let α₁ := α.map g
  have hmap : ν.map g = ν₁ := three_map_radius_to_unit_ball hr
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure α₁ := α.isProbabilityMeasure_map hg.aemeasurable
  let _ : IsProbabilityMeasure ν := by
    have hp := normalized_ball_three_probability.measure_univ
    have hν₁ : normalizedBallThree = ν₁ := by simp [normalizedBallThree, ν₁]
    rw [hν₁] at hp
    rw [← hmap, Measure.map_apply hg MeasurableSet.univ, preimage_univ] at hp
    exact ⟨hp⟩
  have hcap : α₁ ≤ (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space) :=
    (Measure.map_mono hc hg).trans_eq (three_map_radius_to_unit_cap hr)
  have h₂' : Integrable (fun z : Space => ‖z‖^2) α₁ :=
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
      α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁) at opt
  rw [hνv, hαv] at opt
  change (pairDistanceVariance ν ≤ pairDistanceVariance α) ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔
      α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁)
  refine ⟨le_of_mul_le_mul_left opt.1 hp, ?_⟩
  rw [← opt.2]
  exact ⟨fun h => congrArg (fun t : ℝ => r⁻¹^2*t) h, mul_left_cancel₀ hp.ne'⟩

end VarianceDThree
#print axioms VarianceDThree.three_ball_radius_transfer

namespace VarianceDThree
open VarianceCut
theorem three_ball_optimality_at_radius {r : ℝ} (hr : 0 < r) {α : Measure Space} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space))
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)
    let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
    let α₁ := α.map (fun z : Space => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁) :=
  three_ball_radius_transfer (fun {_} [_] => three_unit_ball_optimality) hr hc h₂

end VarianceDThree

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

noncomputable def threeUniformOn (S : Set Space) : Measure Space :=
  ((volume : Measure Space) S)⁻¹ • (volume : Measure Space).restrict S

theorem threeUniformOn_probability (S : Set Space)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    IsProbabilityMeasure (threeUniformOn S) := by
  constructor
  rw [threeUniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hS0 hST

theorem three_uniform_set_to_radius
    (hcore : ∀ {r : ℝ}, 0 < r → ∀ {α : Measure Space} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space) →
      Integrable (fun z : Space => ‖z‖^2) α →
      pairDistanceVariance (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ •
        (volume : Measure Space)).restrict (ball 0 r)) ≤ pairDistanceVariance α)
    (S : Set Space) (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞)
    (hS₂ : Integrable (fun z : Space => ‖z‖^2) ((volume : Measure Space).restrict S)) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    pairDistanceVariance (threeUniformOn (ball 0 r)) ≤
      pairDistanceVariance (threeUniformOn S) := by
  let v := (volume : Measure Space) S
  let r := (v.toReal / (4*Real.pi/3)) ^ (1/3:ℝ)
  have h0 : 0 < v.toReal := ENNReal.toReal_pos hS0 hST
  have hq : 0 < v.toReal / (4*Real.pi/3) := div_pos h0 (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hrv : (4*Real.pi/3)*r^3 = v.toReal := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal ((4*Real.pi/3)*r^3) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hdvol : (volume : Measure Space) (ball 0 r) = v := by
    exact (volume_three_ball hr).trans hVr
  let _ := threeUniformOn_probability S hS0 hST
  have hcap : threeUniformOn S ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space) := by
    rw [threeUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : Space => ‖z‖^2) (threeUniformOn S) :=
    hS₂.smul_measure (ENNReal.inv_ne_top.mpr hS0)
  have h := hcore hr hcap h₂
  change pairDistanceVariance (threeUniformOn (ball 0 r)) ≤
    pairDistanceVariance (threeUniformOn S)
  rwa [threeUniformOn, hdvol, ← hVr, ← Measure.restrict_smul]

end VarianceDThree

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

/-- The three-dimensional region result: every positive-finite-area region with a
finite pair-distance second moment has variance at least that of the equal-volume ball.
No boundedness or coordinate-moment hypothesis is imposed on the region. -/
theorem three_finite_volume_set_ball_variance (S : Set Space)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞)
    (hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn S).prod (threeUniformOn S))) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    pairDistanceVariance (threeUniformOn (ball 0 r)) ≤
      pairDistanceVariance (threeUniformOn S) := by
  let _ := threeUniformOn_probability S hS0 hST
  have hi := coordinate_second_moment_of_pair_second hpair
  unfold threeUniformOn at hi
  have hi' := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hST)
    (ENNReal.inv_ne_top.mpr hS0)).mp hi
  exact three_uniform_set_to_radius
    (fun {r} hr {α} [_] hc h₂ => (three_ball_optimality_at_radius (r := r) (α := α) hr hc h₂).1)
    S hS0 hST hi'

/-- Extended variance convention: if pair-distance squared is not integrable,
the variance functional is assigned the value ∞, rather than using the
totalized real-valued Bochner integral outside its finite-moment domain. -/
noncomputable def threeExtendedPairDistanceVariance (α : Measure Space) : ℝ≥0∞ := by
  classical
  exact if Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (α.prod α)
    then ENNReal.ofReal (pairDistanceVariance α) else ∞

theorem three_pair_second_of_coordinate_second
    {α : Measure Space} [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α) :
    Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (α.prod α) := by
  apply (((h₂.comp_fst α).const_mul (2:ℝ)).add
    ((h₂.comp_snd α).const_mul (2:ℝ))).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun p => ?_)
  change ‖‖p.1-p.2‖^2‖ ≤ 2*‖p.1‖^2+2*‖p.2‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz := norm_sub_le p.1 p.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ ‖p.1‖+‖p.2‖+‖p.1-p.2‖ by positivity), sq_nonneg (‖p.1‖-‖p.2‖)]

/-- Positive finite volume is enough for the three-dimensional region comparison when the
variance is extended by ∞ outside its finite-moment domain. -/
theorem three_finite_volume_set_ball_extended_variance (S : Set Space)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    threeExtendedPairDistanceVariance (threeUniformOn (ball 0 r)) ≤
      threeExtendedPairDistanceVariance (threeUniformOn S) := by
  classical
  let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos (ENNReal.toReal_pos hS0 hST) (by positivity)) _
  let B : Set Space := ball 0 r
  let ν := threeUniformOn B
  let α := threeUniformOn S
  change threeExtendedPairDistanceVariance ν ≤ threeExtendedPairDistanceVariance α
  by_cases hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (α.prod α)
  · have hB0 : (volume : Measure Space) B ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
    have hBT : (volume : Measure Space) B ≠ ∞ := measure_ball_lt_top.ne
    let _ : IsProbabilityMeasure ν := threeUniformOn_probability B hB0 hBT
    have hB₂ : Integrable (fun z : Space => ‖z‖^2) ((volume : Measure Space).restrict B) := by
      have hC : Continuous (fun z : Space => ‖z‖^2) := by fun_prop
      exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have hν₂ : Integrable (fun z : Space => ‖z‖^2) ν := hB₂.smul_measure (ENNReal.inv_ne_top.mpr hB0)
    have hνp := three_pair_second_of_coordinate_second hν₂
    simp only [threeExtendedPairDistanceVariance, if_pos hνp, if_pos hpair]
    exact ENNReal.ofReal_le_ofReal (three_finite_volume_set_ball_variance S hS0 hST hpair)
  · simp [threeExtendedPairDistanceVariance, hpair]

end VarianceDThree
#print axioms VarianceDThree.three_finite_volume_set_ball_variance
#print axioms VarianceDThree.three_finite_volume_set_ball_extended_variance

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


end VarianceCut

namespace VarianceDThree
open VarianceCut
theorem threeUniformOn_ae_eq {S T : Set Space} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hv : (volume : Measure Space) S = volume T)
    (h0 : (volume : Measure Space) S ≠ 0) (ht : (volume : Measure Space) S ≠ ∞) :
    threeUniformOn S = threeUniformOn T ↔ S =ᵐ[(volume : Measure Space)] T := by
  unfold threeUniformOn
  rw [← hv, ← restrict_eq_restrict_measurable_iff hS hT]
  refine ⟨?_, fun e => by rw [e]⟩
  intro e
  have h := congrArg (fun (ν : Measure Space) => (volume S : ℝ≥0∞) • ν) e
  simpa only [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul] using h

theorem threeUniformOn_ball_map_add_left (a : Space) (r : ℝ) :
    (threeUniformOn (ball 0 r)).map (fun z : Space => a + z) =
      threeUniformOn (ball a r) := by
  let g (z : Space) := a + z
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' ball a r = ball 0 r := by
    ext z
    change dist (a+z) a < r ↔ dist z 0 < r
    simp
  have hmap : (volume : Measure Space).map g = volume :=
    (measurePreserving_add_left volume a).map_eq
  have hvol : (volume : Measure Space) (ball a r) = volume (ball (0:Space) r) := by
    calc
      _ = ((volume : Measure Space).map g) (ball a r) := by rw [hmap]
      _ = _ := by rw [Measure.map_apply hg isOpen_ball.measurableSet, hpre]
  unfold threeUniformOn
  rw [hvol, Measure.map_smul]
  congr 1
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU,
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet),
    hmap]

end VarianceDThree
#print axioms VarianceDThree.threeUniformOn_ae_eq
#print axioms VarianceDThree.threeUniformOn_ball_map_add_left

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

/-- Equality at the three-dimensional optimum is precisely agreement almost everywhere
with a translated ball of the same volume, in the finite-moment case. -/
theorem three_finite_volume_set_ball_variance_eq_iff (S : Set Space) (hS : MeasurableSet S)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞)
    (hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn S).prod (threeUniformOn S))) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    pairDistanceVariance (threeUniformOn (ball 0 r)) =
      pairDistanceVariance (threeUniformOn S) ↔
    ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r := by
  let v := (volume : Measure Space) S
  let r := (v.toReal / (4*Real.pi/3)) ^ (1/3:ℝ)
  have hq : 0 < v.toReal / (4*Real.pi/3) := div_pos (ENNReal.toReal_pos hS0 hST) (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hrv : (4*Real.pi/3)*r^3 = v.toReal := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal ((4*Real.pi/3)*r^3) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hvol (a : Space) : (volume : Measure Space) (ball a r) = v := by
    rw [Measure.addHaar_ball_center volume a r]
    exact (volume_three_ball hr).trans hVr
  let α := threeUniformOn S
  let ν := threeUniformOn (ball 0 r)
  let g (z : Space) := r⁻¹ • z
  let h (z : Space) := r • z
  have hg : Measurable g := by unfold g; fun_prop
  have hh : Measurable h := by unfold h; fun_prop
  let μ := α.map g
  let m : Space := ∫ x : Space, x ∂μ
  let _ : IsProbabilityMeasure α := threeUniformOn_probability S hS0 hST
  let _ : IsProbabilityMeasure ν := threeUniformOn_probability _
    (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hcap : α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space) := by
    change threeUniformOn S ≤ _
    rw [threeUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : Space => ‖z‖^2) α := coordinate_second_moment_of_pair_second hpair
  have hν : ν = ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r) := by
    change threeUniformOn (ball 0 r) = _
    rw [threeUniformOn, hvol, hVr, Measure.restrict_smul]
  have hu := three_map_radius_to_unit_ball hr
  change (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)).map g = _ at hu
  rw [← hν] at hu
  have he := (three_ball_optimality_at_radius (r := r) hr hcap h₂).2
  change pairDistanceVariance
      (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r))
        = pairDistanceVariance α ↔ μ.map (fun z : Space => -m + z) = _ at he
  rw [← hν, ← hu] at he
  have hcomp : h ∘ g = id := by
    funext z
    change r • (r⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmap (ρ : Measure Space) : (ρ.map g).map h = ρ := by
    rw [Measure.map_map hh hg, hcomp, Measure.map_id]
  change pairDistanceVariance ν = pairDistanceVariance α ↔ _
  constructor
  · intro eq
    have eq' := he.mp eq
    let j (z : Space) := m + z
    let k (z : Space) := -m + z
    let t (z : Space) := r • m + z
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
      have q := congrArg (fun (ρ : Measure Space) => ρ.map j) eq'
      rwa [Measure.map_map hj hk, hcancel, Measure.map_id] at q
    have ha : α = ν.map t := by
      calc
        α = μ.map h := (hmap α).symm
        _ = ((ν.map g).map j).map h := congrArg (fun (ρ : Measure Space) => ρ.map h) hm
        _ = ((ν.map g).map h).map t := by
          rw [Measure.map_map hh hj, hmove, Measure.map_map ht hh]
        _ = ν.map t := by rw [hmap]
    have hb := threeUniformOn_ball_map_add_left (r • m) r
    change ν.map t = _ at hb
    rw [hb] at ha
    exact ⟨r • m, (threeUniformOn_ae_eq hS isOpen_ball.measurableSet
      (hvol _).symm hS0 hST).mp ha⟩
  · rintro ⟨a, ha⟩
    have hm := (threeUniformOn_ae_eq hS isOpen_ball.measurableSet
      (hvol a).symm hS0 hST).mpr ha
    have hb := threeUniformOn_ball_map_add_left a r
    rw [← hb] at hm
    rw [show α = ν.map (fun z : Space => a + z) from hm, pairDistanceVariance_map_add_left]

end VarianceDThree
#print axioms VarianceDThree.three_finite_volume_set_ball_variance_eq_iff

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem three_evariance_eq_extendedPairDistanceVariance (μ : Measure Space) [IsProbabilityMeasure μ] :
    evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = threeExtendedPairDistanceVariance μ := by
  classical
  have hM : AEStronglyMeasurable (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hI := memLp_two_iff_integrable_sq hM
  unfold threeExtendedPairDistanceVariance
  split_ifs with h
  · have hp := hI.mpr h
    rw [← hp.ofReal_variance_eq, variance_eq_sub hp]
    rfl
  · exact evariance_eq_top hM (fun q => h (hI.mp q))

theorem pairDistanceVariance_nonneg_three (μ : Measure Space) [IsProbabilityMeasure μ]
    (h : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (μ.prod μ)) :
    0 ≤ pairDistanceVariance μ := by
  have hM : AEStronglyMeasurable (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hEq := variance_eq_sub ((memLp_two_iff_integrable_sq hM).mpr h)
  rw [← show variance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = pairDistanceVariance μ from hEq]
  exact variance_nonneg _ _

theorem three_finite_volume_set_ball_extended_variance_eq_iff (S : Set Space) (hS : MeasurableSet S)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    threeExtendedPairDistanceVariance (threeUniformOn (ball 0 r)) =
      threeExtendedPairDistanceVariance (threeUniformOn S) ↔
    ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r := by
  classical
  let v := (volume : Measure Space) S
  let r := (v.toReal / (4*Real.pi/3)) ^ (1/3:ℝ)
  have hq : 0 < v.toReal / (4*Real.pi/3) := div_pos (ENNReal.toReal_pos hS0 hST) (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hrv : (4*Real.pi/3)*r^3 = v.toReal := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal ((4*Real.pi/3)*r^3) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hvol (a : Space) : (volume : Measure Space) (ball a r) = v := by
    rw [Measure.addHaar_ball_center volume a r]
    exact (volume_three_ball hr).trans hVr
  have prob (a : Space) : IsProbabilityMeasure (threeUniformOn (ball a r)) :=
    threeUniformOn_probability _ (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hpairB (a : Space) : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn (ball a r)).prod (threeUniformOn (ball a r))) := by
    let _ := prob a
    apply three_pair_second_of_coordinate_second
    have hc : Continuous (fun z : Space => ‖z‖^2) := by fun_prop
    exact ((hc.continuousOn.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall).smul_measure
      (ENNReal.inv_ne_top.mpr (by rw [hvol]; exact hS0))
  let _ := prob 0
  let _ := threeUniformOn_probability S hS0 hST
  change threeExtendedPairDistanceVariance (threeUniformOn (ball 0 r)) =
      threeExtendedPairDistanceVariance (threeUniformOn S) ↔ _
  by_cases hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn S).prod (threeUniformOn S))
  · simp only [threeExtendedPairDistanceVariance, if_pos (hpairB 0), if_pos hpair]
    rw [ENNReal.ofReal_eq_ofReal_iff (pairDistanceVariance_nonneg_three _ (hpairB 0))
        (pairDistanceVariance_nonneg_three _ hpair)]
    exact three_finite_volume_set_ball_variance_eq_iff S hS hS0 hST hpair
  · constructor
    · simp [threeExtendedPairDistanceVariance, hpairB 0, hpair]
    · rintro ⟨a, ha⟩
      have hb := (threeUniformOn_ae_eq hS isOpen_ball.measurableSet
        (hvol a).symm hS0 hST).mpr ha
      exact False.elim (hpair (by rw [hb]; exact hpairB a))

end VarianceDThree
#print axioms VarianceDThree.three_evariance_eq_extendedPairDistanceVariance
#print axioms VarianceDThree.three_finite_volume_set_ball_extended_variance_eq_iff


open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem normalized_ball_three_variance_value :
    pairDistanceVariance normalizedBallThree = (174/1225 : ℝ) := by
  let hν := normalized_ball_three_centered_capped
  let _ : IsProbabilityMeasure normalizedBallThree := hν.probability
  have h₂ : (∫ x : Space, ‖x‖^2 ∂normalizedBallThree) = 3/5 := by
    rw [radial_moment_normalized_ball_three]
    norm_num
  have hm : innerSpaceMean normalizedBallThree normalizedBallThree = 36/35 :=
    normalized_ball_three_pair_mean
  unfold pairDistanceVariance
  rw [centered_pair_square _ hν.firstMoment hν.h₂ hν.centered, h₂, hm]
  norm_num

theorem three_ball_variance_value {r : ℝ} (hr : 0 < r) :
    pairDistanceVariance (threeUniformOn (ball (0:Space) r)) = (174/1225:ℝ)*r^2 := by
  let ν := threeUniformOn (ball (0:Space) r)
  let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
  have hvol := volume_three_ball hr
  have hν : ν = ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r) := by
    change threeUniformOn (ball 0 r) = _
    rw [threeUniformOn, hvol, Measure.restrict_smul]
  have hn : normalizedBallThree = ν₁ := by simp [normalizedBallThree, ν₁]
  have hmap : ν.map (fun z : Space => r⁻¹ • z) = normalizedBallThree := by
    rw [hν, hn]
    exact three_map_radius_to_unit_ball hr
  let _ : IsProbabilityMeasure ν := threeUniformOn_probability _
    (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hv := pairDistanceVariance_map_positive_smul ν (inv_pos.mpr hr)
  rw [hmap, normalized_ball_three_variance_value] at hv
  change pairDistanceVariance ν = _
  rw [inv_pow, inv_mul_eq_div] at hv
  have he := (div_eq_iff (pow_ne_zero 2 hr.ne')).mp hv.symm
  exact he

noncomputable def threeSharpVarianceCoefficient : ℝ :=
  (174/1225) * (3/(4*Real.pi))^(2/3:ℝ)

/-- The explicit sharp three-dimensional constant, with literal a.e. set equality,
for Mathlib's extended variance of the distance between two independent points. -/
theorem three_finite_volume_set_sharp_evariance (S : Set Space) (hS : MeasurableSet S)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    let v := (volume : Measure Space).real S
    let r := (v/(4*Real.pi/3))^(1/3:ℝ)
    let μ := threeUniformOn S
    let C := ENNReal.ofReal (threeSharpVarianceCoefficient * v^(2/3:ℝ))
    C ≤ evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) ∧
      (evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = C ↔
        ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r) := by
  classical
  let v := (volume : Measure Space).real S
  let r := (v/(4*Real.pi/3))^(1/3:ℝ)
  let μ := threeUniformOn S
  let ν := threeUniformOn (ball (0:Space) r)
  have hv : 0 < v := ENNReal.toReal_pos hS0 hST
  have hq : 0 < v/(4*Real.pi/3) := div_pos hv (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  let _ : IsProbabilityMeasure μ := threeUniformOn_probability S hS0 hST
  have hν0 : (volume : Measure Space) (ball 0 r) ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hνT : (volume : Measure Space) (ball 0 r) ≠ ∞ := measure_ball_lt_top.ne
  let _ : IsProbabilityMeasure ν := threeUniformOn_probability _ hν0 hνT
  have hν₂ : Integrable (fun z : Space => ‖z‖^2) ν := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr hν0)
    have hc : Continuous (fun z : Space => ‖z‖^2) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hr₂ : r^2 = (3/(4*Real.pi))^(2/3:ℝ)*v^(2/3:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le, show (1/3:ℝ)*(↑(2:ℕ):ℝ) = 2/3 by norm_num,
      show v/(4*Real.pi/3) = (3/(4*Real.pi))*v by
        field_simp [Real.pi_ne_zero],
      Real.mul_rpow (by positivity) hv.le]
  have hvalue : threeExtendedPairDistanceVariance ν =
      ENNReal.ofReal (threeSharpVarianceCoefficient * v^(2/3:ℝ)) := by
    simp only [threeExtendedPairDistanceVariance, if_pos (three_pair_second_of_coordinate_second hν₂)]
    rw [three_ball_variance_value hr, hr₂]
    unfold threeSharpVarianceCoefficient
    ring_nf
  let C := ENNReal.ofReal (threeSharpVarianceCoefficient * v^(2/3:ℝ))
  change C ≤ evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) ∧
    (evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = C ↔
      ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r)
  have hc : threeExtendedPairDistanceVariance ν = C := hvalue
  rw [three_evariance_eq_extendedPairDistanceVariance μ, ← hc]
  exact ⟨three_finite_volume_set_ball_extended_variance S hS0 hST,
    Iff.trans eq_comm (three_finite_volume_set_ball_extended_variance_eq_iff S hS hS0 hST)⟩

end VarianceDThree
#print axioms VarianceDThree.normalized_ball_three_variance_value
#print axioms VarianceDThree.three_finite_volume_set_sharp_evariance
