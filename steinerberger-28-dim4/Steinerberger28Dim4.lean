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
namespace VarianceDFive

abbrev Transverse := WithLp 2 (ℂ × ℂ)
abbrev Space := WithLp 2 (Transverse × ℝ)
abbrev toSpace := @WithLp.toLp 2 (Transverse × ℝ)

theorem slice_mem_unit_ball (z : Transverse) (t : ℝ) :
    toSpace (z,t) ∈ ball (0:Space) 1 ↔
      t ∈ Ioo (-1:ℝ) 1 ∧ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) := by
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

/-- Slicing the open Euclidean five-ball at real height t produces the open
four-ball of radius sqrt(1-t²). The formula includes the exact volume
preserving product normalization. -/
theorem volume_integral_unit_ball_slices (f : Space → ℝ) (hf : Continuous f) :
    (∫ p in ball (0:Space) 1, f p) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)) := by
  let g := toSpace
  let B := g ⁻¹' ball (0:Space) 1
  let K := closedBall (0:Transverse) 1 ×ˢ Icc (-1:ℝ) 1
  have hgp : MeasurePreserving g (volume : Measure (Transverse×ℝ)) (volume : Measure Space) :=
    WithLp.volume_preserving_toLp Transverse ℝ
  have hB : MeasurableSet B := hgp.measurable isOpen_ball.measurableSet
  have hF : Continuous (fun p : Transverse×ℝ => f (g p)) := hf.comp (WithLp.prod_continuous_toLp 2 Transverse ℝ)
  have hBK : B ⊆ K := by
    intro p hp
    obtain ⟨ht,hz⟩ := (slice_mem_unit_ball p.1 p.2).mp hp
    have hz' : ‖p.1‖^2 < 1-p.2^2 :=
      (Real.lt_sqrt (norm_nonneg _)).mp (by simpa only [mem_ball, dist_zero_right] using hz)
    have hz'' : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz'', ⟨ht.1.le,ht.2.le⟩⟩
  have hI : Integrable (B.indicator (fun p => f (g p))) (volume : Measure (Transverse×ℝ)) :=
    (integrable_indicator_iff hB).mpr
      ((hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set hBK)
  have hIP : Integrable (B.indicator (fun p => f (g p))) ((volume : Measure Transverse).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, ← hgp.map_eq,
    integral_map hgp.measurable.aemeasurable (hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)]
  have hEq : (∫ p : Transverse×ℝ, (ball (0:Space) 1).indicator f (g p)) =
      ∫ p : Transverse×ℝ, B.indicator (fun p => f (g p)) p := by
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
    have hiff : (z,t) ∈ B ↔ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) :=
      (slice_mem_unit_ball z t).trans (by simp [ht])
    change B.indicator (fun p => f (g p)) (z,t) =
      (ball (0:Transverse) (Real.sqrt (1-t^2))).indicator (fun z => f (toSpace (z,t))) z
    by_cases hz : z ∈ ball (0:Transverse) (Real.sqrt (1-t^2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  · rw [indicator_of_notMem ht]
    have hZ (z : Transverse) : (z,t) ∉ B := fun hp => ht ((slice_mem_unit_ball z t).mp hp).1
    simp only [indicator_of_notMem (hZ _), integral_zero]

end VarianceDFive
#print axioms VarianceDFive.volume_integral_unit_ball_slices

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFive

theorem finrank_transverse : Module.finrank ℝ Transverse = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex]

theorem finrank_space : Module.finrank ℝ Space = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (Transverse×ℝ)).finrank_eq, Module.finrank_prod,
    finrank_transverse, Module.finrank_self]

theorem volume_ball_four (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Transverse) (ball 0 r) = ENNReal.ofReal (Real.pi^2/2*r^4) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) finrank_transverse,
    finrank_transverse, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  norm_num
  ring

theorem volume_ball_five_unit : (volume : Measure Space) (ball 0 1) =
    ENNReal.ofReal (8*Real.pi^2/15) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) finrank_space]
  norm_num [finrank_space, Nat.doubleFactorial]
  congr 1
  ring

noncomputable def normalizedBallFive : Measure Space :=
  (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ • volume.restrict (ball (0:Space) 1)
theorem vertical_integral_normalized_ball_five (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p : Space, f p.snd ∂normalizedBallFive) =
      (15/16:ℝ) * (∫ t in (-1:ℝ)..1, (1-t^2)^2*f t) := by
  rw [normalizedBallFive, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices (fun p : Space => f p.snd) (hf.comp (WithLp.continuous_snd 2 Transverse ℝ))]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)).snd) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, (Real.pi^2/2)*((1-t^2)^2*f t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hb : 0 ≤ 1-t^2 := by
      have ht' : |t| < 1 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    change (∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f t) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_four _ (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^2/2*(Real.sqrt (1-t^2))^4),
      show (Real.sqrt (1-t^2))^4 = (1-t^2)^2 by rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt hb]]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 8*Real.pi^2/15 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem normalized_ball_five_probability : IsProbabilityMeasure normalizedBallFive := by
  constructor
  rw [normalizedBallFive, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_ball_five_unit]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem normalized_ball_five_ae_unit :
    ∀ᵐ p ∂normalizedBallFive, p ∈ ball (0:Space) 1 := by
  rw [normalizedBallFive, ← Measure.restrict_smul]
  exact ae_restrict_mem isOpen_ball.measurableSet

theorem normalized_ball_five_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    normalizedBallFive.map L = normalizedBallFive := by
  let B : Set Space := ball 0 1
  let ω := (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ • (volume : Measure Space)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hν : normalizedBallFive = ω.restrict B := by
    simp [normalizedBallFive, ω, B]
  rw [hν]
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isOpen_ball.measurableSet)]
  congr 1
  ext z
  simp [B, mem_ball, dist_zero_right]


end VarianceDFive
#print axioms VarianceDFive.vertical_integral_normalized_ball_five

namespace VarianceDFive
theorem weighted_radial_five_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Space in ball 0 R, f ‖z‖) =
      (8*Real.pi^2/3) * ∫ u : ℝ in (0:ℝ)..R, u^4*f u := by
  have hv : (volume : Measure Space).real (ball 0 1) = 8*Real.pi^2/15 := by
    rw [measureReal_def, volume_ball_five_unit, ENNReal.toReal_ofReal (by positivity)]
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
  have hI : (∫ u : ℝ in Ioi 0, u^4 * F u) = (∫ u : ℝ in (0:ℝ)..R, u^4*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^4*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^4*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^4*F u = (Iio R).indicator (fun u => u^4*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring


theorem radial_integral_normalized_ball_five (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖ ∂normalizedBallFive) = 5 * (∫ u in (0:ℝ)..1, u^4*f u) := by
  rw [normalizedBallFive, MeasureTheory.integral_smul_measure, weighted_radial_five_ball_integral _ zero_le_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 8*Real.pi^2/15 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem radial_moment_normalized_ball_five (n : ℕ) :
    (∫ z : Space, ‖z‖^n ∂normalizedBallFive) = 5 / ((n:ℝ)+5) := by
  rw [radial_integral_normalized_ball_five (fun u : ℝ => u^n)]
  simp_rw [← pow_add]
  rw [integral_pow]
  norm_num
  congr 1
  ring


end VarianceDFive

open MeasureTheory Set intervalIntegral Metric
open scoped ENNReal
namespace VarianceDFive

noncomputable def tweight (u : ℝ) : ℝ := (1-u^2)^2

noncomputable def vertexAbs (t : ℝ) : ℝ := (5+15*t^2-5*t^4+t^6)/16

noncomputable def signedPrimitive (t u : ℝ) : ℝ :=
  t*u - 2*t*u^3/3 + t*u^5/5 - u^2/2 + u^4/2 - u^6/6

theorem signedPrimitive_deriv (t u : ℝ) :
    HasDerivAt (signedPrimitive t) (tweight u * (t-u)) u := by
  have h₁ := (hasDerivAt_id u).const_mul t
  have h₂ := (((hasDerivAt_id u).pow 3).const_mul (2*t)).div_const 3
  have h₃ := (((hasDerivAt_id u).pow 5).const_mul t).div_const 5
  have h₄ := ((hasDerivAt_id u).pow 2).div_const 2
  have h₅ := ((hasDerivAt_id u).pow 4).div_const 2
  have h₆ := ((hasDerivAt_id u).pow 6).div_const 6
  convert (((((h₁.sub h₂).add h₃).sub h₄).add h₅).sub h₆) using 1 <;> try rfl
  norm_num [tweight]
  ring

theorem one_coordinate_abs_profile {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    (15/16:ℝ) * (∫ u in (-1:ℝ)..1, tweight u * |t-u|) = vertexAbs t := by
  have hf : Continuous (fun u : ℝ => tweight u * |t-u|) := by unfold tweight; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) t)
    (hf.intervalIntegrable t 1)]
  have h₁ : (∫ u in (-1:ℝ)..t, tweight u*|t-u|) = ∫ u in (-1:ℝ)..t, tweight u*(t-u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    simp [abs_of_nonneg (sub_nonneg.mpr hu.2)]
  have h₂ : (∫ u in t..(1:ℝ), tweight u*|t-u|) = -(∫ u in t..(1:ℝ), tweight u*(t-u)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.2] at hu
    simp [abs_of_nonpos (sub_nonpos.mpr hu.1)]
    ring
  have hc : Continuous (fun u : ℝ => tweight u * (t-u)) := by unfold tweight; fun_prop
  rw [h₁, h₂, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => signedPrimitive_deriv t u)
    (hc.intervalIntegrable (-1) t), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => signedPrimitive_deriv t u) (hc.intervalIntegrable t 1)]
  unfold vertexAbs signedPrimitive
  ring

theorem mean_abs_coordinate_five :
    (∫ x : Space, |x.snd| ∂normalizedBallFive) = 5/16 := by
  rw [vertical_integral_normalized_ball_five (fun t : ℝ => |t|) (by fun_prop)]
  have h := one_coordinate_abs_profile (t := 0) (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
  simpa [tweight, vertexAbs] using h

noncomputable def pairPrimitive (t : ℝ) : ℝ :=
  t^11/176 - 7*t^9/144 + 13*t^7/56 - 3*t^5/8 + 5*t^3/48 + 5*t/16

theorem pairPrimitive_deriv (u : ℝ) : HasDerivAt pairPrimitive (tweight u * vertexAbs u) u := by
  have h₁ := ((hasDerivAt_id u).pow 11).div_const 176
  have h₂ := (((hasDerivAt_id u).pow 9).const_mul 7).div_const 144
  have h₃ := (((hasDerivAt_id u).pow 7).const_mul 13).div_const 56
  have h₄ := (((hasDerivAt_id u).pow 5).const_mul 3).div_const 8
  have h₅ := (((hasDerivAt_id u).pow 3).const_mul 5).div_const 48
  have h₆ := ((hasDerivAt_id u).const_mul 5).div_const 16
  convert (((((h₁.sub h₂).add h₃).sub h₄).add h₅).add h₆) using 1 <;> try rfl
  norm_num [tweight, vertexAbs]
  ring

theorem mean_abs_coordinate_diff_five :
    (∫ p : Space × Space, |p.1.snd-p.2.snd| ∂normalizedBallFive.prod normalizedBallFive) = 100/231 := by
  let ν := normalizedBallFive
  let _ : IsProbabilityMeasure ν := normalized_ball_five_probability
  have hI : Integrable (fun p : Space × Space => |p.1.snd-p.2.snd|) (ν.prod ν) := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    have hμ : ∀ᵐ z ∂ν, z.snd ∈ Ioo (-1:ℝ) 1 := by
      filter_upwards [normalized_ball_five_ae_unit] with z hz
      exact ((slice_mem_unit_ball z.fst z.snd).mp hz).1
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ, measurePreserving_snd.quasiMeasurePreserving.ae hμ] with p h₁ h₂
    change ‖|p.1.snd-p.2.snd|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    exact ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  rw [integral_prod _ hI]
  have hEq :
      (∫ x : Space, ∫ y : Space, |x.snd-y.snd| ∂ν ∂ν) = ∫ x : Space, vertexAbs x.snd ∂ν := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [normalized_ball_five_ae_unit] with x hx
    have hx' : x.snd ∈ Icc (-1:ℝ) 1 := by
      have h := ((slice_mem_unit_ball x.fst x.snd).mp hx).1
      exact ⟨h.1.le,h.2.le⟩
    change (∫ y : Space, |x.snd-y.snd| ∂normalizedBallFive) = vertexAbs x.snd
    rw [vertical_integral_normalized_ball_five (fun u : ℝ => |x.snd-u|) (by fun_prop)]
    exact one_coordinate_abs_profile hx'
  rw [hEq]
  change (∫ x : Space, vertexAbs x.snd ∂normalizedBallFive) = _
  have hC : Continuous vertexAbs := by unfold vertexAbs; fun_prop
  rw [vertical_integral_normalized_ball_five vertexAbs hC]
  change (15/16:ℝ) * (∫ t in (-1:ℝ)..1, tweight t * vertexAbs t) = _
  have hc : Continuous (fun t : ℝ => tweight t * vertexAbs t) := by unfold tweight vertexAbs; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => pairPrimitive_deriv z)
    (hc.intervalIntegrable _ _)]
  norm_num [pairPrimitive]

end VarianceDFive
#print axioms VarianceDFive.mean_abs_coordinate_five
#print axioms VarianceDFive.mean_abs_coordinate_diff_five

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFive

noncomputable def axis (r : ℝ) : Space := toSpace (0,r)

theorem norm_axis (r : ℝ) : ‖axis r‖ = |r| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:Transverse)‖^2 + ‖r‖^2 = |r|^2
  simp [Real.norm_eq_abs]

theorem axis_inner (r : ℝ) (x : Space) : ⟪axis r,x⟫ = r*x.snd := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:Transverse), x.fst⟫ + ⟪r,x.snd⟫ = _
  simp [mul_comm]

theorem mean_abs_projection_five (w : Space) :
    (∫ x : Space, |⟪w,x⟫| ∂normalizedBallFive) = (5/16:ℝ)*‖w‖ := by
  let ν := normalizedBallFive
  have he : ‖w‖ = ‖axis ‖w‖‖ := by rw [norm_axis, abs_of_nonneg (norm_nonneg _)]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({w-axis ‖w‖} : Set Space)).orthogonal.reflection
  have hL : L w = axis ‖w‖ := Submodule.reflection_sub he
  have hl : ∀ z : Space, |⟪w,z⟫| = ‖w‖*|(L z).snd| := by
    intro z
    rw [← L.inner_map_map, hL, axis_inner, abs_mul, abs_of_nonneg (norm_nonneg _)]
  change (∫ x : Space, |⟪w,x⟫| ∂ν) = _
  calc
    _ = ‖w‖ * (∫ z, |(L z).snd| ∂ν) := by simp_rw [hl, MeasureTheory.integral_const_mul]
    _ = ‖w‖ * (∫ z : Space, |z.snd| ∂ν.map L) := by
      have hc : Continuous (fun z : Space => |z.snd|) := by fun_prop
      rw [integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    _ = _ := by
      rw [show ν.map L = normalizedBallFive from normalized_ball_five_invariant L,
        mean_abs_coordinate_five, mul_comm]

theorem mean_abs_projection_diff_five (w : Space) :
    (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂normalizedBallFive.prod normalizedBallFive) =
        (100/231:ℝ)*‖w‖ := by
  let ν := normalizedBallFive
  let _ : IsProbabilityMeasure ν := normalized_ball_five_probability
  have he : ‖w‖ = ‖axis ‖w‖‖ := by rw [norm_axis, abs_of_nonneg (norm_nonneg _)]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({w-axis ‖w‖} : Set Space)).orthogonal.reflection
  have hL : L w = axis ‖w‖ := Submodule.reflection_sub he
  have hl (p : Space × Space) : |⟪w,p.1-p.2⟫| = ‖w‖*|(L p.1).snd-(L p.2).snd| := by
    rw [← L.inner_map_map, hL, axis_inner, L.map_sub]
    change |‖w‖*((L p.1).snd-(L p.2).snd)| = _
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  let g : Space × Space → Space × Space := Prod.map L L
  have hg : Measurable g := L.continuous.measurable.prodMap L.continuous.measurable
  have hgν : (ν.prod ν).map g = ν.prod ν := by
    unfold g
    rw [← Measure.map_prod_map ν ν L.continuous.measurable L.continuous.measurable]
    rw [show ν.map L = ν from normalized_ball_five_invariant L]
  change (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂ν.prod ν) = _
  simp_rw [hl, MeasureTheory.integral_const_mul]
  have hEq : (∫ p : Space × Space, |(L p.1).snd-(L p.2).snd| ∂ν.prod ν) =
      ∫ p : Space × Space, |p.1.snd-p.2.snd| ∂(ν.prod ν).map g := by
    have hc : Continuous (fun p : Space × Space => |p.1.snd-p.2.snd|) := by fun_prop
    rw [integral_map hg.aemeasurable hc.aestronglyMeasurable]
    rfl
  rw [hEq, hgν, show ν = normalizedBallFive from rfl, mean_abs_coordinate_diff_five, mul_comm]

theorem normalized_ball_five_pair_mean :
    (∫ p : Space × Space, ‖p.1-p.2‖ ∂normalizedBallFive.prod normalizedBallFive) = 800/693 := by
  let ν := normalizedBallFive
  let _ : IsProbabilityMeasure ν := normalized_ball_five_probability
  let f (p : Space × (Space × Space)) := |⟪p.1, p.2.1-p.2.2⟫|
  have hf : Integrable f (ν.prod (ν.prod ν)) := by
    apply (integrable_const (2:ℝ)).mono' (by unfold f; fun_prop)
    have hμ : ∀ᵐ z ∂ν, ‖z‖ < 1 := by
      filter_upwards [normalized_ball_five_ae_unit] with z hz
      simpa only [mem_ball,dist_zero_right] using hz
    have hνν : ∀ᵐ p ∂ν.prod ν, ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 :=
      (measurePreserving_fst.quasiMeasurePreserving.ae hμ).and
        (measurePreserving_snd.quasiMeasurePreserving.ae hμ)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ,
      measurePreserving_snd.quasiMeasurePreserving.ae hνν] with p hp hq
    change ‖|⟪p.1,p.2.1-p.2.2⟫|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_real_inner_le_norm _ _).trans
    have hh := norm_sub_le p.2.1 p.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (norm_nonneg (p.2.1-p.2.2))]
  have hg₁ := integral_prod f hf
  have hg₂ := integral_prod_symm f hf
  have hA : (∫ p, f p ∂ν.prod (ν.prod ν)) = (100/231:ℝ)*(5/6) := by
    rw [hg₁]
    change (∫ x : Space, (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) ∂ν) = _
    have hh (x : Space) : (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) =
        (100/231:ℝ)*‖x‖ := mean_abs_projection_diff_five x
    simp_rw [hh, MeasureTheory.integral_const_mul]
    have h := radial_moment_normalized_ball_five 1
    norm_num at h
    exact congrArg ((100/231:ℝ)*·) h
  have hB : (∫ p, f p ∂ν.prod (ν.prod ν)) =
      (5/16:ℝ)*(∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) := by
    rw [hg₂]
    change (∫ p : Space × Space, (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) ∂ν.prod ν) = _
    have hh (p : Space × Space) : (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) =
        (5/16:ℝ)*‖p.1-p.2‖ := by
      simp_rw [real_inner_comm (p.1-p.2)]
      exact mean_abs_projection_five (p.1-p.2)
    simp_rw [hh, MeasureTheory.integral_const_mul]
  change (∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) = _
  linarith [hB.symm.trans hA]

end VarianceDFive
#print axioms VarianceDFive.normalized_ball_five_pair_mean

open MeasureTheory Set Metric
open scoped ENNReal Pointwise
namespace VarianceDFive
open VarianceCut

noncomputable def capFive : ℝ≥0∞ := (ENNReal.ofReal (8*Real.pi^2/15))⁻¹

theorem normalized_ball_five_as_restrict :
    normalizedBallFive = (capFive • (volume : Measure Space)).restrict (ball 0 1) := by
  rw [normalizedBallFive, capFive, Measure.restrict_smul]

theorem volume_five_ball_pos {r : ℝ} (hr : 0 < r) :
    (volume : Measure Space) (ball 0 r) = ENNReal.ofReal (r^5)*ENNReal.ofReal (8*Real.pi^2/15) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_space, volume_ball_five_unit]

theorem normalized_five_dilate_map {r : ℝ} (hr : 0 < r) :
    normalizedBallFive.map (fun x : Space => r • x) =
      (ENNReal.ofReal (r^5)⁻¹) • ((capFive • (volume : Measure Space)).restrict (ball 0 r)) := by
  let g (x : Space) := r • x
  let ω := capFive • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' ball (0:Space) r = ball 0 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, g, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h
      exact (mul_lt_mul_iff_of_pos_left hr).mp (by simpa only [mul_one] using h)
    · intro h
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hr).mpr h
  have hscale : ω.map g = (ENNReal.ofReal (r^5)⁻¹) • ω := by
    unfold ω g
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), smul_comm]
  rw [normalized_ball_five_as_restrict]
  change (ω.restrict (ball 0 1)).map g = _
  rw [← Measure.restrict_smul, ← hscale]
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet)]

theorem innerSpaceMean_five_dilation (α : Measure Space) [IsProbabilityMeasure α]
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

theorem normalized_ball_five_first_moment :
    Integrable (fun x : Space => ‖x‖) normalizedBallFive := by
  let _ := normalized_ball_five_probability
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards [normalized_ball_five_ae_unit] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (show ‖x‖ < 1 by simpa only [mem_ball, dist_zero_right] using hx).le

theorem normalized_ball_five_endpoint_gap {r : ℝ} (hr : 1 < r) (e : Space) (he : ‖e‖ = 1) :
    (r-1)*(800/693:ℝ) ≤
      2*(1-(r^5)⁻¹)*(distancePotential normalizedBallFive e - 800/693 + r-1) := by
  let μ := normalizedBallFive
  let g (x : Space) := r • x
  let ν := μ.map g
  let ω := capFive • (volume : Measure Space)
  let P := distancePotential μ
  let A := ball (0:Space) r \ ball 0 1
  let m : ℝ := 800/693
  let r5 := r^5
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr5 : 0 < r5 := pow_pos hr0 _
  let _ : IsProbabilityMeasure μ := normalized_ball_five_probability
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hg.aemeasurable
  have hμ : Integrable (fun x : Space => ‖x‖) μ := normalized_ball_five_first_moment
  have hν : Integrable (fun x : Space => ‖x‖) ν := by
    change Integrable (fun x : Space => ‖x‖) (μ.map g)
    apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
    change Integrable (fun x : Space => ‖r • x‖) μ
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] using hμ.const_mul r
  have hm : innerSpaceMean μ μ = m := normalized_ball_five_pair_mean
  have hνm : innerSpaceMean ν ν = r*m := by
    rw [show ν = μ.map (fun x : Space => r • x) from rfl, innerSpaceMean_five_dilation μ hr0, hm]
  have hdef := distance_mean_deficit ν μ hν hμ
  rw [hνm, hm, potential_integral μ μ hμ hμ, hm] at hdef
  change r*m-m ≤ 2*((∫ x : Space, P x ∂ν)-m) at hdef
  have hvol (t : ℝ) (ht : 0 < t) : ω (ball (0:Space) t) = ENNReal.ofReal (t^5) := by
    unfold ω
    rw [Measure.smul_apply, smul_eq_mul, volume_five_ball_pos ht, capFive]
    rw [mul_left_comm, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top, mul_one]
  have hsub : ball (0:Space) 1 ⊆ ball 0 r := ball_subset_ball hr.le
  have hAvol : ω.real A = r5-1 := by
    unfold A
    rw [measureReal_sdiff hsub isOpen_ball.measurableSet (by rw [hvol r hr0]; exact ENNReal.ofReal_ne_top),
      measureReal_def, measureReal_def, hvol r hr0, hvol 1 one_pos]
    simp [ENNReal.toReal_ofReal, hr5.le, r5]
  have hBound (x : Space) (hx : x ∈ A) : P x ≤ P e + r-1 := by
    have hxR : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx.1
    have hx1 : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx.2 (by simpa only [mem_ball,dist_zero_right] using h))
    have hEq : P x = P (‖x‖ • e) := by
      apply potential_eq_of_norm_eq μ normalized_ball_five_invariant
      rw [norm_smul, he, Real.norm_of_nonneg (norm_nonneg _), mul_one]
    have hd : dist (‖x‖ • e) e = ‖x‖-1 := by
      rw [dist_eq_norm, show ‖x‖ • e - e = (‖x‖-1) • e by rw [sub_smul,one_smul],
        norm_smul, he,
        Real.norm_of_nonneg (sub_nonneg.mpr hx1), mul_one]
    have hh := (potential_lipschitz μ hμ).dist_le_mul (‖x‖ • e) e
    rw [NNReal.coe_one, one_mul, hd, Real.dist_eq] at hh
    change |P (‖x‖ • e)-P e| ≤ _ at hh
    rw [← hEq] at hh
    linarith [le_abs_self (P x-P e)]
  have hI : IntegrableOn P (ball 0 r) ω := by
    have hc : Continuous P := (potential_lipschitz μ hμ).continuous
    have hi : IntegrableOn P (ball 0 r) (volume : Measure Space) :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    change Integrable P ((capFive • (volume : Measure Space)).restrict (ball 0 r))
    rw [Measure.restrict_smul]
    exact hi.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))
  have hIA : IntegrableOn P A ω := hI.mono_set sdiff_subset
  have hC : Integrable (fun _ : Space => P e+r-1) (ω.restrict A) := by
    let _ : IsFiniteMeasure (ω.restrict (ball 0 r)) := ⟨by
      rw [Measure.restrict_apply_univ,hvol r hr0]; exact ENNReal.ofReal_lt_top⟩
    let _ : IsFiniteMeasure (ω.restrict A) := isFiniteMeasure_of_le _
      (Measure.restrict_mono sdiff_subset le_rfl)
    exact integrable_const _
  have hU : (∫ x in A, P x ∂ω) ≤ (r5-1)*(P e+r-1) := by
    have hh := integral_mono_ae hIA hC
      ((ae_restrict_mem (MeasurableSet.diff isOpen_ball.measurableSet isOpen_ball.measurableSet)).mono
        hBound)
    rw [MeasureTheory.integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, hAvol, smul_eq_mul] at hh
    exact hh
  have hsplit : (∫ x in ball 0 r, P x ∂ω) = (∫ x in A, P x ∂ω) + m := by
    have h := setIntegral_sdiff isOpen_ball.measurableSet hI hsub
    have h1 : (∫ x in ball 0 1, P x ∂ω) = m := by
      rw [← normalized_ball_five_as_restrict]
      exact (potential_integral μ μ hμ hμ).trans hm
    rw [h1] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hνcap : ν = ENNReal.ofReal (r5⁻¹) • ω.restrict (ball 0 r) := normalized_five_dilate_map hr0
  have hνP : (∫ x : Space, P x ∂ν) ≤ (r5⁻¹)*((r5-1)*(P e+r-1)+m) := by
    rw [hνcap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hr5.le),
      smul_eq_mul, hsplit]
    exact mul_le_mul_of_nonneg_left (add_le_add hU le_rfl) (inv_nonneg.mpr hr5.le)
  have htmp : r5⁻¹*((r5-1)*(P e+r-1)+m)-m =
      (1-r5⁻¹)*(P e-m+r-1) := by field_simp [hr5.ne']; ring
  change (r-1)*m ≤ 2*(1-r5⁻¹)*(P e-m+r-1)
  calc
    (r-1)*m = r*m-m := by ring
    _ ≤ 2*((∫ x : Space, P x ∂ν)-m) := hdef
    _ ≤ 2*(r5⁻¹*((r5-1)*(P e+r-1)+m)-m) := by gcongr
    _ = 2*(1-r5⁻¹)*(P e-m+r-1) := by rw [htmp, mul_assoc]

end VarianceDFive
#print axioms VarianceDFive.normalized_ball_five_endpoint_gap
open MeasureTheory Set Metric
open scoped ENNReal

namespace VarianceHole

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If a continuous cost sublevel and a closed unit ball induce equal capped
volume laws, the cost at the center cannot exceed the cost on its boundary. -/
theorem center_le_boundary_of_sublevel_eq_unitBall (f : E → ℝ) (hf : Continuous f)
    (τ : ℝ) (c : ℝ≥0∞) (hc : c ≠ 0)
    (h : (c • (volume : Measure E)).restrict {x | f x ≤ τ} =
      (c • (volume : Measure E)).restrict (closedBall 0 1))
    (e : E) (he : ‖e‖ = 1) : f 0 ≤ f e := by
  let ρ := c • (volume : Measure E)
  let S : Set E := {x | f x ≤ τ}
  have hSm : MeasurableSet S := (isClosed_Iic.preimage hf).measurableSet
  change ρ.restrict S = ρ.restrict (closedBall 0 1) at h
  have hpos (T : Set E) (hT : IsOpen T) (hTne : T.Nonempty) : ρ T ≠ 0 := by
    have hvol := ne_of_gt (hT.measure_pos volume hTne)
    change c * volume T ≠ 0
    exact mul_ne_zero hc hvol
  have h0 : f 0 ≤ τ := by
    by_contra! hbad
    let T : Set E := ball 0 1 ∩ {x | τ < f x}
    have hT : IsOpen T := isOpen_ball.inter (isOpen_Ioi.preimage hf)
    have hTne : T.Nonempty := ⟨0, by simp [T, hbad]⟩
    have hs : T ∩ S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hxs⟩
      exact not_lt_of_ge (show f x ≤ τ from hxs) hx.2
    have hb : T ∩ closedBall 0 1 = T := inter_eq_left.mpr
      (fun x hx => ball_subset_closedBall hx.1)
    have hval := congrArg (fun μ : Measure E => μ T) h
    rw [Measure.restrict_apply hT.measurableSet, Measure.restrict_apply hT.measurableSet,
      hs, hb, measure_empty] at hval
    exact hpos T hT hTne hval.symm
  have hout (x : E) (hx : 1 < ‖x‖) : τ ≤ f x := by
    by_contra! hbad
    let T : Set E := (closedBall (0:E) 1)ᶜ ∩ {y | f y < τ}
    have hT : IsOpen T := isClosed_closedBall.isOpen_compl.inter (isOpen_Iio.preimage hf)
    have hTne : T.Nonempty := ⟨x, by simp [T, Metric.mem_closedBall, dist_zero_right, hx, hbad]⟩
    have hs : T ∩ S = T := inter_eq_left.mpr (fun y hy => show f y ≤ τ from le_of_lt hy.2)
    have hb : T ∩ closedBall 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy,hys⟩
      exact hy.1 hys
    have hval := congrArg (fun μ : Measure E => μ T) h
    rw [Measure.restrict_apply hT.measurableSet, Measure.restrict_apply hT.measurableSet,
      hs, hb, measure_empty] at hval
    exact hpos T hT hTne hval
  let g : ℝ → ℝ := fun t => f (t • e)
  have hg : Continuous g := hf.comp (by fun_prop)
  have hsubset : Ioi (1:ℝ) ⊆ {t | τ ≤ g t} := by
    intro t ht
    have ht' : 1 < t := ht
    apply hout
    simpa [norm_smul, he, abs_of_pos (zero_lt_one.trans ht')] using ht'
  have hcl := closure_minimal hsubset (isClosed_Ici.preimage hg)
  rw [closure_Ioi] at hcl
  have h1 : τ ≤ g 1 := hcl (by simp)
  exact h0.trans (by simpa [g] using h1)

end VarianceHole
#print axioms VarianceHole.center_le_boundary_of_sublevel_eq_unitBall

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFive
open VarianceCut

theorem sphere_closedBall_restrict_eq_ball (r : ℝ) :
    (volume : Measure Space).restrict (closedBall (0:Space) r) = volume.restrict (ball 0 r) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (Measure.addHaar_sphere volume (0:Space) r)
    intro x hx
    rw [mem_sphere, dist_zero_right]
    exact le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hx.1)
      (le_of_not_gt (fun h => hx.2 (by simpa only [mem_ball, dist_zero_right] using h)))
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]

theorem normalized_ball_five_as_closed_restrict :
    normalizedBallFive = (capFive • (volume : Measure Space)).restrict (closedBall 0 1) := by
  rw [normalizedBallFive, Measure.restrict_smul, sphere_closedBall_restrict_eq_ball]
  rfl

theorem capFive_ne_zero : capFive ≠ 0 := by
  unfold capFive
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

theorem capFive_lt_top : capFive < ∞ := by
  unfold capFive
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))

theorem normalizedBallFive_centered_capped : CenteredCappedLaw capFive normalizedBallFive := by
  have hM : (capFive • (volume : Measure Space)) (ball 0 1) = 1 := by
    have h := normalized_ball_five_probability.measure_univ
    rwa [normalized_ball_five_as_restrict, Measure.restrict_apply_univ] at h
  rw [normalized_ball_five_as_restrict]
  exact symmetric_cap_restrict_feasible capFive (ball 0 1) isOpen_ball.measurableSet 1
    (fun x hx => (show ‖x‖ < 1 by simpa only [mem_ball, dist_zero_right] using hx).le)
    (fun x => by simp [mem_ball, dist_zero_right]) hM

theorem normalized_ball_five_cost_boundary_violated (e : Space) (he : ‖e‖ = 1) :
    let μ := normalizedBallFive
    let f (x : Space) := ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x
    f e < f 0 := by
  have hM : innerSpaceMean normalizedBallFive normalizedBallFive = 800/693 := normalized_ball_five_pair_mean
  have h0 : distancePotential normalizedBallFive 0 = 5/6 := by
    unfold distancePotential
    simp only [zero_sub, norm_neg]
    have q := radial_moment_normalized_ball_five 1
    norm_num at q
    exact q
  intro μ f
  change ‖e‖^2 - 2*innerSpaceMean μ μ*distancePotential μ e <
    ‖(0:Space)‖^2 - 2*innerSpaceMean μ μ*distancePotential μ 0
  change innerSpaceMean μ μ = 800/693 at hM
  change distancePotential μ 0 = 5/6 at h0
  rw [he,hM,h0]
  have h := normalized_ball_five_endpoint_gap (r := 1001/1000) (by norm_num) e he
  change (1001/1000-1)*(800/693:ℝ) ≤
      2*(1-((1001/1000:ℝ)^5)⁻¹)*(distancePotential μ e - 800/693 + 1001/1000-1) at h
  norm_num at h ⊢
  linarith only [h]

theorem normalized_ball_five_not_minimizer :
    ¬ (∀ ν : Measure Space, CenteredCappedLaw capFive ν →
      pairDistanceVariance normalizedBallFive ≤ pairDistanceVariance ν) := by
  intro hmin
  let μ := normalizedBallFive
  let hμ := normalizedBallFive_centered_capped
  let _ : IsProbabilityMeasure μ := hμ.probability
  let ω := capFive • (volume : Measure Space)
  obtain ⟨φ,hCont,hProfile⟩ := potential_radial_profile μ hμ.firstMoment normalized_ball_five_invariant
  let ψ (s : ℝ) := s - 2*innerSpaceMean μ μ*φ s
  let f (x : Space) := ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x
  have hψ : Continuous ψ := continuous_id.sub (continuous_const.mul hCont)
  have hf : Continuous f := by
    exact (continuous_norm.pow 2).sub
      (continuous_const.mul (potential_lipschitz μ hμ.firstMoment).continuous)
  have hcost (x : Space) : f x = ψ (‖x‖^2) := by
    unfold f ψ
    rw [hProfile x]
  have he : ‖axis 1‖ = 1 := by rw [norm_axis, abs_one]
  let p (s : ℝ) := VarianceKernelAverage.kernelAverage μ (fun w : Space => ‖w‖) (Real.sqrt s • axis 1)
  let K := 2*innerSpaceMean μ μ
  have hK : 0 < K := mul_pos (by norm_num) (innerSpaceMean_pos_of_centeredCappedLaw hμ)
  have hp : StrictConcaveOn ℝ (Ici 0) p :=
    VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius μ hμ.firstMoment
      (by rw [finrank_space]; decide) normalized_ball_five_invariant (axis 1) he
  have hEq {s : ℝ} (hs : 0 ≤ s) : ψ s = s-K*p s := by
    have hn : ‖Real.sqrt s • axis 1‖^2 = s := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    have hh := hcost (Real.sqrt s • axis 1)
    unfold f at hh
    rw [hn] at hh
    exact hh.symm
  have hsconv : StrictConvexOn ℝ (Ici 0) ψ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hz := (convex_Ici (0:ℝ)) hx hy ha.le hb.le hab
    have hp' := hp.2 hx hy hxy ha hb hab
    rw [hEq hz, hEq hx, hEq hy]
    simp only [smul_eq_mul] at hp' ⊢
    nlinarith [mul_lt_mul_of_pos_left hp' hK]
  have hcoerce := coercive_adjusted_radial_profile μ hμ.firstMoment ψ hcost
  obtain ⟨τ,hMass,hCompact,hNonempty⟩ :=
    radial_coercive_unit_threshold (E := Space) capFive capFive_lt_top capFive_ne_zero ψ hψ hcoerce hsconv
  obtain ⟨b,hb⟩ := hCompact.exists_isGreatest hNonempty
  let S := {x : Space | ψ (‖x‖^2) ≤ τ}
  have hS : S = {x : Space | f x ≤ τ} := by
    ext x
    change (ψ (‖x‖^2) ≤ τ ↔ f x ≤ τ)
    rw [hcost x]
  have hSm : MeasurableSet S := by rw [hS]; exact (isClosed_Iic.preimage hf).measurableSet
  have hν := symmetric_cap_restrict_feasible capFive S hSm (Real.sqrt b)
    (fun x hx => Real.le_sqrt_of_sq_le (hb.2 ⟨sq_nonneg ‖x‖, hx⟩))
    (fun x => by simp [S]) hMass
  let ν := ω.restrict S
  let _ : IsProbabilityMeasure ν := hν.probability
  have hfa : Integrable f μ := hμ.h₂.sub
    ((integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment).const_mul _)
  have hfb : Integrable f ν := hν.h₂.sub
    ((integrable_distancePotential ν μ hν.firstMoment hμ.firstMoment).const_mul _)
  have hbt := capped_linear_cost_bathtub μ ω S hSm hμ.cap f τ hfa hfb
    (fun x hx => (hcost x).trans_le hx)
    (fun x hx => lt_of_not_ge (fun hh => hx ((hcost x).symm.trans_le hh)))
  have heq := hbt.2 (pair_variance_minimizer_first_variation hμ hν hmin)
  have hsub : ω.restrict {x | f x ≤ τ} = ω.restrict (closedBall 0 1) := by
    rw [← hS, ← heq]
    exact normalized_ball_five_as_closed_restrict
  exact (not_lt_of_ge (VarianceHole.center_le_boundary_of_sublevel_eq_unitBall f hf τ
    capFive capFive_ne_zero hsub (axis 1) he))
    (normalized_ball_five_cost_boundary_violated (axis 1) he)

end VarianceDFive
#print axioms VarianceDFive.normalized_ball_five_not_minimizer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive
open VarianceCut

theorem ballLaw_five_dilate_centeredCap {c : ℝ≥0∞} {α : Measure Space}
    (hα : CenteredCappedLaw c α) {r : ℝ} (hr : 0 < r) :
    CenteredCappedLaw (c*(ENNReal.ofReal (r^5))⁻¹) (α.map (fun x : Space => r • x)) := by
  let _ := hα.probability
  let g (x : Space) := r • x
  have hg : Measurable g := by unfold g; fun_prop
  change CenteredCappedLaw _ (α.map g)
  refine ⟨α.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · have h := Measure.map_mono hα.cap hg
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ENNReal.ofReal_inv_of_pos (pow_pos hr _),
      smul_smul] at h
    exact h
  · exact finite_second_moment_map_positive_smul α hr hα.h₂
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    change (∫ x : Space, r • x ∂α) = 0
    rw [MeasureTheory.integral_smul, hα.centered, smul_zero]

theorem no_centered_five_ball_minimizer {c : ℝ≥0∞} {μ : Measure Space}
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    {r : ℝ} (hr : 0 < r) :
    μ ≠ (c • (volume : Measure Space)).restrict (closedBall 0 r) := by
  intro hball
  let ω := c • (volume : Measure Space)
  have hball' : μ = ω.restrict (ball 0 r) := by
    rw [hball, Measure.restrict_smul, sphere_closedBall_restrict_eq_ball, ← Measure.restrict_smul]
  let _ := hμ.probability
  have hMass : c*(ENNReal.ofReal (r^5)*ENNReal.ofReal (8*Real.pi^2/15)) = 1 := by
    have h := measure_univ (μ := μ)
    rwa [hball', Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, volume_five_ball_pos hr] at h
  have hVol0 : ENNReal.ofReal (8*Real.pi^2/15) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hpow0 : ENNReal.ofReal (r^5) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have hcap : capFive*(ENNReal.ofReal (r^5))⁻¹ = c := by
    have hm := congrArg (fun t : ℝ≥0∞ => t*(ENNReal.ofReal (8*Real.pi^2/15))⁻¹ *
      (ENNReal.ofReal (r^5))⁻¹) hMass
    calc
      _ = 1 * (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ * (ENNReal.ofReal (r^5))⁻¹ := by simp [capFive]
      _ = (c*(ENNReal.ofReal (r^5)*ENNReal.ofReal (8*Real.pi^2/15))) *
          (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ * (ENNReal.ofReal (r^5))⁻¹ := hm.symm
      _ = c * (ENNReal.ofReal (r^5) * (ENNReal.ofReal (r^5))⁻¹) *
          (ENNReal.ofReal (8*Real.pi^2/15) * (ENNReal.ofReal (8*Real.pi^2/15))⁻¹) := by ac_rfl
      _ = c := by
        rw [ENNReal.mul_inv_cancel hVol0 ENNReal.ofReal_ne_top,
          ENNReal.mul_inv_cancel hpow0 ENNReal.ofReal_ne_top, mul_one, mul_one]
  have hmap : normalizedBallFive.map (fun x : Space => r • x) = μ := by
    rw [normalized_five_dilate_map hr, Measure.restrict_smul, smul_smul, mul_comm, ENNReal.ofReal_inv_of_pos (pow_pos hr _), hcap,
      ← Measure.restrict_smul, ← hball']
  apply normalized_ball_five_not_minimizer
  intro β hβ
  let β' := β.map (fun x : Space => r • x)
  have hβ' : CenteredCappedLaw c β' := by
    rw [← hcap]
    exact ballLaw_five_dilate_centeredCap hβ hr
  have h := hmin β' hβ'
  rw [← hmap] at h
  let _ := hβ.probability
  let _ := normalized_ball_five_probability
  change pairDistanceVariance (normalizedBallFive.map (fun x : Space => r • x)) ≤
    pairDistanceVariance (β.map (fun x : Space => r • x)) at h
  rw [pairDistanceVariance_map_positive_smul normalizedBallFive hr,
    pairDistanceVariance_map_positive_smul β hr] at h
  exact (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr)).mp h

/-- In dimension five, every attained centered minimizer is a concentric
constant-density shell whose inner and outer radii are both positive and distinct. -/
theorem five_centered_minimizer_shell_positive_hole
    {c : ℝ≥0∞} {μ : Measure Space} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      μ = (c • (volume : Measure Space)).restrict {x : Space | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  obtain ⟨a,b,ha,hab,hEq⟩ := pair_variance_minimizer_shell_dim_ge_four_pos_width hc hc₀ hμ hmin
    (by rw [finrank_space]; decide)
  refine ⟨a,b,lt_of_le_of_ne ha ?_,hab,hEq⟩
  intro hz
  subst a
  have hr : 0 < Real.sqrt b := Real.sqrt_pos.2 hab
  have hset : {x : Space | (0:ℝ) ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} = closedBall 0 (Real.sqrt b) := by
    ext x
    rw [mem_closedBall, dist_zero_right]
    simp only [mem_ofPred_eq, sq_nonneg, true_and]
    exact (Real.le_sqrt (norm_nonneg _) hab.le).symm
  rw [hset] at hEq
  exact no_centered_five_ball_minimizer hμ hmin hr hEq

end VarianceDFive
#print axioms VarianceDFive.five_centered_minimizer_shell_positive_hole

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive
open VarianceCut

section IsometricTransport

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem capped_law_map_linearIsometryEquiv {μ : Measure E} {c : ℝ≥0∞}
    (hμ : CenteredCappedLaw c μ) (L : E ≃ₗᵢ[ℝ] F) :
    CenteredCappedLaw c (μ.map L) := by
  let _ := hμ.probability
  have hL := L.continuous.measurable
  refine ⟨μ.isProbabilityMeasure_map hL.aemeasurable, ?_, ?_, ?_⟩
  · have h := Measure.map_mono hμ.cap hL
    rwa [Measure.map_smul, L.measurePreserving.map_eq] at h
  · apply (integrable_map_measure (by fun_prop) hL.aemeasurable).2
    change Integrable (fun x : E => ‖L x‖^2) μ
    simpa only [L.norm_map] using hμ.h₂
  · rw [integral_map (f := fun y : F => y) hL.aemeasurable continuous_id.aestronglyMeasurable]
    rw [show (∫ x : E, L x ∂μ) = L (∫ x : E, x ∂μ) from
      L.toLinearIsometry.integral_comp_comm (fun x : E => x), hμ.centered, map_zero]

theorem pairVariance_map_linearIsometryEquiv (μ : Measure E) [IsProbabilityMeasure μ] (L : E ≃ₗᵢ[ℝ] F) :
    pairDistanceVariance (μ.map L) = pairDistanceVariance μ := by
  have hL := L.continuous.measurable
  have hL₂ := (hL.prodMap hL).aemeasurable (μ := μ.prod μ)
  have hnorm (p : E×E) : ‖L p.1-L p.2‖ = ‖p.1-p.2‖ := by rw [← L.map_sub, L.norm_map]
  unfold pairDistanceVariance innerSpaceMean
  rw [Measure.map_prod_map μ μ hL hL, integral_map hL₂ (by fun_prop), integral_map hL₂ (by fun_prop)]
  change (∫ p : E×E, ‖L p.1-L p.2‖^2 ∂μ.prod μ) - (∫ p : E×E, ‖L p.1-L p.2‖ ∂μ.prod μ)^2 =
    (∫ p : E×E, ‖p.1-p.2‖^2 ∂μ.prod μ) - (∫ p : E×E, ‖p.1-p.2‖ ∂μ.prod μ)^2
  simp_rw [hnorm]

theorem map_capped_shell_linearIsometryEquiv (c : ℝ≥0∞) (a b : ℝ) (L : E ≃ₗᵢ[ℝ] F) :
    (((c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}).map L) =
    ((c • (volume : Measure F)).restrict {x : F | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}) := by
  let ω := c • (volume : Measure E)
  let ω' := c • (volume : Measure F)
  let S := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  let S' := {x : F | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  have hL := L.continuous.measurable
  have hpre : L ⁻¹' S' = S := by ext x; simp [S,S',L.norm_map]
  have hSm : MeasurableSet S' := (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : F => ‖x‖^2))).measurableSet
  have hw : ω.map L = ω' := by
    unfold ω ω'
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  change (ω.restrict S).map L = ω'.restrict S'
  ext U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU,
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply hL (hU.inter hSm), hw]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem map_linearIsometryEquiv_symm_cancel (μ : Measure E) (L : E ≃ₗᵢ[ℝ] F) :
    (μ.map L).map L.symm = μ := by
  rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
  have h : (L.symm : F → E) ∘ L = id := by funext x; exact L.symm_apply_apply x
  rw [h, Measure.map_id]

end IsometricTransport

/-- The positive-hole conclusion in any real finite-dimensional inner product
space of dimension five. It does not assert existence of a minimizer. -/
theorem centered_minimizer_shell_dim_five_positive_hole
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 5) {c : ℝ≥0∞} {μ : Measure E}
    (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let L : E ≃ₗᵢ[ℝ] Space :=
    ((stdOrthonormalBasis ℝ E).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (hd.trans finrank_space.symm)))).trans
        (stdOrthonormalBasis ℝ Space).repr.symm
  let μ' := μ.map L
  have hμ' : CenteredCappedLaw c μ' := capped_law_map_linearIsometryEquiv hμ L
  have hmin' (ν : Measure Space) (hν : CenteredCappedLaw c ν) :
      pairDistanceVariance μ' ≤ pairDistanceVariance ν := by
    let _ := hμ.probability
    let _ := hν.probability
    exact (pairVariance_map_linearIsometryEquiv μ L).trans_le
      ((hmin _ (capped_law_map_linearIsometryEquiv hν L.symm)).trans_eq
        (pairVariance_map_linearIsometryEquiv ν L.symm))
  obtain ⟨a,b,ha,hab,hEq⟩ := five_centered_minimizer_shell_positive_hole hc hc₀ hμ' hmin'
  refine ⟨a,b,ha,hab,?_⟩
  have hh := congrArg (fun ν : Measure Space => ν.map L.symm) hEq
  rw [show μ' = μ.map L from rfl, map_linearIsometryEquiv_symm_cancel,
    map_capped_shell_linearIsometryEquiv] at hh
  exact hh

end VarianceDFive
#print axioms VarianceDFive.centered_minimizer_shell_dim_five_positive_hole

open MeasureTheory Set
open scoped ENNReal

namespace VarianceTail

theorem capacity_replacement {X : Type*} [MeasurableSpace X]
    (μ ρ : Measure X) [IsProbabilityMeasure μ] (S T : Set X)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    (hμ : μ ≤ ρ) (hcap : 1 ≤ ρ S) (hfin : ρ S < ∞) :
    ∃ σ : Measure X, σ univ = μ Tᶜ ∧ σ Sᶜ = 0 ∧
      μ.restrict T + σ ≤ ρ ∧ (μ.restrict T + σ) Tᶜ = 0 ∧
      IsProbabilityMeasure (μ.restrict T + σ) := by
  let η := ρ.restrict S - μ.restrict S
  let a := μ Tᶜ
  let b := η univ
  have hres : μ.restrict S ≤ ρ.restrict S := Measure.restrict_mono_measure hμ S
  have hadd : η + μ.restrict S = ρ.restrict S :=
    Measure.sub_add_cancel_of_le hres
  have hbs : b + μ S = ρ S := by
    have h := congrArg (fun m : Measure X => m univ) hadd
    simpa [b, Measure.add_apply, Measure.restrict_apply_univ] using h
  have hab : a ≤ b := by
    have hp := congrArg (fun m : Measure X => m univ)
      (μ.restrict_add_restrict_compl hT)
    have hp' : μ T + a = 1 := by
      simpa [a, Measure.add_apply, Measure.restrict_apply_univ] using hp
    apply ENNReal.le_of_add_le_add_right (measure_ne_top μ S)
    calc
      a + μ S ≤ a + μ T := add_le_add le_rfl (measure_mono hST)
      _ = 1 := by simpa [add_comm] using hp'
      _ ≤ b + μ S := hbs ▸ hcap
  have hηρ : η ≤ ρ.restrict S := Measure.sub_le
  have hbtop : b ≠ ∞ := ne_of_lt <| calc
    b ≤ ρ.restrict S univ := hηρ univ
    _ = ρ S := Measure.restrict_apply_univ _
    _ < ∞ := hfin
  let σ : Measure X := (a / b) • η
  have hsm : σ univ = a := by
    change a / b * b = a
    exact ENNReal.div_mul_cancel' (fun e => le_antisymm (e ▸ hab) bot_le)
      (fun e => (hbtop e).elim)
  have hσ : σ ≤ η := by
    have hr : a / b ≤ 1 := by
      by_cases hb : b = 0
      · have ha : a = 0 := le_antisymm (hb ▸ hab) bot_le
        simp [ha]
      · exact (ENNReal.div_le_iff hb hbtop).2 (by simpa using hab)
    intro u
    change a / b * η u ≤ η u
    calc
      _ ≤ 1 * η u := by gcongr
      _ = _ := one_mul _
  have hσS : σ Sᶜ = 0 := by
    apply le_antisymm _ bot_le
    calc
      σ Sᶜ ≤ ρ.restrict S Sᶜ := (hσ.trans hηρ) _
      _ = 0 := by simp [Measure.restrict_apply hS.compl]
  have hdom : μ.restrict T + σ ≤ ρ := calc
    μ.restrict T + σ ≤ μ + η :=
      add_le_add Measure.restrict_le_self hσ
    _ = μ.restrict Sᶜ + ρ.restrict S := by
      conv_lhs => rw [← μ.restrict_compl_add_restrict hS]
      rw [add_assoc, add_comm (μ.restrict S), hadd]
    _ ≤ ρ.restrict Sᶜ + ρ.restrict S :=
      add_le_add (Measure.restrict_mono_measure hμ _) le_rfl
    _ = ρ := ρ.restrict_compl_add_restrict hS
  refine ⟨σ, hsm, hσS, hdom, ?_, ⟨?_⟩⟩
  · have hσT : σ Tᶜ = 0 :=
      le_antisymm ((measure_mono (compl_subset_compl.mpr hST)).trans_eq hσS) bot_le
    simp [Measure.add_apply, Measure.restrict_apply hT.compl, hσT]
  · rw [Measure.add_apply, Measure.restrict_apply_univ, hsm]
    have hp := congrArg (fun m : Measure X => m univ)
      (μ.restrict_add_restrict_compl hT)
    simpa [a, Measure.add_apply, Measure.restrict_apply_univ] using hp

#print axioms VarianceTail.capacity_replacement

end VarianceTail

open MeasureTheory Set

namespace VarianceTail

theorem no_increase_from_tail_moment_identities
    {X : Type*} [MeasurableSpace X] (σ τ : Measure X)
    [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (r P : X → ℝ) (R m p0 V V' δ : ℝ)
    (hR : 0 ≤ R) (hm : 0 ≤ m) (hmass : σ univ = τ univ)
    (hrτ : Integrable r τ)
    (hsσ : Integrable (fun x => r x ^ 2) σ)
    (hsτ : Integrable (fun x => r x ^ 2) τ)
    (hpσ : Integrable P σ) (hpτ : Integrable P τ)
    (hσ : ∀ᵐ x ∂σ, 0 ≤ r x ∧ r x ≤ R)
    (hτ : ∀ᵐ x ∂τ, R + 2*m ≤ r x)
    (hPσ : ∀ᵐ x ∂σ, -2*r x ≤ P x - p0)
    (hPτ : ∀ᵐ x ∂τ, P x - p0 ≤ 2*r x)
    (hδ : δ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ)
    (hV : V' - V ≤ 2 * ((∫ x, r x ^ 2 ∂σ) - ∫ x, r x ^ 2 ∂τ) - 2*m*δ - δ^2) :
    V' ≤ V := by
  let a := τ.real univ
  have hreal : σ.real univ = a := congrArg ENNReal.toReal hmass
  have hmass' : (∫ _ : X, p0 ∂σ) = ∫ _ : X, p0 ∂τ := by
    simp [hreal, a]
  have hδ' : δ = (∫ x, (P x - p0) ∂σ) - ∫ x, (P x - p0) ∂τ := by
    rw [integral_sub hpσ (integrable_const p0), integral_sub hpτ (integrable_const p0),
      hmass', hδ]
    ring
  have hP1 : -2*R*a ≤ ∫ x, (P x - p0) ∂σ := by
    have b := integral_mono_ae (integrable_const (-2*R))
      (hpσ.sub (integrable_const p0))
      (hσ.and hPσ |>.mono fun x hx => show -2*R ≤ P x-p0 by linarith [hx.1.2, hx.2])
    simpa [MeasureTheory.integral_const, hreal, smul_eq_mul, mul_comm] using b
  have hP2 : (∫ x, (P x - p0) ∂τ) ≤ 2 * ∫ x, r x ∂τ := by
    have b := integral_mono_ae (hpτ.sub (integrable_const p0)) (hrτ.const_mul 2) hPτ
    simpa [MeasureTheory.integral_const_mul] using b
  have hQ1 : (∫ x, r x ^ 2 ∂σ) ≤ R^2*a := by
    have b := integral_mono_ae hsσ (integrable_const (R^2))
      (hσ.mono fun x hx => show r x ^ 2 ≤ R^2 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 hR)])
    simpa [MeasureTheory.integral_const, hreal, smul_eq_mul, mul_comm] using b
  have hQ2 : (R^2+2*m*R)*a + 2*m*(∫ x, r x ∂τ) ≤ ∫ x, r x ^ 2 ∂τ := by
    have b := integral_mono_ae ((integrable_const (R^2+2*m*R)).add (hrτ.const_mul (2*m)))
      hsτ (hτ.mono fun x hx => show R^2+2*m*R+2*m*r x ≤ r x^2 by
        have h₁ : 0 ≤ r x + R := by linarith [hx]
        have h₂ : 0 ≤ r x-R-2*m := by linarith [hx]
        nlinarith [mul_nonneg h₁ h₂])
    change (∫ x, (R^2+2*m*R) + (2*m)*r x ∂τ) ≤ _ at b
    rw [integral_add (integrable_const _) (hrτ.const_mul _), MeasureTheory.integral_const,
      MeasureTheory.integral_const_mul, smul_eq_mul] at b
    change a*(R^2+2*m*R) + 2*m*(∫ x, r x ∂τ) ≤ _ at b
    linarith
  have hD : -2*R*a - 2*(∫ x, r x ∂τ) ≤ δ := by linarith
  have hDM := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2*m)
  nlinarith [sq_nonneg δ]

#print axioms VarianceTail.no_increase_from_tail_moment_identities

end VarianceTail

namespace VarianceCut

section TailMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem pair_square_sub_centroid (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ) (h₂ : Integrable (fun z : E => ‖z‖^2) μ) :
    (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) =
      2 * (∫ z, ‖z‖^2 ∂μ) - 2 * ‖∫ z : E, z ∂μ‖^2 := by
  have hid : Integrable (fun z : E => z) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 h₁
  have hi : Integrable (fun p : E × E => (@inner ℝ E _ p.1 p.2)) (μ.prod μ) :=
    (h₁.mul_prod h₁).mono' (by fun_prop) (Filter.Eventually.of_forall (by
      intro p
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _))
  let b := ∫ z : E, z ∂μ
  have hz : (∫ p : E × E, (@inner ℝ E _ p.1 p.2) ∂μ.prod μ) = ‖b‖^2 := by
    rw [integral_prod _ hi]
    have he (x : E) : (∫ y : E, (@inner ℝ E _ x y) ∂μ) = (@inner ℝ E _ x b) := by
      simpa [innerSL_apply_apply, b] using (innerSL ℝ x).integral_comp_comm hid
    simp_rw [he]
    calc
      (∫ x : E, (@inner ℝ E _ x b) ∂μ) = ∫ x : E, (@inner ℝ E _ b x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
      _ = ‖b‖^2 := by rw [he b, real_inner_self_eq_norm_sq]
  have hs : Integrable (fun p : E × E => ‖p.1‖^2 - 2*(@inner ℝ E _ p.1 p.2)) (μ.prod μ) :=
    (h₂.comp_fst μ).sub (hi.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add hs (h₂.comp_snd μ)]
  rw [integral_sub (show Integrable (fun p : E × E => ‖p.1‖^2) (μ.prod μ)
    from h₂.comp_fst μ) (hi.const_mul 2), MeasureTheory.integral_const_mul, hz]
  rw [integral_prod _ (h₂.comp_fst μ), integral_prod _ (h₂.comp_snd μ)]
  simp [b]
  ring

theorem distancePotential_deviation_at_origin (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ) (x : E) :
    |distancePotential μ x - distancePotential μ 0| ≤ ‖x‖ := by
  change |(∫ y : E, ‖x-y‖ ∂μ) - ∫ y : E, ‖(0:E)-y‖ ∂μ| ≤ ‖x‖
  rw [← integral_sub (integrable_potential_slice μ x h₁)
    (integrable_potential_slice μ 0 h₁), ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : E, ‖x‖ ∂μ := integral_mono_ae
      ((integrable_potential_slice μ x h₁).sub (integrable_potential_slice μ 0 h₁)).norm
      (integrable_const _) (Filter.Eventually.of_forall fun y => by
        change ‖‖x-y‖ - ‖(0:E)-y‖‖ ≤ ‖x‖
        rw [Real.norm_eq_abs, zero_sub, norm_neg]
        simpa [sub_neg_eq_add] using abs_norm_sub_norm_le (x - y) (-y))
    _ = _ := by simp

theorem mean_replacement_identity (μ ν ι σ τ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = ι + τ) (hν : ν = ι + σ)
    (hμ₁ : Integrable (fun z : E => ‖z‖) μ)
    (hν₁ : Integrable (fun z : E => ‖z‖) ν) :
    innerSpaceMean ν ν - innerSpaceMean μ μ =
      (∫ x, (distancePotential μ x + distancePotential ν x) ∂σ) -
      ∫ x, (distancePotential μ x + distancePotential ν x) ∂τ := by
  have hfμ : Integrable (fun x => distancePotential μ x + distancePotential ν x) μ :=
    (integrable_distancePotential μ μ hμ₁ hμ₁).add
      (integrable_distancePotential μ ν hμ₁ hν₁)
  have hfν : Integrable (fun x => distancePotential μ x + distancePotential ν x) ν :=
    (integrable_distancePotential ν μ hν₁ hμ₁).add
      (integrable_distancePotential ν ν hν₁ hν₁)
  let P := fun x => distancePotential μ x + distancePotential ν x
  have hι : ι ≤ μ := hμ ▸ Measure.le_add_right (le_refl ι)
  have hτ : τ ≤ μ := hμ ▸ Measure.le_add_left (le_refl τ)
  have hσ : σ ≤ ν := hν ▸ Measure.le_add_left (le_refl σ)
  have hsplitμ : (∫ x, P x ∂μ) = (∫ x, P x ∂ι) + ∫ x, P x ∂τ := by
    rw [hμ, integral_add_measure (hfμ.mono_measure hι) (hfμ.mono_measure hτ)]
  have hsplitν : (∫ x, P x ∂ν) = (∫ x, P x ∂ι) + ∫ x, P x ∂σ := by
    rw [hν, integral_add_measure (hfμ.mono_measure hι) (hfν.mono_measure hσ)]
  have hmu : (∫ x, P x ∂μ) = innerSpaceMean μ μ + innerSpaceMean μ ν := by
    unfold P
    rw [integral_add (integrable_distancePotential μ μ hμ₁ hμ₁)
      (integrable_distancePotential μ ν hμ₁ hν₁), potential_integral μ μ hμ₁ hμ₁,
      potential_integral μ ν hμ₁ hν₁]
  have hnu : (∫ x, P x ∂ν) = innerSpaceMean μ ν + innerSpaceMean ν ν := by
    unfold P
    rw [integral_add (integrable_distancePotential ν μ hν₁ hμ₁)
      (integrable_distancePotential ν ν hν₁ hν₁), potential_integral ν μ hν₁ hμ₁,
      potential_integral ν ν hν₁ hν₁, innerSpaceMean_symm ν μ]
  change _ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ
  linarith

end TailMoments
end VarianceCut

#print axioms VarianceCut.pair_square_sub_centroid
#print axioms VarianceCut.distancePotential_deviation_at_origin
#print axioms VarianceCut.mean_replacement_identity

namespace VarianceCut

section ActualTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem capped_tail_variance_nonincrease {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) (hc : c < ∞) (R L : ℝ) (hR : 0 ≤ R)
    (hL : R + 2 * innerSpaceMean μ μ ≤ L)
    (hcap : 1 ≤ (c • (volume : Measure E)) (Metric.closedBall 0 R)) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν ≤ c • (volume : Measure E) ∧
      ν (Metric.closedBall 0 L)ᶜ = 0 ∧ pairDistanceVariance ν ≤ pairDistanceVariance μ := by
  let := h.probability
  let S := Metric.closedBall (0:E) R
  let T := Metric.closedBall (0:E) L
  let ρ := c • (volume : Measure E)
  let m := innerSpaceMean μ μ
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hSL : R ≤ L := by linarith
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet
  have hST : S ⊆ T := Metric.closedBall_subset_closedBall hSL
  have hcapfin : ρ S < ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc (isCompact_closedBall (0:E) R).measure_lt_top
  obtain ⟨σ, hmass, hσS, hdom, hsupp, hprob⟩ :=
    VarianceTail.capacity_replacement μ ρ S T hS hT hST h.cap hcap hcapfin
  let ι := μ.restrict T
  let τ := μ.restrict Tᶜ
  let ν := ι+σ
  let : IsProbabilityMeasure ν := hprob
  have hσν : σ ≤ ν := Measure.le_add_left (le_refl _)
  let : IsFiniteMeasure σ := MeasureTheory.isFiniteMeasure_of_le _ hσν
  have hιμ : ι ≤ μ := Measure.restrict_le_self
  have hτμ : τ ≤ μ := Measure.restrict_le_self
  have hμsplit : μ = ι + τ := (μ.restrict_add_restrict_compl hT).symm
  have hσr : ∀ᵐ x ∂σ, 0 ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
    have hAE : ∀ᵐ x ∂σ, x ∈ S := by rwa [ae_iff]
    filter_upwards [hAE] with x hx
    exact ⟨norm_nonneg _, by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx⟩
  have hτr : ∀ᵐ x ∂τ, R+2*m ≤ ‖x‖ := by
    filter_upwards [ae_restrict_mem hT.compl] with x hx
    have hlt : L < ‖x‖ := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hx
    exact hL.trans hlt.le
  have hσ₂ : Integrable (fun x : E => ‖x‖^2) σ := by
    apply (integrable_const (R^2)).mono' (by fun_prop)
    filter_upwards [hσr] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 hR)]
  have hν₂ : Integrable (fun x : E => ‖x‖^2) ν :=
    (h.h₂.mono_measure hιμ).add_measure hσ₂
  have hν₁ : Integrable (fun x : E => ‖x‖) ν := by
    apply ((integrable_const (1:ℝ)).add hν₂).mono' (by fun_prop)
    exact Filter.Eventually.of_forall (by
      intro x
      change ‖‖x‖‖ ≤ 1 + ‖x‖^2
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1/2)])
  let P := fun x => distancePotential μ x + distancePotential ν x
  have hPσ : Integrable P σ :=
    ((integrable_distancePotential ν μ hν₁ h.firstMoment).add
      (integrable_distancePotential ν ν hν₁ hν₁)).mono_measure hσν
  have hPτ : Integrable P τ :=
    ((integrable_distancePotential μ μ h.firstMoment h.firstMoment).add
      (integrable_distancePotential μ ν h.firstMoment hν₁)).mono_measure hτμ
  have hdlo (x : E) : -2 * ‖x‖ ≤ P x - P 0 := by
    have a := neg_le_of_abs_le (distancePotential_deviation_at_origin μ h.firstMoment x)
    have b := neg_le_of_abs_le (distancePotential_deviation_at_origin ν hν₁ x)
    dsimp [P]
    linarith
  have hdhi (x : E) : P x - P 0 ≤ 2 * ‖x‖ := by
    have a := le_of_abs_le (distancePotential_deviation_at_origin μ h.firstMoment x)
    have b := le_of_abs_le (distancePotential_deviation_at_origin ν hν₁ x)
    dsimp [P]
    linarith
  let δ := innerSpaceMean ν ν - m
  have hδ : δ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ :=
    mean_replacement_identity μ ν ι σ τ hμsplit rfl h.firstMoment hν₁
  have hQμ : (∫ x : E, ‖x‖^2 ∂μ) = (∫ x : E, ‖x‖^2 ∂ι)+(∫ x : E, ‖x‖^2 ∂τ) := by
    rw [hμsplit, integral_add_measure (h.h₂.mono_measure hιμ) (h.h₂.mono_measure hτμ)]
  have hQν : (∫ x : E, ‖x‖^2 ∂ν) = (∫ x : E, ‖x‖^2 ∂ι)+(∫ x : E, ‖x‖^2 ∂σ) :=
    integral_add_measure (h.h₂.mono_measure hιμ) hσ₂
  have hV : pairDistanceVariance ν - pairDistanceVariance μ ≤
      2*((∫ x : E, ‖x‖^2 ∂σ)-(∫ x : E, ‖x‖^2 ∂τ))-2*m*δ-δ^2 := by
    rw [pairDistanceVariance, pairDistanceVariance, pair_square_sub_centroid ν hν₁ hν₂,
      centered_pair_square μ h.firstMoment h.h₂ h.centered, hQμ, hQν]
    dsimp [m, δ]
    nlinarith [sq_nonneg (‖∫ z : E, z ∂ν‖)]
  exact ⟨ν, hprob, hdom, hsupp,
    VarianceTail.no_increase_from_tail_moment_identities σ τ (fun x => ‖x‖) P
      R m (P 0) (pairDistanceVariance μ) (pairDistanceVariance ν) δ hR hm
      (by simpa [τ, Measure.restrict_apply_univ] using hmass) (h.firstMoment.mono_measure hτμ)
      hσ₂ (h.h₂.mono_measure hτμ) hPσ hPτ hσr hτr
      (Filter.Eventually.of_forall hdlo) (Filter.Eventually.of_forall hdhi) hδ hV⟩

end ActualTail
end VarianceCut

#print axioms VarianceCut.capped_tail_variance_nonincrease

/- SPDX-License-Identifier: MIT -/

open MeasureTheory Set Metric
open scoped BigOperators
namespace DistanceVarianceCoercive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dist_affine_scale (x y c : E) (r : ℝ) (hr : 0 < r) :
    dist y (x + r • c) = r * dist (r⁻¹ • (y-x)) c := by
  have hEq : y = x + r • (r⁻¹ • (y-x)) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  conv_lhs => rw [hEq]
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]

private theorem scaled_cover (T : Finset E)
    (hT : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4)) (x : E)
    (r : ℝ) (hr : 0 < r) :
    closedBall x (2*r) ⊆ ⋃ c ∈ T, ball (x + r • c) (r/4) := by
  intro y hy
  have hy' : ‖y-x‖ ≤ 2*r := by
    rwa [mem_closedBall, dist_eq_norm] at hy
  have H : (r⁻¹ • (y-x)) ∈ closedBall (0:E) 2 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ r⁻¹*(2*r) := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp
  obtain ⟨c,hcT,hc⟩ := mem_iUnion₂.mp (hT H)
  apply mem_iUnion₂.mpr
  refine ⟨c,hcT,?_⟩
  rw [mem_ball, dist_affine_scale x y c r hr]
  rw [mem_ball] at hc
  exact (mul_lt_mul_of_pos_left hc hr).trans_le (by norm_num [div_eq_mul_inv, mul_comm])

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private theorem some_ball_large (μ : Measure E) [IsProbabilityMeasure μ]
    (hD : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ))
    (m : ℝ) (hm : m = ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ) (hpos : 0 < m) :
    ∃ x : E, 1/4 ≤ μ.real (closedBall x (2*m)) := by
  by_contra! H
  have hpoint : ∀ᵐ x ∂μ, 3*m/2 ≤ ∫ y : E, dist x y ∂μ := by
    filter_upwards [hD.prod_right_ae] with x hx
    let S : Set E := (closedBall x (2*m))ᶜ
    have hS : MeasurableSet S := measurableSet_closedBall.compl
    have hV : 3/4 ≤ μ.real S := by
      rw [show μ.real S = 1-μ.real (closedBall x (2*m)) by
        rw [show S = (closedBall x (2*m))ᶜ from rfl, measureReal_compl measurableSet_closedBall]
        simp [Measure.real]]
      linarith [H x]
    have hcmp : ∀ y : E, S.indicator (fun _ : E ↦ 2*m) y ≤ dist x y := by
      intro y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        have U : 2*m < dist y x := lt_of_not_ge hy
        rw [dist_comm]
        exact U.le
      · rw [indicator_of_notMem hy]
        positivity
    calc
      _ ≤ μ.real S * (2*m) := by nlinarith
      _ = ∫ y : E, S.indicator (fun _ : E ↦ 2*m) y ∂μ := by
        rw [MeasureTheory.integral_indicator hS, setIntegral_const, smul_eq_mul]
      _ ≤ _ := integral_mono ((integrable_const _).indicator hS) hx hcmp
  have hc : (3*m/2) ≤ ∫ x : E, ∫ y : E, dist x y ∂μ ∂μ := by
    simpa [Measure.real] using
      integral_mono_ae (integrable_const (3*m/2)) hD.integral_prod_left hpoint
  rw [← integral_prod _ hD, ← hm] at hc
  linarith

omit [BorelSpace E] in
private theorem large_cell (μ : Measure E) [IsProbabilityMeasure μ] (T : Finset E)
    (hT : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4))
    (x : E) (m : ℝ) (hpos : 0 < m)
    (hx : 1/4 ≤ μ.real (closedBall x (2*m))) :
    ∃ c : E, 1/(4*(T.card+1):ℝ) ≤ μ.real (ball c (m/4)) := by
  by_contra! H
  have hcover := scaled_cover T hT x m hpos
  have hμ : μ.real (closedBall x (2*m)) ≤
      ∑ c ∈ T, μ.real (ball (x + m • c) (m/4)) :=
    (measureReal_mono hcover (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have hu : (∑ c ∈ T, μ.real (ball (x + m • c) (m/4))) ≤
      ∑ _c ∈ T, (1/(4*(T.card+1):ℝ)) :=
    Finset.sum_le_sum (fun c _ ↦ (H (x + m • c)).le)
  simp only [Finset.sum_const, nsmul_eq_mul] at hu
  have Z := (hx.trans (hμ.trans hu))
  have Z' : (1:ℝ)/4 ≤ (T.card:ℝ)/(4*(T.card+1)) := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using Z
  have R := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(T.card+1))).mp Z'
  linarith

/-- Any normed space with a compact radius-two ball has a uniform positive
variance-to-mean-squared constant for pairwise distances under probability laws. -/
theorem uniform_distance_variance (hcompact : IsCompact (closedBall (0:E) 2)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      let m := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
      Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) →
      Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) →
      κ*m^2 ≤ ∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ := by
  classical
  obtain ⟨S,_,hS,hCov⟩ := hcompact.finite_cover_balls (show (0:ℝ) < 1/4 by norm_num)
  let T := hS.toFinset
  have hTCov : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4) := by
    simpa [T] using hCov
  let b : ℝ := 1/(4*(T.card+1):ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b^2/4,by positivity,?_⟩
  intro μ _ m hD hV
  have hm₀ : 0 ≤ m := integral_nonneg (fun _ ↦ dist_nonneg)
  rcases eq_or_lt_of_le hm₀ with he | hp
  · simp only [← he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    exact integral_nonneg (fun _ ↦ sq_nonneg _)
  obtain ⟨x,hx⟩ := some_ball_large μ hD m rfl hp
  obtain ⟨c,hc⟩ := large_cell μ T hTCov x m hp hx
  let A := ball c (m/4)
  have hMeas : MeasurableSet (A ×ˢ A) := measurableSet_ball.prod measurableSet_ball
  have hDt : ∀ p : E × E, (A ×ˢ A).indicator (fun _ ↦ m^2/4) p ≤
      (dist p.1 p.2-m)^2 := by
    intro p
    by_cases h : p ∈ A ×ˢ A
    · rw [indicator_of_mem h]
      have h₁ : dist p.1 c < m/4 := h.1
      have h₂ : dist p.2 c < m/4 := h.2
      have hdist := dist_triangle_right p.1 p.2 c
      nlinarith [sq_nonneg (dist p.1 p.2-m), mul_nonneg (show 0 ≤ m/2-dist p.1 p.2 by linarith)
        (show 0 ≤ 3*m/2-dist p.1 p.2 by linarith)]
    · rw [indicator_of_notMem h]
      positivity
  have hcmp := integral_mono ((integrable_const (m^2/4)).indicator hMeas) hV hDt
  rw [MeasureTheory.integral_indicator hMeas, setIntegral_const, smul_eq_mul, measureReal_prod_prod] at hcmp
  have hh : b ≤ μ.real A := hc
  have hs : b^2 ≤ (μ.real A)^2 := pow_le_pow_left₀ hb.le hh 2
  calc
    b^2/4*m^2 = b^2*(m^2/4) := by ring
    _ ≤ (μ.real A)^2*(m^2/4) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by simpa only [pow_two] using hcmp

omit [NormedSpace ℝ E] [BorelSpace E] in
private theorem variance_dist_eq_second_sub (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℝ) (hm : m = ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ)
    (hD : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ))
    (hD2 : Integrable (fun p : E × E ↦ (dist p.1 p.2)^2) (μ.prod μ)) :
    (∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ) =
      (∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ)-m^2 := by
  have he : ∀ p : E × E, (dist p.1 p.2-m)^2 =
      (dist p.1 p.2)^2 - (2*m)*dist p.1 p.2 + m^2 := by intro p; ring
  have hInt := hD2.sub (hD.const_mul (2*m))
  have HH := integral_add hInt (integrable_const (m^2))
  simp only [Pi.sub_apply] at HH
  simp_rw [he]
  rw [HH, integral_sub hD2 (hD.const_mul (2*m)),
    MeasureTheory.integral_const_mul, ← hm]
  simp [Measure.real]
  ring

/-- Uniform control of the raw second moment of pairwise distance by its variance. -/
theorem distance_variance_controls_second (hcompact : IsCompact (closedBall (0:E) 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      let m := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
      Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) →
      Integrable (fun p : E × E ↦ (dist p.1 p.2)^2) (μ.prod μ) →
      (∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ) ≤
        C * ((∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ) - m^2) := by
  obtain ⟨κ,hκ,h⟩ := uniform_distance_variance hcompact
  refine ⟨1+κ⁻¹,by positivity,?_⟩
  intro μ _ m hD hD2
  have hInt : Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) := by
    have HI := (hD2.sub (hD.const_mul (2*m))).add (integrable_const (m^2))
    apply HI.congr
    filter_upwards [] with p
    change (dist p.1 p.2)^2 - (2*m)*dist p.1 p.2 + m^2 = (dist p.1 p.2-m)^2
    ring
  have H := h μ hD hInt
  change κ*m^2 ≤ _ at H
  rw [variance_dist_eq_second_sub μ m rfl hD hD2] at H
  have K := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hκ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at K
  linarith

end DistanceVarianceCoercive
#print axioms DistanceVarianceCoercive.distance_variance_controls_second
#print axioms DistanceVarianceCoercive.uniform_distance_variance

/- SPDX-License-Identifier: MIT -/

open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace DistanceVarianceTight

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform second moment bounds imply weak relative compactness of probability laws. -/
theorem compact_closure_of_uniform_second (S : Set (ProbabilityMeasure E)) (B : ℝ≥0)
    (hB : ∀ μ ∈ S, (∫⁻ x : E, ENNReal.ofReal (‖x‖^2) ∂(μ : Measure E)) ≤ (B:ℝ≥0∞)) :
    IsCompact (closure S) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · subst ε
    exact ⟨∅,isCompact_empty,fun _ _ ↦ le_top⟩
  have hepos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let R := Real.sqrt ((B:ℝ)/ε.toReal)+1
  have hp : 0 < R := by dsimp [R]; positivity
  refine ⟨closedBall (0:E) R,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hF : Measurable (fun x : E ↦ ENNReal.ofReal (‖x‖^2)) := by fun_prop
  have H := meas_ge_le_lintegral_div (μ := (μ : Measure E)) hF.aemeasurable
    (show ENNReal.ofReal (R^2) ≠ 0 by positivity)
    (show ENNReal.ofReal (R^2) ≠ ∞ by finiteness)
  have hsub : (closedBall (0:E) R)ᶜ ⊆ {x : E | ENNReal.ofReal (R^2) ≤ ENNReal.ofReal (‖x‖^2)} := by
    intro x hx
    have hdist : R < ‖x‖ := by
      have J : ¬ dist x 0 ≤ R := hx
      simpa using lt_of_not_ge J
    simpa using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp.le hdist.le 2)
  calc
    _ ≤ _ := (measure_mono hsub).trans H
    _ ≤ (B:ℝ≥0∞) / ENNReal.ofReal (R^2) := ENNReal.div_le_div_right (hB μ hμ) _
    _ ≤ ε := by
      apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp))) (by finiteness)).2
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hepos.le]
      have haux : (B:ℝ)/ε.toReal ≤ R^2 := by
        dsimp [R]
        have hb : 0 ≤ (B:ℝ)/ε.toReal := by positivity
        have heq := Real.sq_sqrt hb
        nlinarith [Real.sqrt_nonneg ((B:ℝ)/ε.toReal)]
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal ((div_le_iff₀ hepos).mp haux |>.trans_eq (mul_comm _ _))

end DistanceVarianceTight
#print axioms DistanceVarianceTight.compact_closure_of_uniform_second

open Filter
open scoped Topology
namespace DistanceVarianceTight

/-- Weak limits preserve domination by a fixed outer-regular measure. -/
theorem measure_cap_of_weak_limit {X ι : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    (cap : Measure X) [Measure.OuterRegular cap]
    (L : Filter ι) [L.NeBot] (P : ι → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (hμ : Tendsto P L (𝓝 μ))
    (hcap : ∀ᶠ i in L, (P i : Measure X) ≤ cap) : (μ : Measure X) ≤ cap := by
  apply Measure.le_iff'.mpr
  intro A
  by_contra! hd
  obtain ⟨U,hAU,hU,hlt⟩ := A.exists_isOpen_lt_of_lt _ hd
  have hL : (L.liminf fun i ↦ (P i : Measure X) U) ≤ cap U := by
    simpa using (liminf_le_liminf (hcap.mono fun _ hi ↦ hi U))
  exact (not_le_of_gt hlt)
    ((measure_mono hAU).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hU).trans hL))

end DistanceVarianceTight
#print axioms DistanceVarianceTight.measure_cap_of_weak_limit


open Filter
open scoped Topology
namespace DistanceVarianceTight

section Compact
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [CompactSpace X] in
theorem isClosed_measure_cap (cap : Measure X) [Measure.OuterRegular cap] :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) ≤ cap} := by
  let S : Set (ProbabilityMeasure X) := {μ | (μ : Measure X) ≤ cap}
  change IsClosed S
  apply isClosed_of_closure_subset
  intro μ hμ
  let : (𝓝[S] μ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hμ
  have ht : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) (𝓝[S] μ) (𝓝 μ) := nhdsWithin_le_nhds
  exact measure_cap_of_weak_limit cap (𝓝[S] μ) id μ ht self_mem_nhdsWithin

noncomputable def compactKernelVariance (f : C(X × X, ℝ))
    (μ : ProbabilityMeasure X) : ℝ :=
  (∫ p, (f p)^2 ∂((μ.prod μ) : Measure (X × X))) -
      (∫ p, f p ∂((μ.prod μ) : Measure (X × X)))^2

theorem continuous_compactKernelVariance (f : C(X × X, ℝ)) :
    Continuous (compactKernelVariance f) := by
  have hprod : Continuous (fun μ : ProbabilityMeasure X ↦ μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  let fsq : C(X × X, ℝ) := ⟨fun x ↦ (f x)^2, f.continuous.pow 2⟩
  have hi := (ProbabilityMeasure.continuous_integral_continuousMap f).comp hprod
  have hsq := (ProbabilityMeasure.continuous_integral_continuousMap fsq).comp hprod
  exact hsq.sub (hi.pow 2)

theorem exists_compact_capped_variance_min
    (cap : Measure X) [Measure.OuterRegular cap] (f : C(X × X, ℝ))
    (h : ∃ μ : ProbabilityMeasure X, (μ : Measure X) ≤ cap) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) ≤ cap ∧
      ∀ ν : ProbabilityMeasure X, (ν : Measure X) ≤ cap →
        compactKernelVariance f μ ≤ compactKernelVariance f ν := by
  obtain ⟨μ,hμ,hmin⟩ := (isClosed_measure_cap cap).isCompact.exists_isMinOn
    h (continuous_compactKernelVariance f).continuousOn
  exact ⟨μ,hμ,fun ν hν ↦ hmin hν⟩

end Compact
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_compact_capped_variance_min

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def pairDistVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(μ.prod μ)) -
    (∫ p : E × E, dist p.1 p.2 ∂(μ.prod μ)) ^ 2

theorem exists_supported_capped_variance_min (K : Set E) (hK : IsCompact K)
    (cap : Measure E)
    [Measure.OuterRegular (cap.comap (Subtype.val : K → E))]
    (h : ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → (ν : Measure E) Kᶜ = 0 →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → E := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet
  have hKf : range f = K := Subtype.range_coe
  let k : C(K × K, ℝ) :=
    ⟨fun p ↦ dist (f p.1) (f p.2), (continuous_subtype_val.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)⟩
  let push (μ : ProbabilityMeasure K) : ProbabilityMeasure E :=
    μ.map hf.measurable.aemeasurable
  let pull (ν : ProbabilityMeasure E) (hv : (ν : Measure E) Kᶜ = 0) : ProbabilityMeasure K :=
    ⟨(ν : Measure E).comap f, ⟨by
      rw [hf.comap_apply, image_univ, hKf]
      have hv' : ∀ᵐ x ∂(ν : Measure E), x ∈ K := by rw [ae_iff]; exact hv
      rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hv', measure_univ]⟩⟩
  have pull_le {ν : ProbabilityMeasure E} (hν : (ν : Measure E) ≤ cap)
      (hs : (ν : Measure E) Kᶜ = 0) :
      (pull ν hs : Measure K) ≤ cap.comap f := by
    apply Measure.le_iff'.mpr
    intro A
    change (ν : Measure E).comap f A ≤ cap.comap f A
    simp only [hf.comap_apply]
    exact hν _
  have push_pull (ν : ProbabilityMeasure E) (hs : (ν : Measure E) Kᶜ = 0) :
      (push (pull ν hs) : Measure E) = (ν : Measure E) := by
    change ((ν : Measure E).comap f).map f = (ν : Measure E)
    rw [hf.map_comap, hKf]
    exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hs)
  have cost (μ : ProbabilityMeasure K) :
      pairDistVariance (push μ : Measure E) = compactKernelVariance k μ := by
    change (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(((μ : Measure K).map f).prod
      ((μ : Measure K).map f))) -
      (∫ p : E × E, dist p.1 p.2 ∂(((μ : Measure K).map f).prod
      ((μ : Measure K).map f))) ^ 2 = _
    rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
    rw [(hf.prodMap hf).integral_map, (hf.prodMap hf).integral_map]
    rfl
  obtain ⟨ν,hν,hs⟩ := h
  obtain ⟨μ,hμ,hmin⟩ := exists_compact_capped_variance_min (cap.comap f) k
    ⟨pull ν hs, pull_le hν hs⟩
  refine ⟨push μ, ?_, ?_, ?_⟩
  · change (μ : Measure K).map f ≤ cap
    exact ((Measure.map_mono hμ hf.measurable).trans (by
      rw [hf.map_comap]
      exact Measure.restrict_le_self))
  · change (μ : Measure K).map f Kᶜ = 0
    rw [hf.map_apply]
    have hh : f ⁻¹' Kᶜ = ∅ := by
      ext x
      simp [f]
    rw [hh, measure_empty]
  · intro ρ hρ hρs
    rw [cost, ← push_pull ρ hρs, cost]
    exact hmin _ (pull_le hρ hρs)
end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_supported_capped_variance_min

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem exists_supported_capped_variance_min_of_finite (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (h : ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → (ν : Measure E) Kᶜ = 0 →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  let : IsFiniteMeasure (cap.comap (Subtype.val : K → E)) := ⟨by
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet, image_univ, Subtype.range_coe]
    exact hc⟩
  exact exists_supported_capped_variance_min K hK cap h
end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_supported_capped_variance_min_of_finite

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- It suffices to replace competitors no worse than the reference law by
capped laws of compact support with no increase in variance. -/
theorem exists_global_capped_variance_min_of_replacement (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ cap)
    (hrefs : (ref : Measure E) Kᶜ = 0)
    (hreplace : ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap →
      pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E) →
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        pairDistVariance (σ : Measure E) ≤ pairDistVariance (ν : Measure E)) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  obtain ⟨μ,hμ,hμs,hmin⟩ := exists_supported_capped_variance_min_of_finite K hK cap hc
    ⟨ref,href,hrefs⟩
  refine ⟨μ,hμ,hμs,?_⟩
  intro ν hν
  by_cases hle : pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E)
  · obtain ⟨σ,hσ,hσs,hvar⟩ := hreplace ν hν hle
    exact (hmin σ hσ hσs).trans hvar
  · exact (hmin ref href hrefs).trans (le_of_lt (lt_of_not_ge hle))

end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_global_capped_variance_min_of_replacement

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- It suffices to replace competitors no worse than the reference law by
capped laws of compact support with no increase in variance. -/
theorem exists_global_capped_variance_min_of_good_replacement (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (Good : ProbabilityMeasure E → Prop)
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ cap)
    (hrefs : (ref : Measure E) Kᶜ = 0)
    (hgood : ∀ μ : ProbabilityMeasure E, (μ : Measure E) Kᶜ = 0 → Good μ)
    (hreplace : ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → Good ν →
      pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E) →
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        pairDistVariance (σ : Measure E) ≤ pairDistVariance (ν : Measure E)) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧ Good μ ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → Good ν →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  obtain ⟨μ,hμ,hμs,hmin⟩ := exists_supported_capped_variance_min_of_finite K hK cap hc
    ⟨ref,href,hrefs⟩
  refine ⟨μ,hμ,hμs,hgood μ hμs,?_⟩
  intro ν hν hνg
  by_cases hle : pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E)
  · obtain ⟨σ,hσ,hσs,hvar⟩ := hreplace ν hν hνg hle
    exact (hmin σ hσ hσs).trans hvar
  · exact (hmin ref href hrefs).trans (le_of_lt (lt_of_not_ge hle))

end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_global_capped_variance_min_of_good_replacement

namespace DistanceVarianceTight
section CompactMoments
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem secondMoment_of_compact_support {K : Set E} (hK : IsCompact K)
    (μ : ProbabilityMeasure E) (hs : (μ : Measure E) Kᶜ = 0) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (μ : Measure E) := by
  let := μ.prop
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hμ : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hs
  apply (integrable_const ((max 0 R) ^ 2) : Integrable (fun _ : E ↦ (max 0 R) ^ 2)
    (μ : Measure E)).mono' (by fun_prop)
  filter_upwards [hμ] with x hx
  have hxR : ‖x‖ ≤ R := by simpa [dist_zero_right] using hR hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg x, le_max_right 0 R]
end CompactMoments
end DistanceVarianceTight
#print axioms DistanceVarianceTight.secondMoment_of_compact_support

namespace DistanceVarianceTight
section Center
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem recenter_capped_variance (cap : Measure E)
    (hinv : ∀ a : E, cap.map (fun x ↦ x + a) = cap)
    (μ : ProbabilityMeasure E) (hcap : (μ : Measure E) ≤ cap)
    (h₂ : Integrable (fun x : E ↦ ‖x‖^2) (μ : Measure E)) :
    ∃ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap ∧
      Integrable (fun x : E ↦ ‖x‖^2) (ν : Measure E) ∧
      (∫ x : E, x ∂(ν : Measure E)) = 0 ∧
      pairDistVariance (ν : Measure E) = pairDistVariance (μ : Measure E) := by
  let m : E := ∫ x : E, x ∂(μ : Measure E)
  let e := MeasurableEquiv.addRight (-m)
  let f : E → E := e
  have hf : MeasurableEmbedding f := e.measurableEmbedding
  let ν : ProbabilityMeasure E := μ.map hf.measurable.aemeasurable
  let := μ.prop
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · change (μ : Measure E).map f ≤ cap
    exact (Measure.map_mono hcap hf.measurable).trans_eq (hinv (-m))
  · change Integrable (fun x : E ↦ ‖x‖^2) ((μ : Measure E).map f)
    rw [hf.integrable_map_iff]
    have hm : Integrable (fun x : E ↦ 2 * ‖x‖ ^ 2 + 2 * ‖m‖ ^ 2) (μ : Measure E) :=
      (h₂.const_mul 2).add (integrable_const _)
    have hg : Measurable (fun x : E ↦ ‖x‖ ^ 2) := by fun_prop
    apply hm.mono' (hg.comp hf.measurable).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖x + -m‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖x + -m‖ ≤ ‖x‖ + ‖m‖ := by simpa using norm_add_le x (-m)
    nlinarith [norm_nonneg (x + -m), norm_nonneg x, norm_nonneg m, sq_nonneg (‖x‖ - ‖m‖)]
  · change (∫ x : E, x ∂((μ : Measure E).map f)) = 0
    rw [hf.integral_map]
    have hx : Integrable (fun x : E ↦ x) (μ : Measure E) := by
      refine (integrable_norm_iff (measurable_id.aestronglyMeasurable : AEStronglyMeasurable
        (fun x : E ↦ x) (μ : Measure E))).mp ?_
      apply (h₂.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
      filter_upwards [] with x
      change ‖‖x‖‖ ≤ ‖x‖ ^ 2 + 1
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    change (∫ x : E, x + -m ∂(μ : Measure E)) = 0
    rw [integral_add hx (integrable_const _), MeasureTheory.integral_const]
    simp [m]
  · unfold pairDistVariance
    change (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(((μ : Measure E).map f).prod
      ((μ : Measure E).map f))) -
      (∫ p : E × E, dist p.1 p.2 ∂(((μ : Measure E).map f).prod
      ((μ : Measure E).map f))) ^ 2 = _
    rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
    rw [(hf.prodMap hf).integral_map, (hf.prodMap hf).integral_map]
    change (∫ p : E × E, dist (p.1 + -m) (p.2 + -m)^2 ∂((μ : Measure E).prod μ)) -
      (∫ p : E × E, dist (p.1 + -m) (p.2 + -m) ∂((μ : Measure E).prod μ))^2 = _
    simp [dist_eq_norm]
end Center
end DistanceVarianceTight
#print axioms DistanceVarianceTight.recenter_capped_variance


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem pairDistVariance_agrees (μ : Measure E) :
    DistanceVarianceTight.pairDistVariance μ = pairDistanceVariance μ := by
  simp only [DistanceVarianceTight.pairDistVariance, pairDistanceVariance, innerSpaceMean, dist_eq_norm]

theorem uniform_centered_mean_coercivity :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {c : ℝ≥0∞} {μ : Measure E}, CenteredCappedLaw c μ →
      κ * (innerSpaceMean μ μ)^2 ≤ pairDistanceVariance μ := by
  obtain ⟨κ,hκ,hco⟩ := DistanceVarianceCoercive.uniform_distance_variance
    (isCompact_closedBall (0 : E) 2)
  refine ⟨κ,hκ,?_⟩
  intro c μ hμ
  let := hμ.probability
  let m : ℝ := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
  have hd : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) := by
    apply ((hμ.firstMoment.comp_fst μ).add (hμ.firstMoment.comp_snd μ)).mono' (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact norm_sub_le _ _
  have hd2 : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) (μ.prod μ) := by
    apply (((hμ.h₂.comp_fst μ).const_mul 2).add ((hμ.h₂.comp_snd μ).const_mul 2)).mono'
      (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2 ^ 2‖ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le p.1 p.2
    rw [← dist_eq_norm] at h
    nlinarith [dist_nonneg (x := p.1) (y := p.2), norm_nonneg p.1, norm_nonneg p.2,
      sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have heq (p : E × E) : (dist p.1 p.2-m)^2 =
      (dist p.1 p.2 ^ 2 - (2*m) * dist p.1 p.2) + m^2 := by ring
  have hi := (hd2.sub (hd.const_mul (2*m))).add (integrable_const (m^2))
  have hv : Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) :=
    hi.congr (Filter.Eventually.of_forall fun p ↦ (heq p).symm)
  have H := hco μ hd hv
  change κ * m^2 ≤ ∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ at H
  simp_rw [heq] at H
  have HI := integral_add (hd2.sub (hd.const_mul (2*m))) (integrable_const (m^2))
  simp only [Pi.sub_apply] at HI
  rw [HI, integral_sub hd2 (hd.const_mul (2*m)), MeasureTheory.integral_const_mul] at H
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at H
  have hm : m = innerSpaceMean μ μ := by simp only [m, innerSpaceMean, dist_eq_norm]
  rw [hm] at H
  rw [pairDistanceVariance]
  simp only [dist_eq_norm] at H
  rw [← show innerSpaceMean μ μ = (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ) from rfl] at H
  nlinarith

private theorem cap_translate (c : ℝ≥0∞) (a : E) :
    (c • (volume : Measure E)).map (fun x ↦ x+a) = c • (volume : Measure E) := by
  rw [Measure.map_smul, map_add_right_eq_self]

theorem exists_centered_capped_minimizer_of_reference {c : ℝ≥0∞} (hc : c < ∞)
    (R : ℝ) (hR : 0 ≤ R)
    (hrefcap : 1 ≤ (c • (volume : Measure E)) (closedBall 0 R))
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ c • (volume : Measure E))
    (hrefs : (ref : Measure E) (closedBall 0 R)ᶜ = 0) :
    ∃ μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨κ,hκ,hco⟩ := uniform_centered_mean_coercivity (E := E)
  let V := pairDistanceVariance (ref : Measure E)
  let M := Real.sqrt (max 0 (V / κ))
  let L := R + 2*M
  let K := closedBall (0:E) L
  let cap : Measure E := c • (volume : Measure E)
  have hML : 0 ≤ M := Real.sqrt_nonneg _
  have hRL : R ≤ L := by dsimp [L]; linarith
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKfin : cap K < ∞ := by
    change (c • (volume : Measure E)) K < ∞
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc hK.measure_lt_top
  have hrefK : (ref : Measure E) Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (closedBall_subset_closedBall hRL)) hrefs
  let Good : ProbabilityMeasure E → Prop := fun ν ↦
    Integrable (fun x : E ↦ ‖x‖^2) (ν : Measure E)
  have hgood (ν : ProbabilityMeasure E) (h : (ν : Measure E) Kᶜ = 0) : Good ν :=
    DistanceVarianceTight.secondMoment_of_compact_support hK ν h
  have hrepl (ν : ProbabilityMeasure E) (hν : (ν : Measure E) ≤ cap) (hν₂ : Good ν)
      (hvar : DistanceVarianceTight.pairDistVariance (ν : Measure E) ≤
        DistanceVarianceTight.pairDistVariance (ref : Measure E)) :
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        DistanceVarianceTight.pairDistVariance (σ : Measure E) ≤
          DistanceVarianceTight.pairDistVariance (ν : Measure E) := by
    obtain ⟨ν',hν'cap,hν'₂,hν'0,hν'eq⟩ :=
      DistanceVarianceTight.recenter_capped_variance cap (cap_translate c) ν hν hν₂
    have hn : CenteredCappedLaw c (ν' : Measure E) :=
      ⟨ν'.prop,hν'cap,hν'₂,hν'0⟩
    rw [pairDistVariance_agrees, pairDistVariance_agrees] at hν'eq hvar
    have hnV : pairDistanceVariance (ν' : Measure E) ≤ V := hν'eq.trans_le hvar
    let m := innerSpaceMean (ν' : Measure E) (ν' : Measure E)
    have hm : 0 ≤ m := integral_nonneg (fun _ ↦ norm_nonneg _)
    have hmsq : m^2 ≤ M^2 := by
      have hh : κ*m^2 ≤ V := (hco hn).trans hnV
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact ((le_div_iff₀ hκ).mpr (by simpa [mul_comm] using hh)).trans (le_max_right _ _)
    have htail : R + 2*m ≤ L := by dsimp [L]; nlinarith
    obtain ⟨σ,hσ,hσc,hσs,hσv⟩ := capped_tail_variance_nonincrease hn hc R L hR htail hrefcap
    refine ⟨⟨σ,hσ⟩,hσc,hσs,?_⟩
    rw [pairDistVariance_agrees, pairDistVariance_agrees]
    exact hσv.trans_eq hν'eq
  obtain ⟨μ,hμc,_,hμ₂,hmin⟩ :=
    DistanceVarianceTight.exists_global_capped_variance_min_of_good_replacement
      K hK cap hKfin Good ref href hrefK hgood hrepl
  obtain ⟨μ',hμ'cap,hμ'₂,hμ'0,hμ'eq⟩ :=
    DistanceVarianceTight.recenter_capped_variance cap (cap_translate c) μ hμc hμ₂
  refine ⟨μ', ⟨μ'.prop,hμ'cap,hμ'₂,hμ'0⟩, ?_⟩
  intro ν hν
  have hv := hmin ⟨ν,hν.probability⟩ hν.cap hν.h₂
  rw [pairDistVariance_agrees, pairDistVariance_agrees] at hμ'eq hv
  exact hμ'eq.trans_le hv

end VarianceCut
#print axioms VarianceCut.exists_centered_capped_minimizer_of_reference

open MeasureTheory Set
open scoped ENNReal

namespace VarianceTail

theorem exists_capped_unit_ball_radius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 0 < Module.finrank ℝ E) {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (c • (volume : Measure E)) (Metric.closedBall 0 r) = 1 := by
  let d := Module.finrank ℝ E
  let V := (volume : Measure E) (Metric.closedBall 0 1)
  let u := c * V
  have hV₀ : 0 < V := Metric.measure_closedBall_pos volume (0 : E) zero_lt_one
  have hVfin : V < ∞ := (isCompact_closedBall (0:E) 1).measure_lt_top
  have hu₀ : u ≠ 0 := mul_ne_zero hc₀ hV₀.ne'
  have hufin : u ≠ ∞ := (ENNReal.mul_lt_top hc hVfin).ne
  have hui₀ : u⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hufin
  have huifin : u⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hu₀
  let r := (u⁻¹).toReal ^ (d:ℝ)⁻¹
  have hp : 0 < (u⁻¹).toReal := ENNReal.toReal_pos hui₀ huifin
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  refine ⟨r, hr, ?_⟩
  have hpower : r ^ d = (u⁻¹).toReal :=
    Real.rpow_inv_natCast_pow hp.le (Nat.ne_of_gt hd)
  rw [Measure.smul_apply, smul_eq_mul, Measure.addHaar_closedBall' _ _ hr.le]
  change c * (ENNReal.ofReal (r ^ d) * V) = _
  rw [hpower, ENNReal.ofReal_toReal huifin, mul_left_comm c, ← show u = c * V from rfl]
  exact ENNReal.inv_mul_cancel hu₀ hufin

#print axioms VarianceTail.exists_capped_unit_ball_radius

end VarianceTail


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_centered_capped_minimizer
    (hd : 0 < Module.finrank ℝ E) {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃ μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨R,hR,hmass⟩ := VarianceTail.exists_capped_unit_ball_radius (E:=E) hd hc hc₀
  let cap : Measure E := c • (volume : Measure E)
  let K := closedBall (0:E) R
  let ref : ProbabilityMeasure E := ⟨cap.restrict K, ⟨by rwa [Measure.restrict_apply_univ]⟩⟩
  have href : (ref : Measure E) ≤ cap := Measure.restrict_le_self
  have hzero : (ref : Measure E) Kᶜ = 0 := by
    change cap.restrict K Kᶜ = 0
    rw [Measure.restrict_apply' isClosed_closedBall.measurableSet, compl_inter_self, measure_empty]
  exact exists_centered_capped_minimizer_of_reference hc R hR.le hmass.ge ref href hzero

end VarianceCut
#print axioms VarianceCut.exists_centered_capped_minimizer

open MeasureTheory Set
open scoped ENNReal
namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def pairVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) -
    (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ)^2

noncomputable def uniformOn (v : ℝ≥0∞) (S : Set E) : Measure E :=
  (v⁻¹ • (volume : Measure E)).restrict S

structure CappedCentered (c : ℝ≥0∞) (μ : Measure E) : Prop where
  probability : IsProbabilityMeasure μ
  cap : μ ≤ c • (volume : Measure E)
  second : Integrable (fun x : E => ‖x‖^2) μ
  centered : (∫ x : E, x ∂μ) = 0

def SetCompetitor (v : ℝ≥0∞) (S : Set E) : Prop :=
  MeasurableSet S ∧ (volume : Measure E) S = v ∧
  Integrable (fun z : E × E => ‖z.1 - z.2‖^2) ((uniformOn v S).prod (uniformOn v S))

theorem variance_map_add (μ : Measure E) [IsProbabilityMeasure μ] (b : E) :
    pairVariance (μ.map (fun x : E => x + b)) = pairVariance μ := by
  have hf : Measurable (fun x : E => x + b) := by fun_prop
  have hp : Measurable (Prod.map (fun x : E => x + b) (fun x : E => x + b)) :=
    hf.prodMap hf
  unfold pairVariance
  rw [Measure.map_prod_map μ μ hf hf]
  rw [integral_map hp.aemeasurable (show Measurable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) by fun_prop).aestronglyMeasurable,
    integral_map hp.aemeasurable (show Measurable (fun p : E × E => ‖p.1 - p.2‖) by fun_prop).aestronglyMeasurable]
  simp [Prod.map]

theorem uniformOn_probability (v : ℝ≥0∞) (S : Set E) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hS : (volume : Measure E) S = v) : IsProbabilityMeasure (uniformOn v S) := by
  constructor
  rw [uniformOn, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, hS,
    ENNReal.inv_mul_cancel hv hvt]

theorem uniformOn_cap (v : ℝ≥0∞) (S : Set E) :
    uniformOn v S ≤ v⁻¹ • (volume : Measure E) :=
  Measure.restrict_le_self

theorem uniformOn_translate (v : ℝ≥0∞) (S : Set E) (b : E) :
    (uniformOn v S).map (fun x : E => x + b) =
      uniformOn v ((fun x : E => x - b) ⁻¹' S) := by
  let T : E ≃ᵐ E := MeasurableEquiv.addRight b
  have hT : (T : E → E) = fun x : E => x + b := rfl
  rw [← hT]
  unfold uniformOn
  have hs : T ⁻¹' ((fun x : E => x - b) ⁻¹' S) = S := by
    ext x
    simp [hT]
  calc
    _ = ((v⁻¹ • (volume : Measure E)).restrict (T ⁻¹' ((fun x : E => x - b) ⁻¹' S))).map T := by rw [hs]
    _ = _ := by
      rw [← T.measurableEmbedding.restrict_map, Measure.map_smul, hT, (measurePreserving_add_right volume b).map_eq]

theorem recenter_cap (c : ℝ≥0∞) (μ : Measure E) [IsProbabilityMeasure μ]
    (hcap : μ ≤ c • (volume : Measure E)) (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    CappedCentered c (μ.map (fun x : E => x + -(∫ z : E, z ∂μ))) := by
  let b := -(∫ z : E, z ∂μ)
  let f := fun x : E => x + b
  have hf : Measurable f := by dsimp [f]; fun_prop
  change CappedCentered c (μ.map f)
  refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_, ?_⟩
  · have hh := Measure.map_mono hcap hf
    rwa [Measure.map_smul, show μ.map f = μ.map f from rfl,
      show Measure.map f (volume : Measure E) = volume from
      (measurePreserving_add_right volume b).map_eq] at hh
  · apply (integrable_map_measure (by fun_prop) hf.aemeasurable).2
    refine ((h₂.const_mul 2).add (integrable_const (2 * ‖b‖^2))).mono' (by fun_prop) ?_
    filter_upwards with x
    change ‖(‖x+b‖ ^ 2 : ℝ)‖ ≤ 2 * ‖x‖^2 + 2 * ‖b‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_add_le x b, norm_nonneg (x+b), add_nonneg (norm_nonneg x) (norm_nonneg b),
      sq_nonneg (‖x‖-‖b‖), mul_nonneg (sub_nonneg.mpr (norm_add_le x b))
        (show 0 ≤ ‖x‖ + ‖b‖ + ‖x+b‖ by positivity)]
  · have hnorm : Integrable (fun x : E => ‖x‖) μ := by
      refine ((integrable_const (1 : ℝ)).add h₂).mono' (by fun_prop) ?_
      filter_upwards with x
      change ‖(‖x‖ : ℝ)‖ ≤ 1 + ‖x‖ ^ 2
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖-1/2)]
    have hi : Integrable (fun x : E => x) μ := (integrable_norm_iff (by fun_prop)).mp hnorm
    rw [integral_map hf.aemeasurable (by fun_prop)]
    change (∫ x : E, x + b ∂μ) = 0
    rw [integral_add hi (integrable_const b)]
    simp [b]

theorem second_iff_pair_second (μ : Measure E) [IsProbabilityMeasure μ] :
    Integrable (fun x : E => ‖x‖^2) μ ↔
      Integrable (fun z : E × E => ‖z.1 - z.2‖^2) (μ.prod μ) := by
  constructor
  · intro h
    refine (((h.comp_fst μ).const_mul 2).add ((h.comp_snd μ).const_mul 2)).mono'
      ((show Measurable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) by fun_prop).aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖(‖z.1-z.2‖^2 : ℝ)‖ ≤ 2 * ‖z.1‖^2 + 2 * ‖z.2‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖z.1‖-‖z.2‖), mul_nonneg (sub_nonneg.mpr (norm_sub_le z.1 z.2))
      (show 0 ≤ ‖z.1‖ + ‖z.2‖ + ‖z.1-z.2‖ by positivity)]
  · intro h
    obtain ⟨y,hy⟩ := h.prod_left_ae.exists
    refine ((hy.const_mul 2).add (integrable_const (2 * ‖y‖^2))).mono' (by fun_prop) ?_
    filter_upwards with x
    change ‖(‖x‖^2 : ℝ)‖ ≤ 2 * ‖x-y‖^2 + 2 * ‖y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
    nlinarith [sq_nonneg (‖x-y‖-‖y‖), mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ ‖x-y‖ + ‖y‖ + ‖x‖ by positivity)]

def shell (a b : ℝ) : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shell_measurable (a b : ℝ) : MeasurableSet (shell (E := E) a b) := by
  have h : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
  exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

theorem uniformOn_same_law_ae (v : ℝ≥0∞) (hv : v ≠ ∞)
    {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : uniformOn v S = uniformOn v T) : S =ᵐ[(volume : Measure E)] T := by
  have aux {P Q : Set E} (hp : MeasurableSet P) (hq : MeasurableSet Q)
      (heq : uniformOn v P = uniformOn v Q) : (volume : Measure E) (P \ Q) = 0 := by
    have h₀ := congrArg (fun m : Measure E => m (P \ Q)) heq
    rw [uniformOn, uniformOn, Measure.restrict_apply (hp.diff hq),
      Measure.restrict_apply (hp.diff hq), Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, inter_eq_left.mpr sdiff_subset] at h₀
    have hempty : (P \ Q) ∩ Q = ∅ := by ext x; simp
    rw [hempty, measure_empty, mul_zero] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (ENNReal.inv_ne_zero.mpr hv)
  exact ae_eq_set.mpr ⟨aux hS hT h, aux hT hS h.symm⟩

theorem global_capped_minimizer_to_sets_positive_hole (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (μ : Measure E) (hμ : CappedCentered v⁻¹ μ)
    (hmin : ∀ ν : Measure E, CappedCentered v⁻¹ ν → pairVariance μ ≤ pairVariance ν)
    (hshape : ∀ ν : Measure E, CappedCentered v⁻¹ ν →
      (∀ ξ : Measure E, CappedCentered v⁻¹ ξ → pairVariance ν ≤ pairVariance ξ) →
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ ν = uniformOn v (shell a b)) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  obtain ⟨a,b,ha,hab,hEq⟩ := hshape μ hμ hmin
  let S₀ : Set E := shell a b
  have hμS : μ = uniformOn v S₀ := hEq
  let : IsProbabilityMeasure μ := hμ.probability
  have hV : (volume : Measure E) S₀ = v := by
    have e := measure_univ (μ := μ)
    rw [hμS, uniformOn, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at e
    have e' := congrArg (fun u : ℝ≥0∞ => v * u) e
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hv hvt, one_mul, mul_one] using e'
  have hS₀ : SetCompetitor v S₀ := by
    refine ⟨shell_measurable a b, hV, ?_⟩
    rw [← hμS]
    exact (second_iff_pair_second μ).mp hμ.second
  have comp : ∀ S : Set E, SetCompetitor v S →
      ∃ z : E, ∃ ν : Measure E, CappedCentered v⁻¹ ν ∧
        ν = uniformOn v ((fun x : E => x - z) ⁻¹' S) ∧
          pairVariance ν = pairVariance (uniformOn v S) := by
    intro S h
    let σ := uniformOn v S
    let z := ∫ x : E, x ∂σ
    let : IsProbabilityMeasure σ := uniformOn_probability v S hv hvt h.2.1
    refine ⟨-z, σ.map (fun x : E => x + -z), ?_, uniformOn_translate v S (-z),
      variance_map_add σ (-z)⟩
    exact recenter_cap v⁻¹ σ (uniformOn_cap v S) ((second_iff_pair_second σ).mpr h.2.2)
  refine ⟨⟨a,b,ha,hab,hS₀,?_⟩, ?_⟩
  · intro S hS
    obtain ⟨z,ν,hν,_,hvar⟩ := comp S hS
    rw [← hμS, ← hvar]
    exact hmin ν hν
  · intro S hS hsmin
    obtain ⟨z,ν,hν,hνS,hvar⟩ := comp S hS
    have hνmin : ∀ ξ : Measure E, CappedCentered v⁻¹ ξ → pairVariance ν ≤ pairVariance ξ := by
      intro ξ hξ
      rw [hvar]
      exact (hsmin S₀ hS₀).trans (hμS ▸ hmin ξ hξ)
    obtain ⟨a',b',ha',hab',heq⟩ := hshape ν hν hνmin
    have hae : ((fun x : E => x-z) ⁻¹' S) =ᵐ[(volume : Measure E)] shell a' b' :=
      uniformOn_same_law_ae v hvt ((by fun_prop : Measurable (fun x : E => x-z)) hS.1)
        (shell_measurable a' b') (hνS.symm.trans heq)
    have hp : MeasurePreserving (fun x : E => x+z) volume volume :=
      measurePreserving_add_right volume z
    have he := hp.quasiMeasurePreserving.tendsto_ae.eventually hae
    refine ⟨-z,a',b',ha',hab',?_⟩
    filter_upwards [he] with x hx
    change (x + z - z ∈ S) = (x + z ∈ shell a' b') at hx
    change (x ∈ S) = (x - (-z) ∈ shell a' b')
    simpa only [add_sub_cancel_right, sub_neg_eq_add] using hx

end DistanceVarianceSet
#print axioms DistanceVarianceSet.global_capped_minimizer_to_sets_positive_hole


namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal
open MeasureTheory Set

theorem prescribed_volume_five_positive_hole_shell_from_capped_existence
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 5)
    (hex : ∃ μ : Measure E, VarianceCut.CenteredCappedLaw v⁻¹ μ ∧
      ∀ ν : Measure E, VarianceCut.CenteredCappedLaw v⁻¹ ν →
        VarianceCut.pairDistanceVariance μ ≤ VarianceCut.pairDistanceVariance ν) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  obtain ⟨μ, hμ, hmin⟩ := hex
  refine global_capped_minimizer_to_sets_positive_hole v hv hvt μ
    ⟨hμ.probability,hμ.cap,hμ.h₂,hμ.centered⟩ (fun ν hν => ?_) ?_
  · exact hmin ν ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
  · intro ν hν hνmin
    exact VarianceDFive.centered_minimizer_shell_dim_five_positive_hole hd
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)) (ENNReal.inv_ne_zero.mpr hvt)
      ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
      (fun ξ hξ => hνmin ξ ⟨hξ.probability,hξ.cap,hξ.h₂,hξ.centered⟩)

end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_five_positive_hole_shell_from_capped_existence


namespace DistanceVarianceSet
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 5) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  exact prescribed_volume_five_positive_hole_shell_from_capped_existence v hv hvt hd
    (VarianceCut.exists_centered_capped_minimizer (show 0 < Module.finrank ℝ E from by omega)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)) (ENNReal.inv_ne_zero.mpr hvt))

end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima




open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A positive-hole spherical shell cannot agree a.e. with a convex set. -/
theorem convex_not_ae_eq_positive_hole_shell {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : Set E} (hconv : Convex ℝ K) :
    ¬ (K =ᵐ[(volume : Measure E)] {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}) := by
  intro hAE
  let A : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  let U : Set E := {x : E | a < ‖x‖^2 ∧ ‖x‖^2 < b}
  have hUopen : IsOpen U :=
    (isOpen_Ioi.preimage (continuous_norm.pow 2)).inter
      (isOpen_Iio.preimage (continuous_norm.pow 2))
  have hclos : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null ?_ (hconv.addHaar_frontier volume), ?_⟩
    · exact fun x hx => ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hAB : closure K =ᵐ[(volume : Measure E)] A := hclos.trans hAE
  have hUc : U ⊆ closure K := by
    intro x hx
    by_contra hxc
    let T := U ∩ (closure K)ᶜ
    have hT : IsOpen T := hUopen.inter isClosed_closure.isOpen_compl
    have hzne : T.Nonempty := ⟨x, hx, hxc⟩
    have hsub : T ⊆ A \ closure K := fun _ hy => ⟨⟨hy.1.1.le,hy.1.2.le⟩,hy.2⟩
    exact (hT.measure_pos volume hzne).ne' (measure_mono_null hsub (ae_eq_set.mp hAB).2)
  obtain ⟨e,he⟩ := exists_norm_eq E (Real.sqrt_nonneg ((a+b)/2))
  have hesq : ‖e‖^2 = (a+b)/2 := by rw [he, Real.sq_sqrt (by linarith)]
  have heU : e ∈ U := ⟨by rw [hesq]; linarith, by rw [hesq]; linarith⟩
  have hnU : -e ∈ U := by simpa [U] using heU
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hUopen e heU
  let d := min (ε/2) (Real.sqrt a)
  have hd : 0 < d := lt_min (by positivity) (Real.sqrt_pos.mpr ha)
  let B : Set E := ball 0 d
  have hBclos : B ⊆ closure K := by
    intro z hz
    have hnorm : ‖z‖ < d := by simpa only [B,mem_ball,dist_zero_right] using hz
    have hε' : 2*‖z‖ < ε := by
      have hh := hnorm.trans_le (min_le_left (ε/2) (Real.sqrt a))
      linarith
    have hx : (2:ℝ) • z + e ∈ closure K := by
      apply hUc (hεU ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
      simpa using hε'
    have hzEq : (1/2:ℝ) • ((2:ℝ) • z + e) + (1/2:ℝ) • (-e) = z := by module
    rw [← hzEq]
    exact hconv.closure hx (hUc hnU) (by norm_num) (by norm_num) (by norm_num)
  have hBA : B ⊆ closure K \ A := by
    intro z hz
    refine ⟨hBclos hz, ?_⟩
    have hnorm : ‖z‖ < d := by simpa only [B,mem_ball,dist_zero_right] using hz
    have hh := hnorm.trans_le (min_le_right (ε/2) (Real.sqrt a))
    have hsq : ‖z‖^2 < a := by
      have h := pow_lt_pow_left₀ hh (norm_nonneg z) (by decide : (2:ℕ) ≠ 0)
      rwa [Real.sq_sqrt ha.le] at h
    exact fun hz => (not_le_of_gt hsq) hz.1
  exact (measure_ball_pos (volume : Measure E) 0 hd).ne'
    (measure_mono_null hBA (ae_eq_set.mp hAB).1)

end VarianceDFive
#print axioms VarianceDFive.convex_not_ae_eq_positive_hole_shell

namespace DistanceVarianceSet
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem five_optimizer_no_convex_representative
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 5) {S : Set E} (hS : SetCompetitor v S)
    (hmin : ∀ T : Set E, SetCompetitor v T →
      pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T))
    {K : Set E} (hK : Convex ℝ K) :
    ¬ (K =ᵐ[(volume : Measure E)] S) := by
  intro hKS
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨z,a,b,ha,hab,h⟩ :=
    (prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima v hv hvt hd).2 S hS hmin
  let K' : Set E := (fun x : E => x + z) ⁻¹' K
  have hK' : Convex ℝ K' := by
    intro x hx y hy p q hp hq hpq
    change (p • x + q • y) + z ∈ K
    have hx' : x + z ∈ K := hx
    have hy' : y + z ∈ K := hy
    have hh := hK hx' hy' hp hq hpq
    have heq : p • (x + z) + q • (y + z) = (p • x + q • y) + z := by
      simp only [smul_add]
      rw [add_add_add_comm, ← add_smul, hpq, one_smul]
    rwa [heq] at hh
  have hp : MeasurePreserving (fun x : E => x + z) volume volume :=
    measurePreserving_add_right volume z
  apply VarianceDFive.convex_not_ae_eq_positive_hole_shell ha hab hK'
  filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually (hKS.trans h)] with x hx
  change (x + z ∈ K) = (x + z - z ∈ shell a b) at hx
  change (x + z ∈ K) = (a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b)
  simpa only [add_sub_cancel_right, shell, mem_ofPred_eq] using hx
end DistanceVarianceSet
#print axioms DistanceVarianceSet.five_optimizer_no_convex_representative

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical
namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def pairEvariance (μ : Measure E) : ℝ≥0∞ :=
  evariance (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ)

theorem pairEvariance_eq (μ : Measure E) [IsProbabilityMeasure μ] :
    pairEvariance μ = if Integrable (fun p : E × E => ‖p.1 - p.2‖^2) (μ.prod μ)
      then ENNReal.ofReal (pairVariance μ) else ∞ := by
  classical
  have hM : AEStronglyMeasurable (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) := by fun_prop
  have hI := memLp_two_iff_integrable_sq hM
  unfold pairEvariance
  split_ifs with h
  · have hp := hI.mpr h
    rw [← hp.ofReal_variance_eq, variance_eq_sub hp]
    rfl
  · exact evariance_eq_top hM (fun q => h (hI.mp q))

theorem pairVariance_nonneg (μ : Measure E) [IsProbabilityMeasure μ]
    (h : Integrable (fun p : E × E => ‖p.1 - p.2‖^2) (μ.prod μ)) :
    0 ≤ pairVariance μ := by
  have hM : AEStronglyMeasurable (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) := by fun_prop
  have hEq := variance_eq_sub ((memLp_two_iff_integrable_sq hM).mpr h)
  rw [← show variance (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) = pairVariance μ from hEq]
  exact variance_nonneg _ _

theorem prescribed_volume_five_positive_hole_evariance_minimizer_and_all_optima
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) (hd : Module.finrank ℝ E = 5) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairEvariance (uniformOn v (shell (E := E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
        pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
      (∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨⟨a,b,ha,hab,hB,hmin⟩,hclass⟩ :=
    prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima (E:=E) v hv hvt hd
  let B := shell (E:=E) a b
  have probability (S : Set E) (hvol : (volume : Measure E) S = v) :
      IsProbabilityMeasure (uniformOn v S) := uniformOn_probability v S hv hvt hvol
  let _ := probability B hB.2.1
  have hbeq : pairEvariance (uniformOn v B) = ENNReal.ofReal (pairVariance (uniformOn v B)) := by
    rw [pairEvariance_eq, if_pos hB.2.2]
  refine ⟨⟨a,b,ha,hab,hB,?_⟩, ?_⟩
  · intro S hS hvol
    let _ := probability S hvol
    rw [show shell a b = B from rfl, hbeq, pairEvariance_eq]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (hmin S ⟨hS,hvol,h⟩)
    · exact le_top
  · intro S hS hvol hopt
    let _ := probability S hvol
    have hfin : Integrable (fun p : E × E => ‖p.1 - p.2‖^2)
        ((uniformOn v S).prod (uniformOn v S)) := by
      by_contra hn
      have hh := hopt B hB.1 hB.2.1
      rw [hbeq, pairEvariance_eq, if_neg hn] at hh
      exact ENNReal.ofReal_ne_top (top_unique hh)
    have hSC : SetCompetitor v S := ⟨hS,hvol,hfin⟩
    have hopt' : ∀ T : Set E, SetCompetitor v T →
        pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T) := by
      intro T hT
      let _ := probability T hT.2.1
      have hh := hopt T hT.1 hT.2.1
      rw [pairEvariance_eq, pairEvariance_eq, if_pos hfin, if_pos hT.2.2] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (pairVariance_nonneg _ hT.2.2)).mp hh
    exact ⟨hclass S hSC hopt', fun _ hK =>
      five_optimizer_no_convex_representative v hv hvt hd hSC hopt' hK⟩
end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_five_positive_hole_evariance_minimizer_and_all_optima




namespace VarianceDFour

private noncomputable def piL : ℝ := 314159/100000
private noncomputable def piU : ℝ := 314160/100000
private noncomputable def meanL : ℝ := 16384/(4725*piU)
private noncomputable def meanU : ℝ := 16384/(4725*piL)
private noncomputable def slopeL : ℝ := (9/4)*meanL-8/5
private noncomputable def slopeU : ℝ := (9/4)*meanU-8/5
private noncomputable def beta : ℝ := 879/1000
private noncomputable def sphereCL : ℝ := 225*piL^2/2048-1

theorem rational_certificate :
    0 < meanL ∧ 0 < slopeL ∧ 0 < beta ∧ 0 < sphereCL ∧
    0 < 2/slopeU-2*meanU ∧
    638/10000 < (2/slopeU-2*meanU)/slopeU ∧
    1073/10000 < slopeL-(45/64)*meanU ∧
    slopeU-46/10000 < beta ∧
    0 < 2/beta-meanU ∧
    1157/10000 < sphereCL*(2/beta-meanU)^2 ∧
    4/3-meanL^2 < 1151/10000 := by
  norm_num [piL, piU, meanL, meanU, slopeL, slopeU, beta, sphereCL]

theorem high_mean_excludes_optimum {m M v : ℝ}
    (hml : meanL ≤ m) (hmu : m ≤ meanU)
    (hM : 2/beta-m < M)
    (hVar : sphereCL*M^2 ≤ v) :
    4/3-m^2 < v := by
  obtain ⟨hm0,_,_,hC,_,_,_,_,hT,hSphere,hBall⟩ := rational_certificate
  have hMM : 2/beta-meanU < M := by linarith
  have hsM := pow_lt_pow_left₀ hMM hT.le (by decide : (2:ℕ) ≠ 0)
  have hsm := pow_le_pow_left₀ hm0.le hml 2
  have hSC := mul_lt_mul_of_pos_left hsM hC
  linarith

theorem outside_removed_mass_gap {δ : ℝ} (hδ : 638/10000 < δ) :
    (46/10000)*δ < (65/10000)*(δ-169/10000) := by
  linarith

end VarianceDFour
#print axioms VarianceDFour.rational_certificate
#print axioms VarianceDFour.high_mean_excludes_optimum


open MeasureTheory Set
namespace VarianceDFour
open VarianceCut VarianceKernelAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A rotationally invariant unit-sphere probability law dominates the mean
distance of all probability laws with the same second moment about the origin.
No formula for that spherical law's mean is assumed. -/
theorem spherical_mean_dominates_unit_second_moment
    (hd : 4 ≤ Module.finrank ℝ E) (μ σ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hμ₁ : Integrable (fun x : E => ‖x‖) μ)
    (hμ₂ : Integrable (fun x : E => ‖x‖^2) μ)
    (hμq : (∫ x : E, ‖x‖^2 ∂μ) = 1)
    (hσ : ∀ L : E ≃ₗᵢ[ℝ] E, σ.map L = σ)
    (hsph : ∀ᵐ x ∂σ, ‖x‖ = 1) :
    innerSpaceMean μ μ ≤ innerSpaceMean σ σ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ)
    (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨e,he⟩ := exists_norm_eq E (by norm_num : 0 ≤ (1:ℝ))
  have hσ₁ : Integrable (fun x : E => ‖x‖) σ :=
    (integrable_const (1:ℝ)).congr (hsph.mono fun _ hx => hx.symm)
  let ψ (s : ℝ) := distancePotential σ (Real.sqrt s • e)
  have hψ : Continuous ψ := (potential_lipschitz σ hσ₁).continuous.comp (by fun_prop)
  have hψc : ConcaveOn ℝ (Ici 0) ψ :=
    (VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius
      (μ := σ) hσ₁ hd hσ e he).concaveOn
  have hp : ∀ x : E, ψ (‖x‖^2) = distancePotential σ x := by
    intro x
    apply potential_eq_of_norm_eq σ hσ
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hpi : Integrable (ψ ∘ fun x : E => ‖x‖^2) μ :=
    (integrable_distancePotential μ σ hμ₁ hσ₁).congr
      (Filter.Eventually.of_forall (fun x => (hp x).symm))
  have hJ := hψc.le_map_integral hψ.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun x : E => show ‖x‖^2 ∈ Ici (0:ℝ) from sq_nonneg ‖x‖))
    hμ₂ hpi
  simp_rw [hp] at hJ
  rw [hμq] at hJ
  have hσc : (∫ x, distancePotential σ x ∂σ) = ψ 1 := by
    calc
      _ = ∫ _ : E, ψ 1 ∂σ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hsph] with x hx
        rw [← hp x, hx, one_pow]
      _ = _ := by simp
  have hh := distance_mean_deficit μ σ hμ₁ hσ₁
  linarith

end VarianceDFour
#print axioms VarianceDFour.spherical_mean_dominates_unit_second_moment


open MeasureTheory Set Filter
open scoped Laplacian Topology ENNReal
namespace VarianceDFour
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage VarianceLocalConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A uniform small-regularization bilaplacian estimate on the unit ball
gives a precise squared-radius concavity correction in dimension four. -/
theorem quantitative_potential_concavity_of_bilaplacian
    (hd : Module.finrank ℝ E = 4) (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : E => ‖x‖) μ)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ)
    (e : E) (he : ‖e‖ = 1) (K : ℝ)
    (hΔ : ∀ᶠ n : ℕ in atTop, ∀ x : E, ‖x‖ ≤ 1 →
      (Δ (Δ (kernelAverage μ (radialPower (1/((n:ℝ)+1)) (1/2))))) x ≤ -K) :
    ConcaveOn ℝ (Icc 0 1)
      (fun s => kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
        + (K/192)*s^2) := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let P (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let F (n : ℕ) (s : ℝ) := kernelAverage μ (radialPower (ε n) (1/2)) (Real.sqrt s • e)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hlim (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (P s)) := by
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
  have hconc : ∀ᶠ n in atTop, ConcaveOn ℝ (Icc 0 1)
      (fun s => F n s + (K/192)*s^2) := by
    filter_upwards [hΔ] with n hn
    let U := kernelAverage μ (radialPower (ε n) (1/2))
    let V := Δ U
    have hU : ContDiff ℝ 2 U :=
      (laplacian_radialPower_average μ (ε n) (1/2) (hε n) le_rfl
        (regularized_norm_translate_integrable μ _ (hε n) hm)).1
    have hV' : V = kernelAverage μ
      ((3:ℝ) • radialPower (ε n) (-1/2) + ε n • radialPower (ε n) (-3/2)) := by
      unfold V U
      rw [(laplacian_radialPower_average μ (ε n) (1/2) (hε n) le_rfl
        (regularized_norm_translate_integrable μ _ (hε n) hm)).2,
        laplacian_regularized_norm _ (hε n), hd]
      norm_num
    have hV : ContDiff ℝ 2 V := by
      rw [hV']
      exact (smul_pair_laplacian_average μ (ε n) (-1/2) (-3/2) 3 (ε n)
        (hε n) (by norm_num) (by norm_num)).1
    have hnorm (x : E) : ‖x‖ = ‖‖x‖ • e‖ := by simp [norm_smul, he]
    have hUr (x : E) : U x = U (‖x‖ • e) := by
      apply kernelAverage_radial μ _ (radialPower_smooth _ _ (hε n)).continuous
        (by intro x y h; simp only [radialPower,h]) hμ (hnorm x)
    have hVr (x : E) : V x = V (‖x‖ • e) := by
      rw [hV']
      apply kernelAverage_radial μ _ _
        (by intro x y h; simp only [Pi.add_apply, Pi.smul_apply,radialPower,h]) hμ (hnorm x)
      exact (((radialPower_smooth _ _ (hε n)).const_smul (3:ℝ)).add
        ((radialPower_smooth _ _ (hε n)).const_smul (ε n))).continuous
    let f (r : ℝ) := U (r • e)
    let g (r : ℝ) := V (r • e)
    apply concave_with_quadratic_correction (d := 4) (by norm_num) f g
      (hU.comp (contDiff_id.smul contDiff_const)) (hV.comp (contDiff_id.smul contDiff_const))
    · intro r hr _
      have h := laplacian_radial_restriction U hU e he hUr r hr
      rw [hd] at h
      simpa only [Nat.cast_ofNat] using h
    · intro r hr hrT
      have h := laplacian_radial_restriction V hV e he hVr r hr
      rw [hd] at h
      simp only [Nat.cast_ofNat] at h
      change (Δ V) (r • e) = _ at h
      rw [← h]
      have hnormr : ‖r • e‖ ≤ 1 := by
        simpa [norm_smul, he, abs_of_pos hr] using hrT.le
      change (Δ (Δ U)) (r • e) ≤ -8*(4:ℝ)*(4+2)*(K/192)
      have hb : -8*(4:ℝ)*(4+2)*(K/192) = -K := by ring
      rw [hb]
      exact hn _ hnormr
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hh (w : ℝ) : Tendsto (fun n => F n w + (K/192)*w^2) atTop
      (𝓝 (P w + (K/192)*w^2)) := (hlim w).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (((hh x).const_smul a).add ((hh y).const_smul b))
    (hh z) (hconc.mono fun n hn => hn.2 hx hy ha hb hab)

end VarianceDFour
#print axioms VarianceDFour.quantitative_potential_concavity_of_bilaplacian


namespace VarianceDFour
open Set

theorem inward_corrected_secant {P : ℝ → ℝ} {c s : ℝ}
    (hCorr : ConcaveOn ℝ (Icc 0 1) (fun t => P t + c*t^2))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    P 1 - P s ≤ (1-s)*(P 1-P 0-c*s) := by
  have h := hCorr.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) (sub_nonneg.mpr hs1) hs0
    (sub_add_cancel (1:ℝ) s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow, add_zero] at h
  nlinarith

theorem outward_corrected_secant {P : ℝ → ℝ} {c t : ℝ}
    (hP : ConcaveOn ℝ (Ici 0) P)
    (hCorr : ConcaveOn ℝ (Icc 0 1) (fun r => P r + c*r^2))
    (ht : 1 ≤ t) :
    P t - P 1 ≤ (t-1)*(P 1-P 0-c/2) := by
  have hpos : 0 < t-1/2 := by linarith
  let a := (t-1)/(t-1/2)
  let b := (1/2)/(t-1/2)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) hpos.le
  have hb : 0 ≤ b := div_nonneg (by norm_num) hpos.le
  have hne : t-1/2 ≠ 0 := hpos.ne'
  have hab : a+b=1 := by
    unfold a b
    rw [← add_div]
    apply (div_eq_iff hne).2
    ring
  have hp := hP.2 (show (1/2:ℝ) ∈ Ici 0 by norm_num)
    (show t ∈ Ici 0 by exact zero_le_one.trans ht) ha hb hab
  have harg : a*(1/2)+b*t=1 := by
    unfold a b
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hne).2
    ring
  simp only [smul_eq_mul, harg] at hp
  have hp' := mul_le_mul_of_nonneg_right hp hpos.le
  have hp'' : (t-1)*P (1/2)+(1/2)*P t ≤ (t-1/2)*P 1 := by
    have eqa : (a*P (1/2))*(t-1/2) = (t-1)*P (1/2) := by
      unfold a
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hne]
    have eqb : (b*P t)*(t-1/2) = (1/2)*P t := by unfold b; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hne]
    rw [add_mul,eqa,eqb] at hp'
    linarith
  have hmid := inward_corrected_secant hCorr (s:=1/2) (by norm_num) (by norm_num)
  have hmid' := mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr ht)
  nlinarith

end VarianceDFour
#print axioms VarianceDFour.outward_corrected_secant

namespace VarianceDFour

theorem comparison_excludes_strictly_larger_second_moment {m M A δ v : ℝ}
    (hml : meanL ≤ m) (hmu : m ≤ meanU) (hAl : slopeL ≤ A) (hAu : A ≤ slopeU)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hEq : v = 4/3-m^2 + (2*δ-(M-m)*(M+m)))
    (hSphere : sphereCL*M^2 ≤ v)
    (hBase : M-m < A*δ)
    (hRefined : 638/10000 < δ → M-m < beta*δ) :
    4/3-m^2 < v := by
  obtain ⟨hm0,hAl0,hb0,_,hPos,hδ0,_,_,_,_,_⟩ := rational_certificate
  have ha : 0 < A := hAl0.trans_le hAl
  have hAu0 := ha.trans_le hAu
  have hsum : 0 < M+m := add_pos_of_nonneg_of_pos hM (hm0.trans_le hml)
  by_cases hM0 : M+m ≤ 2/A
  · have h1 := mul_lt_mul_of_pos_right hBase hsum
    have h2 := mul_le_mul_of_nonneg_left hM0 (mul_pos ha hδ).le
    have h3 : (A*δ)*(2/A) = 2*δ := by field_simp [ha.ne']
    linarith [h1.trans_le (h2.trans_eq h3)]
  · have hgap : 2/slopeU-2*meanU < M-m := by
      have hrecip := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ha hAu
      linarith [lt_of_not_ge hM0]
    have hδlarge : 638/10000 < δ := by
      have hAU := mul_le_mul_of_nonneg_right hAu hδ.le
      have hlt := hgap.trans (hBase.trans_le hAU)
      have hdiv := (div_lt_iff₀ hAu0).2 (by simpa only [mul_comm slopeU δ] using hlt)
      exact hδ0.trans hdiv
    by_cases hM1 : M+m ≤ 2/beta
    · have h1 := mul_lt_mul_of_pos_right (hRefined hδlarge) hsum
      have h2 := mul_le_mul_of_nonneg_left hM1 (mul_pos hb0 hδ).le
      have h3 : (beta*δ)*(2/beta) = 2*δ := by field_simp [hb0.ne']
      linarith [h1.trans_le (h2.trans_eq h3)]
    · exact high_mean_excludes_optimum hml hmu (by linarith [lt_of_not_ge hM1]) hSphere

end VarianceDFour
#print axioms VarianceDFour.comparison_excludes_strictly_larger_second_moment


open MeasureTheory Set Metric Filter intervalIntegral
open scoped ENNReal Topology
open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour

abbrev Transverse := WithLp 2 (ℂ × ℝ)
abbrev Space := WithLp 2 (Transverse × ℝ)
abbrev toSpace := @WithLp.toLp 2 (Transverse × ℝ)

theorem slice_mem_unit_ball (z : Transverse) (t : ℝ) :
    toSpace (z,t) ∈ ball (0:Space) 1 ↔
      t ∈ Ioo (-1:ℝ) 1 ∧ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) := by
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

/-- Slicing the open Euclidean four-ball at real height t produces the open
three-ball of radius sqrt(1-t²). The formula includes the exact volume
preserving product normalization. -/
theorem volume_integral_unit_ball_slices (f : Space → ℝ) (hf : Continuous f) :
    (∫ p in ball (0:Space) 1, f p) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)) := by
  let g := toSpace
  let B := g ⁻¹' ball (0:Space) 1
  let K := closedBall (0:Transverse) 1 ×ˢ Icc (-1:ℝ) 1
  have hgp : MeasurePreserving g (volume : Measure (Transverse×ℝ)) (volume : Measure Space) :=
    WithLp.volume_preserving_toLp Transverse ℝ
  have hB : MeasurableSet B := hgp.measurable isOpen_ball.measurableSet
  have hF : Continuous (fun p : Transverse×ℝ => f (g p)) := hf.comp (WithLp.prod_continuous_toLp 2 Transverse ℝ)
  have hBK : B ⊆ K := by
    intro p hp
    obtain ⟨ht,hz⟩ := (slice_mem_unit_ball p.1 p.2).mp hp
    have hz' : ‖p.1‖^2 < 1-p.2^2 :=
      (Real.lt_sqrt (norm_nonneg _)).mp (by simpa only [mem_ball, dist_zero_right] using hz)
    have hz'' : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz'', ⟨ht.1.le,ht.2.le⟩⟩
  have hI : Integrable (B.indicator (fun p => f (g p))) (volume : Measure (Transverse×ℝ)) :=
    (integrable_indicator_iff hB).mpr
      ((hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set hBK)
  have hIP : Integrable (B.indicator (fun p => f (g p))) ((volume : Measure Transverse).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, ← hgp.map_eq,
    integral_map hgp.measurable.aemeasurable (hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)]
  have hEq : (∫ p : Transverse×ℝ, (ball (0:Space) 1).indicator f (g p)) =
      ∫ p : Transverse×ℝ, B.indicator (fun p => f (g p)) p := by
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
    have hiff : (z,t) ∈ B ↔ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) :=
      (slice_mem_unit_ball z t).trans (by simp [ht])
    change B.indicator (fun p => f (g p)) (z,t) =
      (ball (0:Transverse) (Real.sqrt (1-t^2))).indicator (fun z => f (toSpace (z,t))) z
    by_cases hz : z ∈ ball (0:Transverse) (Real.sqrt (1-t^2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  · rw [indicator_of_notMem ht]
    have hZ (z : Transverse) : (z,t) ∉ B := fun hp => ht ((slice_mem_unit_ball z t).mp hp).1
    simp only [indicator_of_notMem (hZ _), integral_zero]

end VarianceDFour
#print axioms VarianceDFour.volume_integral_unit_ball_slices

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFour

theorem finrank_transverse : Module.finrank ℝ Transverse = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]

theorem finrank_space : Module.finrank ℝ Space = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (Transverse×ℝ)).finrank_eq, Module.finrank_prod,
    finrank_transverse, Module.finrank_self]

theorem volume_transverse_ball (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Transverse) (ball 0 r) = ENNReal.ofReal (4*Real.pi/3*r^3) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) finrank_transverse,
    finrank_transverse, ← ENNReal.ofReal_pow hr]
  norm_num [Nat.doubleFactorial]
  rw [← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  ring

theorem volume_four_ball (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Space) (ball 0 r) = ENNReal.ofReal (Real.pi^2/2*r^4) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) finrank_space,
    finrank_space, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  norm_num
  ring

noncomputable def normalizedBallFour : Measure Space :=
  (ENNReal.ofReal (Real.pi^2/2))⁻¹ • volume.restrict (ball (0:Space) 1)

theorem volume_four_ball_unit : (volume : Measure Space) (ball 0 1) =
    ENNReal.ofReal (Real.pi^2/2) := by
  simpa using volume_four_ball 1 zero_le_one
theorem vertical_integral_normalized_ball_four (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p : Space, f p.snd ∂normalizedBallFour) =
      (8/(3*Real.pi):ℝ) * (∫ t in (-1:ℝ)..1, (1-t^2)^(3/2:ℝ)*f t) := by
  rw [normalizedBallFour, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices (fun p : Space => f p.snd) (hf.comp (WithLp.continuous_snd 2 Transverse ℝ))]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)).snd) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, (4*Real.pi/3)*((1-t^2)^(3/2:ℝ)*f t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hb : 0 ≤ 1-t^2 := by
      have ht' : |t| < 1 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    change (∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f t) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_transverse_ball _ (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.pi/3*(Real.sqrt (1-t^2))^3),
      show (Real.sqrt (1-t^2))^3 = (1-t^2)^(3/2:ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hb]
        norm_num]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem normalized_ball_four_probability : IsProbabilityMeasure normalizedBallFour := by
  constructor
  rw [normalizedBallFour, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_four_ball_unit]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem normalized_ball_four_ae_unit :
    ∀ᵐ p ∂normalizedBallFour, p ∈ ball (0:Space) 1 := by
  rw [normalizedBallFour, ← Measure.restrict_smul]
  exact ae_restrict_mem isOpen_ball.measurableSet

theorem normalized_ball_four_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    normalizedBallFour.map L = normalizedBallFour := by
  let B : Set Space := ball 0 1
  let ω := (ENNReal.ofReal (Real.pi^2/2))⁻¹ • (volume : Measure Space)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hν : normalizedBallFour = ω.restrict B := by
    simp [normalizedBallFour, ω, B]
  rw [hν]
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isOpen_ball.measurableSet)]
  congr 1
  ext z
  simp [B, mem_ball, dist_zero_right]


end VarianceDFour
#print axioms VarianceDFour.vertical_integral_normalized_ball_four

namespace VarianceDFour
theorem weighted_radial_four_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Space in ball 0 R, f ‖z‖) =
      (2*Real.pi^2) * ∫ u : ℝ in (0:ℝ)..R, u^3*f u := by
  have hv : (volume : Measure Space).real (ball 0 1) = Real.pi^2/2 := by
    rw [measureReal_def, volume_four_ball_unit, ENNReal.toReal_ofReal (by positivity)]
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
  have hI : (∫ u : ℝ in Ioi 0, u^3 * F u) = (∫ u : ℝ in (0:ℝ)..R, u^3*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^3*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^3*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^3*F u = (Iio R).indicator (fun u => u^3*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring


theorem radial_integral_normalized_ball_four (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖ ∂normalizedBallFour) = 4 * (∫ u in (0:ℝ)..1, u^3*f u) := by
  rw [normalizedBallFour, MeasureTheory.integral_smul_measure, weighted_radial_four_ball_integral _ zero_le_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem radial_moment_normalized_ball_four (n : ℕ) :
    (∫ z : Space, ‖z‖^n ∂normalizedBallFour) = 4 / ((n:ℝ)+4) := by
  rw [radial_integral_normalized_ball_four (fun u : ℝ => u^n)]
  simp_rw [← pow_add]
  rw [integral_pow]
  norm_num
  congr 1
  ring


end VarianceDFour


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem integral_polar_volume (f : E → ℝ) :
    (∫ x, f x ∂(volume : Measure E)) =
      ∫ q : sphere (0:E) 1 × Ioi (0:ℝ), f (q.2.1 • q.1.1)
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  let F : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun q => f (q.2.1 • q.1.1)
  calc
    _ = ∫ x : ({(0:E)}ᶜ : Set E), f x.1 ∂((volume : Measure E).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by
      have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) F
      have he (x : ({(0:E)}ᶜ : Set E)) : F (homeomorphUnitSphereProd E x) = f x.1 := by
        unfold F
        rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
      simpa only [he] using h

theorem integral_ball_homogeneous_eq_polar_product (f : E → ℝ) (k : ℕ)
    (hf : ∀ (r : ℝ), 0 ≤ r → ∀ x : E, f (r • x) = r^k * f x) :
    (∫ x : E in ball 0 1, f x) =
      (∫ θ : sphere (0:E) 1, f θ.1 ∂(volume : Measure E).toSphere) *
      ∫ r : Ioi (0:ℝ), (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator (fun r : Ioi (0:ℝ) => r.1^k) r
        ∂Measure.volumeIoiPow (Module.finrank ℝ E-1) := by
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, integral_polar_volume]
  rw [← MeasureTheory.integral_prod_mul]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  have hr : 0 < q.2.1 := q.2.2
  have hm : q.2.1 • q.1.1 ∈ ball (0:E) 1 ↔ q.2 ∈ Iio ⟨1,mem_Ioi.mpr one_pos⟩ := by
    change q.2.1 • q.1.1 ∈ ball (0:E) 1 ↔ q.2.1 < 1
    simp [mem_ball, dist_zero_right, norm_smul, abs_of_pos hr, hθ]
  change (ball (0:E) 1).indicator f (q.2.1 • q.1.1) =
    f q.1.1 * (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator (fun r : Ioi (0:ℝ) => r.1^k) q.2
  by_cases h : q.2 ∈ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))
  · rw [indicator_of_mem h, indicator_of_mem (hm.mpr h), hf _ hr.le, mul_comm]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mp h), mul_zero]

end VarianceDFour
#print axioms VarianceDFour.integral_ball_homogeneous_eq_polar_product

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem lintegral_polar_volume (f : E → ℝ≥0∞) :
    (∫⁻ x, f x ∂(volume : Measure E)) =
      ∫⁻ q : sphere (0:E) 1 × Ioi (0:ℝ), f (q.2.1 • q.1.1)
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  let F : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ≥0∞ := fun q => f (q.2.1 • q.1.1)
  calc
    _ = ∫⁻ x : ({(0:E)}ᶜ : Set E), f x.1 ∂((volume : Measure E).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by
      have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) F
      have he (x : ({(0:E)}ᶜ : Set E)) : F (homeomorphUnitSphereProd E x) = f x.1 := by
        unfold F
        rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
      simpa only [he] using h

end VarianceDFour

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDFour

theorem radial_polar_four_integral (k : ℕ) :
    (∫ r : Ioi (0:ℝ), (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator (fun r : Ioi (0:ℝ) => r.1^k) r
        ∂Measure.volumeIoiPow 3) = 1 / ((k:ℝ)+4) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · have he (r : Ioi (0:ℝ)) :
        Real.toNNReal (r.1^3) • (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator
          (fun u : Ioi (0:ℝ) => u.1^k) r =
          (Iio (1:ℝ)).indicator (fun u => u^(3+k)) r.1 := by
      have hr : 0 ≤ r.1 := r.2.out.le
      have hi : r ∈ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ)) ↔ r.1 ∈ Iio (1:ℝ) := Iff.rfl
      by_cases h : r ∈ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))
      · rw [indicator_of_mem h, indicator_of_mem (hi.mp h), NNReal.smul_def,
          Real.coe_toNNReal _ (pow_nonneg hr _), smul_eq_mul, pow_add]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hi.mpr h), smul_zero]
    simp_rw [he]
    rw [integral_subtype_comap measurableSet_Ioi,
      MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
      restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [integral_pow]
    norm_num [add_comm k 3]
    ring
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end VarianceDFour

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

theorem scalar_sphere_mean_integral :
    (∫ t in (-1:ℝ)..1, Real.sqrt (2-2*t) * Real.sqrt (1-t^2)) = 32/15 := by
  let f (u : ℝ) := Real.sqrt 2 * (2*u^(1/2:ℝ)-u^(3/2:ℝ))
  have hc : (∫ t in (-1:ℝ)..1, Real.sqrt (2-2*t) * Real.sqrt (1-t^2)) =
      ∫ t in (-1:ℝ)..1, f (t+1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have h₀ : 0 ≤ 1-t := by linarith [ht.2]
    have h₁ : 0 ≤ t+1 := by linarith [ht.1]
    have hsq : 1-t^2 = (1-t)*(t+1) := by ring
    change Real.sqrt (2-2*t) * Real.sqrt (1-t^2) = f (t+1)
    rw [show 2-2*t = 2*(1-t) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      hsq, Real.sqrt_mul h₀]
    unfold f
    rw [show (t+1)^(3/2:ℝ) = (t+1) * (t+1)^(1/2:ℝ) by
      rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add' h₁ (by norm_num), Real.rpow_one],
      ← Real.sqrt_eq_rpow]
    calc
      _ = Real.sqrt 2 * (Real.sqrt (1-t))^2 * Real.sqrt (t+1) := by ring
      _ = _ := by rw [Real.sq_sqrt h₀]; ring
  rw [hc, intervalIntegral.integral_comp_add_right]
  norm_num only [neg_add_cancel, show (1:ℝ)+1=2 by norm_num]
  unfold f
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2)).intervalIntegrable 0 2 |>.const_mul 2)
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).intervalIntegrable 0 2),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 3/2))]
  rw [show (1/2:ℝ)+1 = 1+1/2 by ring, show (3/2:ℝ)+1 = 2+1/2 by ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_one, Real.rpow_two, ← Real.sqrt_eq_rpow]
  norm_num [Real.zero_rpow (by norm_num : (1:ℝ)+1/2 ≠ 0),
    Real.zero_rpow (by norm_num : (2:ℝ)+1/2 ≠ 0)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end VarianceDFour
#print axioms VarianceDFour.scalar_sphere_mean_integral

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

noncomputable def heightWeight (t : ℝ) : ℝ := (1-t^2)^(3/2:ℝ)
noncomputable def heightPrimitive (t : ℝ) : ℝ := (1-t^2)^(5/2:ℝ)
noncomputable def heightCumulative (t : ℝ) : ℝ := ∫ u in (-1:ℝ)..t, heightWeight u

theorem heightWeight_continuous : Continuous heightWeight := by
  unfold heightWeight
  exact (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)

theorem heightPrimitive_deriv (t : ℝ) :
    HasDerivAt heightPrimitive (-5*(t*heightWeight t)) t := by
  have hh := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)
  have he := (Real.hasDerivAt_rpow_const (x:=1-t^2) (p:=5/2) (Or.inr (by norm_num))).comp t hh
  have he' : HasDerivAt heightPrimitive
      ((5/2) * (1-t^2)^((5/2:ℝ)-1) * (0-(2:ℕ)*(id t)^(2-1)*1)) t := he
  convert he' using 1
  simp only [heightWeight, id_eq, Nat.cast_ofNat]
  norm_num
  ring

theorem heightCumulative_deriv (t : ℝ) :
    HasDerivAt heightCumulative (heightWeight t) t :=
  intervalIntegral.integral_hasDerivAt_right (heightWeight_continuous.intervalIntegrable _ _)
    heightWeight_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    heightWeight_continuous.continuousAt

theorem heightPrimitive_left : heightPrimitive (-1) = 0 := by
  norm_num [heightPrimitive, Real.zero_rpow (show (5/2:ℝ) ≠ 0 by norm_num)]

theorem heightPrimitive_right : heightPrimitive 1 = 0 := by
  norm_num [heightPrimitive, Real.zero_rpow (show (5/2:ℝ) ≠ 0 by norm_num)]

theorem integral_height_times_coordinate (a b : ℝ) :
    (∫ u in a..b, u*heightWeight u) = (heightPrimitive a-heightPrimitive b)/5 := by
  have hc : Continuous (fun x : ℝ => x*heightWeight x) := continuous_id.mul heightWeight_continuous
  have hD (t : ℝ) : HasDerivAt (fun x => heightPrimitive x / (-5)) (t*heightWeight t) t := by
    have he : (-5*(t*heightWeight t))/(-5) = t*heightWeight t := by ring
    rw [← he]
    exact (heightPrimitive_deriv t).div_const (-5)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hc.intervalIntegrable a b)]
  ring

theorem scalar_height_absolute_difference_profile {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    (∫ u in (-1:ℝ)..1, heightWeight u * |t-u|) =
      t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t := by
  have hf : Continuous (fun u : ℝ => heightWeight u * |t-u|) :=
    heightWeight_continuous.mul ((show Continuous (fun u : ℝ => t-u) by fun_prop).abs)
  have h₁ : (∫ u in (-1:ℝ)..t, heightWeight u*|t-u|) =
      ∫ u in (-1:ℝ)..t, t*heightWeight u-u*heightWeight u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    change heightWeight u*|t-u| = t*heightWeight u-u*heightWeight u
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    ring
  have h₂ : (∫ u in t..(1:ℝ), heightWeight u*|t-u|) =
      ∫ u in t..(1:ℝ), u*heightWeight u-t*heightWeight u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.2] at hu
    change heightWeight u*|t-u| = u*heightWeight u-t*heightWeight u
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    ring
  have hg : Continuous (fun x : ℝ => x*heightWeight x) := continuous_id.mul heightWeight_continuous
  have htw := heightWeight_continuous.const_mul t
  have hW := intervalIntegral.integral_add_adjacent_intervals
    (heightWeight_continuous.intervalIntegrable (μ := volume) (-1) t) (heightWeight_continuous.intervalIntegrable (μ := volume) t 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-1) t) (hf.intervalIntegrable t 1), h₁, h₂,
    intervalIntegral.integral_sub (htw.intervalIntegrable (-1) t) (hg.intervalIntegrable (-1) t),
    intervalIntegral.integral_sub (hg.intervalIntegrable t 1) (htw.intervalIntegrable t 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_height_times_coordinate, integral_height_times_coordinate,
    heightPrimitive_left, heightPrimitive_right]
  unfold heightCumulative
  rw [← hW]
  ring

end VarianceDFour

open MeasureTheory Set Metric
open scoped ENNReal Pointwise
namespace VarianceDFour

noncomputable def sphereVolumeFour : ℝ≥0∞ := (volume : Measure Space).toSphere univ

noncomputable def normalizedSphereFour : Measure Space :=
  (sphereVolumeFour⁻¹ • (volume : Measure Space).toSphere).map Subtype.val

theorem sphere_volume_four : sphereVolumeFour = ENNReal.ofReal (2*Real.pi^2) := by
  rw [sphereVolumeFour, Measure.toSphere_apply_univ, finrank_space, volume_four_ball_unit]
  rw [← ENNReal.ofReal_natCast 4, ← ENNReal.ofReal_mul (Nat.cast_nonneg 4)]
  congr 1
  norm_num
  ring

theorem normalized_sphere_four_probability : IsProbabilityMeasure normalizedSphereFour := by
  constructor
  rw [normalizedSphereFour, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, smul_eq_mul, ← sphereVolumeFour, sphere_volume_four]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem normalized_sphere_four_ae_unit : ∀ᵐ z ∂normalizedSphereFour, ‖z‖ = 1 := by
  rw [normalizedSphereFour, ae_map_iff measurable_subtype_coe.aemeasurable]
  · exact Filter.Eventually.of_forall (fun θ => mem_sphere_zero_iff_norm.mp θ.2)
  · exact measurableSet_eq_fun continuous_norm.measurable measurable_const

theorem normalized_sphere_four_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    normalizedSphereFour.map L = normalizedSphereFour := by
  let V : Measure Space := volume
  have hL := L.continuous.measurable
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, normalizedSphereFour,
    Measure.map_apply measurable_subtype_coe (hL hU),
    Measure.map_apply measurable_subtype_coe hU,
    Measure.smul_apply, Measure.smul_apply,
    Measure.toSphere_apply' _ (measurable_subtype_coe (hL hU)),
    Measure.toSphere_apply' _ (measurable_subtype_coe hU)]
  congr 2
  have hset : Ioo (0:ℝ) 1 • (Subtype.val '' (Subtype.val ⁻¹' (L ⁻¹' U) :
      Set (sphere (0:Space) 1))) =
      L ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' (Subtype.val ⁻¹' U :
        Set (sphere (0:Space) 1)))) := by
    ext x
    constructor
    · rintro ⟨r,hr,y,⟨θ,hθ,rfl⟩,rfl⟩
      let θ' : sphere (0:Space) 1 := ⟨L θ.1, by
        simp [L.norm_map, mem_sphere_zero_iff_norm.mp θ.2]⟩
      refine ⟨r,hr,L θ.1,⟨θ',hθ,rfl⟩,?_⟩
      exact (L.map_smul r θ.1).symm
    · rintro ⟨r,hr,y,⟨θ,hθ,rfl⟩,hx⟩
      let θ' : sphere (0:Space) 1 := ⟨L.symm θ.1, by
        simp [L.symm.norm_map, mem_sphere_zero_iff_norm.mp θ.2]⟩
      refine ⟨r,hr,L.symm θ.1,⟨θ',?_,rfl⟩,?_⟩
      · change L (L.symm θ.1) ∈ U
        simpa using hθ
      · apply L.injective
        rw [L.map_smul, L.apply_symm_apply]
        exact hx
  rw [hset]
  apply L.measurePreserving.measure_preimage
  have hm : MeasurableSet (Subtype.val ⁻¹' U : Set (sphere (0:Space) 1)) :=
    measurable_subtype_coe hU
  let A : Set (sphere (0:Space) 1) := Subtype.val ⁻¹' U
  let r : Ioi (0:ℝ) := ⟨1,mem_Ioi.mpr one_pos⟩
  have hcone : Ioo (0:ℝ) 1 • (Subtype.val '' A) =
      Subtype.val '' (homeomorphUnitSphereProd Space ⁻¹' (A ×ˢ Iio r)) := by
    ext x
    constructor
    · rintro ⟨u,hu,y,⟨θ,hθ,rfl⟩,rfl⟩
      let q : sphere (0:Space) 1 × Ioi (0:ℝ) := (θ,⟨u,mem_Ioi.mpr hu.1⟩)
      refine ⟨(homeomorphUnitSphereProd Space).symm q, ?_, ?_⟩
      · change (homeomorphUnitSphereProd Space) ((homeomorphUnitSphereProd Space).symm q) ∈ A ×ˢ Iio r
        rw [Homeomorph.apply_symm_apply]
        exact ⟨hθ,hu.2⟩
      · rw [homeomorphUnitSphereProd_symm_apply_coe]
    · rintro ⟨y,hy,rfl⟩
      let q := homeomorphUnitSphereProd Space y
      have hq : q ∈ A ×ˢ Iio r := hy
      refine ⟨q.2.1, ⟨q.2.2,hq.2⟩, q.1.1, ⟨q.1,hq.1,rfl⟩, ?_⟩
      change q.2.1 • q.1.1 = y.1
      rw [← homeomorphUnitSphereProd_symm_apply_coe]
      exact congrArg Subtype.val ((homeomorphUnitSphereProd Space).symm_apply_apply y)
  apply MeasurableSet.nullMeasurableSet
  change MeasurableSet (Ioo (0:ℝ) 1 • (Subtype.val '' A))
  rw [hcone, (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image]
  exact (homeomorphUnitSphereProd Space).measurable (hm.prod measurableSet_Iio)

end VarianceDFour

open scoped RealInnerProductSpace
namespace VarianceDFour
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A short inward ray inside the unit ball. This holds for every starting
radius, including at the boundary. -/
theorem short_inward_ray_mem_unit_ball {e θ : E}
    (he : ‖e‖ = 1) (hθ : ‖θ‖ = 1) {r s t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 < s)
    (ht : t = -⟪e, θ⟫)
    (hs : s < 2*t-t^2) :
    ‖r • e + s • θ‖ < 1 := by
  have hs1 : s < 1 := by nlinarith [sq_nonneg (1-t)]
  have hs2 : s < 2*t := by nlinarith [sq_nonneg t]
  have hsQ : s^2 < 1 := by nlinarith [mul_pos hs0 (sub_pos.mpr hs1)]
  have hsT : 1+s^2-2*s*t < 1 := by
    nlinarith [mul_pos hs0 (sub_pos.mpr hs2)]
  have hrQ : r^2 ≤ r := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hq : ‖r • e + s • θ‖^2 = r^2 + s^2 - 2*r*s*t := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hθ,
      real_inner_smul_left, real_inner_smul_right]
    simp only [Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_pos hs0, mul_one]
    rw [ht]
    ring
  have hc : (1-r)*s^2+r*(1+s^2-2*s*t) < 1 := by
    by_cases h : r=0
    · simpa [h] using hsQ
    · have hrp := lt_of_le_of_ne hr0 (Ne.symm h)
      nlinarith [mul_lt_mul_of_pos_left hsT hrp,
        mul_le_mul_of_nonneg_left hsQ.le (sub_nonneg.mpr hr1)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1), hq]
  nlinarith

end VarianceDFour
#print axioms VarianceDFour.short_inward_ray_mem_unit_ball

open MeasureTheory Set
namespace VarianceDFour

theorem square_root_cubic_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.sqrt (1+z) ≤ Real.sqrt 2 * (z^3-7*z^2+43*z+91)/128 := by
  let u : ℝ := (1-z)/2
  let q : ℝ := 1-u/2-u^2/8-u^3/16
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1/2 := by dsimp [u]; linarith
  have hu2 : u^2 ≤ 1/4 := by
    have hh := pow_le_pow_left₀ hu0 hu1 2
    norm_num at hh
    exact hh
  have hu3 : u^3 ≤ 1/8 := by
    have hh := pow_le_pow_left₀ hu0 hu1 3
    norm_num at hh
    exact hh
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hh : q^2-(1-u) = u^4*(u^2+4*u+20)/256 := by dsimp [q]; ring
  have hp : 0 ≤ u^4*(u^2+4*u+20)/256 := by positivity
  have hs : Real.sqrt (1-u) ≤ q := (Real.sqrt_le_iff).2 ⟨hq,by linarith⟩
  have hw : 1+z=2*(1-u) := by dsimp [u]; ring
  rw [hw, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : Real.sqrt 2 * (z^3-7*z^2+43*z+91)/128 = Real.sqrt 2*q := by dsimp [q,u]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)

theorem sphere_cubic_constant_upper :
    Real.sqrt 2 * (2336/(2560*Real.pi) + 1715/2560) < (13582/10000:ℝ) := by
  have hS : Real.sqrt 2 < (1414214/1000000:ℝ) := by
    apply (Real.sqrt_lt' (by norm_num)).2
    norm_num
  have hπ : (3141592/1000000:ℝ) < Real.pi := by
    convert Real.pi_gt_d6 using 1
    norm_num
  have hf : 2336/(2560*Real.pi) ≤ 2336/(2560*(3141592/1000000:ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add_left hf (1715/2560:ℝ)) (Real.sqrt_nonneg (2:ℝ))
  refine hh.trans_lt ?_
  refine (mul_lt_mul_of_pos_right hS (by positivity)).trans ?_
  norm_num

end VarianceDFour
#print axioms VarianceDFour.sphere_cubic_constant_upper

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDFour
theorem weighted_radial_transverse_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Transverse in ball 0 R, f ‖z‖) =
      (4*Real.pi) * ∫ u : ℝ in (0:ℝ)..R, u^2*f u := by
  have hv : (volume : Measure Transverse).real (ball 0 1) = 4*Real.pi/3 := by
    rw [measureReal_def, volume_transverse_ball 1 zero_le_one, ENNReal.toReal_ofReal (by positivity), one_pow, mul_one]
  let F := (Iio R).indicator f
  have hEq : (∫ z : Transverse in ball 0 R, f ‖z‖) = ∫ z : Transverse, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : Transverse => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:Transverse) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:Transverse) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F, finrank_transverse, hv]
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



theorem volume_transverse_ball_norm_pow (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    (∫ z : Transverse in ball 0 R, ‖z‖^k) = (4*Real.pi)*R^(k+3)/((k:ℝ)+3) := by
  rw [weighted_radial_transverse_ball_integral (fun u => u^k) hR]
  simp_rw [← pow_add]
  rw [integral_pow]
  simp only [show 2 + k + 1 = k + 3 by omega, Nat.cast_add, Nat.cast_ofNat]
  norm_num
  ring

theorem projected_even_radical_moment (k : ℕ) :
    (∫ p : Space, ‖p.fst‖^(2*k+1) ∂normalizedBallFour) =
      (8/(Real.pi*((2*k+1:ℕ)+3))) *
        ∫ t in (-1:ℝ)..1, (1-t^2)^(k+2) := by
  rw [normalizedBallFour, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices _ (by fun_prop)]
  have hh : (∫ t : ℝ in Ioo (-1:ℝ) 1,
        ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)),
          ‖(toSpace (z,t)).fst‖^(2*k+1)) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, (4*Real.pi/((2*k+1:ℕ)+3))*(1-t^2)^(k+2) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change (∫ z : Transverse in ball 0 (Real.sqrt (1-t^2)), ‖z‖^(2*k+1)) = _
    rw [volume_transverse_ball_norm_pow _ (Real.sqrt_nonneg _)]
    have ht' : |t| < 1 := abs_lt.mpr ht
    have hbase : 0 ≤ 1-t^2 := by nlinarith [abs_nonneg t, sq_abs t]
    rw [show 2*k+1+3=2*(k+2) by omega, pow_mul, Real.sq_sqrt hbase]
    push_cast
    ring
  rw [hh, MeasureTheory.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1), restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity),
    smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [Real.pi_ne_zero]
  ring

end VarianceDFour
#print axioms VarianceDFour.projected_even_radical_moment

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour

theorem sphere_moment_from_ball (f : Space → ℝ) (hcont : Continuous f) (k : ℕ)
    (hf : ∀ r : ℝ, 0 ≤ r → ∀ x : Space, f (r • x) = r^k*f x) :
    (∫ x : Space, f x ∂normalizedSphereFour) =
      ((k:ℝ)+4)/4 * (∫ x : Space, f x ∂normalizedBallFour) := by
  rw [normalizedSphereFour, integral_map measurable_subtype_coe.aemeasurable hcont.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure, sphere_volume_four,
    normalizedBallFour, MeasureTheory.integral_smul_measure,
    integral_ball_homogeneous_eq_polar_product f k hf, finrank_space]
  norm_num only [Nat.reduceSub]
  rw [radial_polar_four_integral]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi^2 by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity),smul_eq_mul]
  have hk : (k:ℝ)+4 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero,hk]
  ring

theorem sphere_transverse_moment_odd (k : ℕ) :
    (∫ x : Space, ‖x.fst‖^(2*k+1) ∂normalizedSphereFour) =
      ((2*k+1:ℕ)+4)/4 * ((8/(Real.pi*((2*k+1:ℕ)+3))) *
        ∫ t in (-1:ℝ)..1, (1-t^2)^(k+2)) := by
  rw [sphere_moment_from_ball _ (by fun_prop) (2*k+1), projected_even_radical_moment]
  intro r hr x
  change ‖r • x.fst‖^(2*k+1) = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]

end VarianceDFour
#print axioms VarianceDFour.sphere_moment_from_ball

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

noncomputable def heightIntegralPrimitive (t : ℝ) : ℝ :=
    t-4*t^3/3+6*t^5/5-4*t^7/7+t^9/9

theorem heightIntegralPrimitive_deriv (t : ℝ) :
    HasDerivAt heightIntegralPrimitive ((1-t^2)^4) t := by
  have h := hasDerivAt_id t
  have h' := (((h.sub (((h.pow 3).const_mul 4).div_const 3)).add
      (((h.pow 5).const_mul 6).div_const 5)).sub
      (((h.pow 7).const_mul 4).div_const 7)).add ((h.pow 9).div_const 9)
  convert h' using 1 <;> try rfl
  norm_num
  ring

theorem height_combined_integral :
    (∫ t in (-1:ℝ)..1, heightWeight t * heightPrimitive t) = 256/315 := by
  have he : (∫ t in (-1:ℝ)..1, heightWeight t * heightPrimitive t) =
      ∫ t in (-1:ℝ)..1, (1-t^2)^4 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    have hp : 0 ≤ 1-t^2 := by nlinarith [abs_nonneg t, sq_abs t]
    unfold heightWeight heightPrimitive
    change (1-t^2)^(3/2:ℝ)*(1-t^2)^(5/2:ℝ) = (1-t^2)^4
    rw [← Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num),
      show (3/2:ℝ)+5/2=4 by norm_num]
    norm_cast
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => heightIntegralPrimitive_deriv t)
    ((show Continuous (fun t : ℝ => (1-t^2)^4) by fun_prop).intervalIntegrable (-1) 1)]
  norm_num [heightIntegralPrimitive]

theorem double_height_integral :
    (∫ t in (-1:ℝ)..1, heightWeight t *
      (t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t)) =
      1024/1575 := by
  have hc : Continuous (fun x : ℝ => x*heightWeight x) := continuous_id.mul heightWeight_continuous
  have hH : Continuous heightCumulative :=
    continuous_iff_continuousAt.mpr (fun t => (heightCumulative_deriv t).continuousAt)
  have hP : Continuous heightPrimitive :=
    continuous_iff_continuousAt.mpr (fun t => (heightPrimitive_deriv t).continuousAt)
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) hH.continuousOn hP.continuousOn
    (fun x _ => heightCumulative_deriv x) (fun x _ => heightPrimitive_deriv x)
    (heightWeight_continuous.intervalIntegrable _ _) ((hc.const_mul (-5)).intervalIntegrable _ _)
  rw [heightPrimitive_left, heightPrimitive_right, mul_zero, mul_zero, sub_self,
    zero_sub, height_combined_integral] at hb
  have hB :
      (∫ t in (-1:ℝ)..1, heightCumulative t * (-5*(t*heightWeight t))) =
      -5 * ∫ t in (-1:ℝ)..1, (t*heightWeight t)*heightCumulative t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hB] at hb
  have he : (∫ t in (-1:ℝ)..1, heightWeight t *
      (t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t)) =
      ∫ t in (-1:ℝ)..1, (2*((t*heightWeight t)*heightCumulative t) -
        heightCumulative 1*(t*heightWeight t)) + (2/5)*(heightWeight t*heightPrimitive t) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  let f₁ (t : ℝ) := 2*((t*heightWeight t)*heightCumulative t)
  let f₂ (t : ℝ) := heightCumulative 1*(t*heightWeight t)
  let f₃ (t : ℝ) := (2/5)*(heightWeight t*heightPrimitive t)
  have hi₁ : IntervalIntegrable f₁ volume (-1) 1 := ((hc.mul hH).const_mul 2).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f₂ volume (-1) 1 := (hc.const_mul _).intervalIntegrable _ _
  have hi₃ : IntervalIntegrable f₃ volume (-1) 1 :=
    ((heightWeight_continuous.mul hP).const_mul (2/5)).intervalIntegrable _ _
  rw [he]
  change (∫ t in (-1:ℝ)..1, (f₁ t-f₂ t)+f₃ t) = _
  rw [intervalIntegral.integral_add (hi₁.sub hi₂) hi₃, intervalIntegral.integral_sub hi₁ hi₂]
  unfold f₁ f₂ f₃
  rw [
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_height_times_coordinate,
    heightPrimitive_left,heightPrimitive_right,height_combined_integral]
  linarith

end VarianceDFour
#print axioms VarianceDFour.double_height_integral

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFour
theorem mean_abs_coordinate_four :
    (∫ x : Space, |x.snd| ∂normalizedBallFour) = 16/(15*Real.pi) := by
  rw [vertical_integral_normalized_ball_four (fun t : ℝ => |t|) (by fun_prop)]
  have h := scalar_height_absolute_difference_profile (t := 0)
    (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
  have ho : (∫ u in (-1:ℝ)..1, heightWeight u*|u|) = 2/5 := by
    simpa [heightPrimitive, abs_neg] using h
  change (8/(3*Real.pi)) * (∫ u in (-1:ℝ)..1, heightWeight u*|u|) = _
  rw [ho]
  field_simp [Real.pi_ne_zero]
  ring
theorem mean_abs_coordinate_diff_four :
    (∫ p : Space × Space, |p.1.snd-p.2.snd| ∂normalizedBallFour.prod normalizedBallFour) = 65536/(14175*Real.pi^2) := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
  have hI : Integrable (fun p : Space × Space => |p.1.snd-p.2.snd|) (ν.prod ν) := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    have hμ : ∀ᵐ z ∂ν, z.snd ∈ Ioo (-1:ℝ) 1 := by
      filter_upwards [normalized_ball_four_ae_unit] with z hz
      exact ((slice_mem_unit_ball z.fst z.snd).mp hz).1
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ, measurePreserving_snd.quasiMeasurePreserving.ae hμ] with p h₁ h₂
    change ‖|p.1.snd-p.2.snd|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    exact ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  rw [integral_prod _ hI]
  let c : ℝ := 8/(3*Real.pi)
  let f (t : ℝ) := t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t
  have hEq :
      (∫ x : Space, ∫ y : Space, |x.snd-y.snd| ∂ν ∂ν) = ∫ x : Space, c*f x.snd ∂ν := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [normalized_ball_four_ae_unit] with x hx
    have hx' : x.snd ∈ Icc (-1:ℝ) 1 := by
      have h := ((slice_mem_unit_ball x.fst x.snd).mp hx).1
      exact ⟨h.1.le,h.2.le⟩
    change (∫ y : Space, |x.snd-y.snd| ∂normalizedBallFour) = c*f x.snd
    rw [vertical_integral_normalized_ball_four (fun u : ℝ => |x.snd-u|) (by fun_prop)]
    change c * (∫ u in (-1:ℝ)..1, heightWeight u*|x.snd-u|) = c*f x.snd
    rw [scalar_height_absolute_difference_profile hx']
  rw [hEq, MeasureTheory.integral_const_mul]
  have hH : Continuous heightCumulative :=
    continuous_iff_continuousAt.mpr (fun t => (heightCumulative_deriv t).continuousAt)
  have hP : Continuous heightPrimitive :=
    continuous_iff_continuousAt.mpr (fun t => (heightPrimitive_deriv t).continuousAt)
  have hf : Continuous f := by unfold f; fun_prop
  change c*(∫ x : Space, f x.snd ∂normalizedBallFour) = _
  rw [vertical_integral_normalized_ball_four f hf]
  change c*(c*(∫ t in (-1:ℝ)..1, heightWeight t * f t)) = _
  rw [show (∫ t in (-1:ℝ)..1, heightWeight t * f t) = 1024/1575 from double_height_integral]
  unfold c
  field_simp [Real.pi_ne_zero]
  ring

end VarianceDFour
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFour

noncomputable def axis (r : ℝ) : Space := toSpace (0,r)

theorem norm_axis (r : ℝ) : ‖axis r‖ = |r| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:Transverse)‖^2 + ‖r‖^2 = |r|^2
  simp [Real.norm_eq_abs]

theorem axis_inner (r : ℝ) (x : Space) : ⟪axis r,x⟫ = r*x.snd := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:Transverse), x.fst⟫ + ⟪r,x.snd⟫ = _
  simp [mul_comm]

theorem mean_abs_projection_four (w : Space) :
    (∫ x : Space, |⟪w,x⟫| ∂normalizedBallFour) = (16/(15*Real.pi):ℝ)*‖w‖ := by
  let ν := normalizedBallFour
  have he : ‖w‖ = ‖axis ‖w‖‖ := by rw [norm_axis, abs_of_nonneg (norm_nonneg _)]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({w-axis ‖w‖} : Set Space)).orthogonal.reflection
  have hL : L w = axis ‖w‖ := Submodule.reflection_sub he
  have hl : ∀ z : Space, |⟪w,z⟫| = ‖w‖*|(L z).snd| := by
    intro z
    rw [← L.inner_map_map, hL, axis_inner, abs_mul, abs_of_nonneg (norm_nonneg _)]
  change (∫ x : Space, |⟪w,x⟫| ∂ν) = _
  calc
    _ = ‖w‖ * (∫ z, |(L z).snd| ∂ν) := by simp_rw [hl, MeasureTheory.integral_const_mul]
    _ = ‖w‖ * (∫ z : Space, |z.snd| ∂ν.map L) := by
      have hc : Continuous (fun z : Space => |z.snd|) := by fun_prop
      rw [integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    _ = _ := by
      rw [show ν.map L = normalizedBallFour from normalized_ball_four_invariant L,
        mean_abs_coordinate_four, mul_comm]

theorem mean_abs_projection_diff_four (w : Space) :
    (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂normalizedBallFour.prod normalizedBallFour) =
        (65536/(14175*Real.pi^2):ℝ)*‖w‖ := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
  have he : ‖w‖ = ‖axis ‖w‖‖ := by rw [norm_axis, abs_of_nonneg (norm_nonneg _)]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({w-axis ‖w‖} : Set Space)).orthogonal.reflection
  have hL : L w = axis ‖w‖ := Submodule.reflection_sub he
  have hl (p : Space × Space) : |⟪w,p.1-p.2⟫| = ‖w‖*|(L p.1).snd-(L p.2).snd| := by
    rw [← L.inner_map_map, hL, axis_inner, L.map_sub]
    change |‖w‖*((L p.1).snd-(L p.2).snd)| = _
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  let g : Space × Space → Space × Space := Prod.map L L
  have hg : Measurable g := L.continuous.measurable.prodMap L.continuous.measurable
  have hgν : (ν.prod ν).map g = ν.prod ν := by
    unfold g
    rw [← Measure.map_prod_map ν ν L.continuous.measurable L.continuous.measurable]
    rw [show ν.map L = ν from normalized_ball_four_invariant L]
  change (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂ν.prod ν) = _
  simp_rw [hl, MeasureTheory.integral_const_mul]
  have hEq : (∫ p : Space × Space, |(L p.1).snd-(L p.2).snd| ∂ν.prod ν) =
      ∫ p : Space × Space, |p.1.snd-p.2.snd| ∂(ν.prod ν).map g := by
    have hc : Continuous (fun p : Space × Space => |p.1.snd-p.2.snd|) := by fun_prop
    rw [integral_map hg.aemeasurable hc.aestronglyMeasurable]
    rfl
  rw [hEq, hgν, show ν = normalizedBallFour from rfl, mean_abs_coordinate_diff_four, mul_comm]

theorem normalized_ball_four_pair_mean :
    (∫ p : Space × Space, ‖p.1-p.2‖ ∂normalizedBallFour.prod normalizedBallFour) = 16384/(4725*Real.pi) := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
  let f (p : Space × (Space × Space)) := |⟪p.1, p.2.1-p.2.2⟫|
  have hf : Integrable f (ν.prod (ν.prod ν)) := by
    apply (integrable_const (2:ℝ)).mono' (by unfold f; fun_prop)
    have hμ : ∀ᵐ z ∂ν, ‖z‖ < 1 := by
      filter_upwards [normalized_ball_four_ae_unit] with z hz
      simpa only [mem_ball,dist_zero_right] using hz
    have hνν : ∀ᵐ p ∂ν.prod ν, ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 :=
      (measurePreserving_fst.quasiMeasurePreserving.ae hμ).and
        (measurePreserving_snd.quasiMeasurePreserving.ae hμ)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ,
      measurePreserving_snd.quasiMeasurePreserving.ae hνν] with p hp hq
    change ‖|⟪p.1,p.2.1-p.2.2⟫|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_real_inner_le_norm _ _).trans
    have hh := norm_sub_le p.2.1 p.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (norm_nonneg (p.2.1-p.2.2))]
  have hg₁ := integral_prod f hf
  have hg₂ := integral_prod_symm f hf
  have hA : (∫ p, f p ∂ν.prod (ν.prod ν)) = (65536/(14175*Real.pi^2):ℝ)*(4/5) := by
    rw [hg₁]
    change (∫ x : Space, (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) ∂ν) = _
    have hh (x : Space) : (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) =
        (65536/(14175*Real.pi^2):ℝ)*‖x‖ := mean_abs_projection_diff_four x
    simp_rw [hh, MeasureTheory.integral_const_mul]
    have h := radial_moment_normalized_ball_four 1
    norm_num at h
    exact congrArg ((65536/(14175*Real.pi^2):ℝ)*·) h
  have hB : (∫ p, f p ∂ν.prod (ν.prod ν)) =
      (16/(15*Real.pi):ℝ)*(∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) := by
    rw [hg₂]
    change (∫ p : Space × Space, (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) ∂ν.prod ν) = _
    have hh (p : Space × Space) : (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) =
        (16/(15*Real.pi):ℝ)*‖p.1-p.2‖ := by
      simp_rw [real_inner_comm (p.1-p.2)]
      exact mean_abs_projection_four (p.1-p.2)
    simp_rw [hh, MeasureTheory.integral_const_mul]
  change (∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) = _
  have hp : 0 < (16/(15*Real.pi):ℝ) := by positivity
  apply mul_left_cancel₀ hp.ne'
  rw [hB.symm.trans hA]
  field_simp [Real.pi_ne_zero]
  ring

end VarianceDFour
#print axioms VarianceDFour.normalized_ball_four_pair_mean


open MeasureTheory Set Metric intervalIntegral
open scoped RealInnerProductSpace
namespace VarianceDFour

theorem heightWeight_primitive_mul (t : ℝ) :
    HasDerivAt (fun x : ℝ => x*heightPrimitive x)
      (heightPrimitive t - 5*t^2*heightWeight t) t := by
  convert ((hasDerivAt_id t).mul (heightPrimitive_deriv t)) using 1 <;> try rfl
  change heightPrimitive t-5*t^2*heightWeight t = 1*heightPrimitive t+t*(-5*(t*heightWeight t))
  ring

theorem heightPrimitive_eq_mul_weight {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    heightPrimitive t = (1-t^2)*heightWeight t := by
  have hz : 0 ≤ 1-t^2 := by
    have hh : |t| ≤ 1 := abs_le.mpr ht
    nlinarith [abs_nonneg t, sq_abs t]
  unfold heightPrimitive heightWeight
  rw [show (5/2:ℝ)=1+3/2 by norm_num,
    Real.rpow_add_of_nonneg hz (by norm_num) (by norm_num), Real.rpow_one]

theorem normalized_ball_four_height_square :
    (∫ x : Space, x.snd^2 ∂normalizedBallFour) = 1/6 := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
  let c : ℝ := 8/(3*Real.pi)
  have hm := vertical_integral_normalized_ball_four (fun _ : ℝ => (1:ℝ)) continuous_const
  have hnorm : c*(∫ t in (-1:ℝ)..1, heightWeight t) = 1 := by
    change (∫ _ : Space, (1:ℝ) ∂ν) = c*∫ t in (-1:ℝ)..1, heightWeight t * 1 at hm
    simpa using hm.symm
  have hP : Continuous heightPrimitive :=
    continuous_iff_continuousAt.mpr (fun t => (heightPrimitive_deriv t).continuousAt)
  have hw : Continuous (fun t : ℝ => t^2*heightWeight t) := (continuous_id.pow 2).mul heightWeight_continuous
  have hcon : Continuous (fun t => heightPrimitive t - 5*t^2*heightWeight t) := by
    convert hP.sub (hw.const_mul 5) using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have hI : (∫ t in (-1:ℝ)..1, heightPrimitive t - 5*t^2*heightWeight t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => heightWeight_primitive_mul t)
      (hcon.intervalIntegrable (-1) 1),
      heightPrimitive_left,heightPrimitive_right]
    ring
  have he : (∫ t in (-1:ℝ)..1, heightPrimitive t - 5*t^2*heightWeight t) =
      ∫ t in (-1:ℝ)..1, heightWeight t - 6*(t^2*heightWeight t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
    change heightPrimitive t - 5*t^2*heightWeight t = _
    rw [heightPrimitive_eq_mul_weight ht]
    ring
  rw [he, intervalIntegral.integral_sub (heightWeight_continuous.intervalIntegrable (-1) 1)
    ((hw.const_mul 6).intervalIntegrable (-1) 1), intervalIntegral.integral_const_mul] at hI
  rw [vertical_integral_normalized_ball_four (fun t : ℝ => t^2) (by fun_prop)]
  change c * (∫ t in (-1:ℝ)..1, heightWeight t*t^2) = _
  simp_rw [mul_comm (heightWeight _)]
  nlinarith [congrArg (c * ·) hI]

theorem sphere_height_square :
    (∫ x : Space, x.snd^2 ∂normalizedSphereFour) = 1/4 := by
  rw [sphere_moment_from_ball _ (by fun_prop) 2, normalized_ball_four_height_square]
  · norm_num
  · intro r hr x
    change (r*x.snd)^2 = r^2*x.snd^2
    ring

theorem sphere_height_abs :
    (∫ x : Space, |x.snd| ∂normalizedSphereFour) = 4/(3*Real.pi) := by
  rw [sphere_moment_from_ball _ (by fun_prop) 1, mean_abs_coordinate_four]
  · norm_num
    ring
  · intro r hr x
    change |r*x.snd| = r^1*|x.snd|
    rw [abs_mul, abs_of_nonneg hr, pow_one]

end VarianceDFour
#print axioms VarianceDFour.sphere_height_square
#print axioms VarianceDFour.sphere_height_abs

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

theorem integral_two_height_polynomial :
    (∫ t in (-1:ℝ)..1, (1-t^2)^2) = 16/15 := by
  let F (t : ℝ) := t-2*t^3/3+t^5/5
  have hD (t : ℝ) : HasDerivAt F ((1-t^2)^2) t := by
    have h := hasDerivAt_id t
    convert (h.sub (((h.pow 3).const_mul 2).div_const 3)).add ((h.pow 5).div_const 5) using 1 <;> try rfl
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((show Continuous (fun t : ℝ => (1-t^2)^2) by fun_prop).intervalIntegrable (-1) 1)]
  norm_num [F]

theorem integral_three_height_polynomial :
    (∫ t in (-1:ℝ)..1, (1-t^2)^3) = 32/35 := by
  let F (t : ℝ) := t-t^3+3*t^5/5-t^7/7
  have hD (t : ℝ) : HasDerivAt F ((1-t^2)^3) t := by
    have h := hasDerivAt_id t
    convert ((h.sub (h.pow 3)).add (((h.pow 5).const_mul 3).div_const 5)).sub
      ((h.pow 7).div_const 7) using 1 <;> try rfl
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((show Continuous (fun t : ℝ => (1-t^2)^3) by fun_prop).intervalIntegrable (-1) 1)]
  norm_num [F]

theorem sphere_transverse_first :
    (∫ x : Space, ‖x.fst‖ ∂normalizedSphereFour) = 8/(3*Real.pi) := by
  have h := sphere_transverse_moment_odd 0
  norm_num [integral_two_height_polynomial] at h
  rw [h]
  ring

theorem sphere_transverse_cube :
    (∫ x : Space, ‖x.fst‖^3 ∂normalizedSphereFour) = 32/(15*Real.pi) := by
  have h := sphere_transverse_moment_odd 1
  norm_num [integral_three_height_polynomial] at h
  rw [h]
  ring

theorem sphere_transverse_square :
    (∫ x : Space, ‖x.fst‖^2 ∂normalizedSphereFour) = 3/4 := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  have hEq : (fun x : Space => ‖x.fst‖^2) =ᵐ[σ] fun x => 1-x.snd^2 := by
    filter_upwards [normalized_sphere_four_ae_unit] with x hx
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx, Real.norm_eq_abs, sq_abs] at h
    linarith
  have h₂ : Integrable (fun x : Space => x.snd^2) σ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_sphere_four_ae_unit] with x hx
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx, Real.norm_eq_abs, sq_abs] at h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ‖x.fst‖]
  rw [MeasureTheory.integral_congr_ae hEq, MeasureTheory.integral_sub (integrable_const _) h₂,
    show (∫ x : Space, x.snd^2 ∂σ) = 1/4 from sphere_height_square]
  norm_num [MeasureTheory.integral_const, probReal_univ]

end VarianceDFour
#print axioms VarianceDFour.sphere_transverse_cube

namespace VarianceDFour

theorem regularized_radial_density_lower {ε s : ℝ}
    (he : 0 < ε) (heU : ε ≤ 1/1000000) (hs : 1/100 ≤ s) :
    (9/10:ℝ) ≤ s^3*(s^2+ε)^(-3/2:ℝ) := by
  have hs0 : 0 < s := by linarith
  have hsq : (1/10000:ℝ) ≤ s^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) hs 2
    norm_num at h
    exact h
  have hB : s^2+ε ≤ (101/100:ℝ)*s^2 := by linarith
  have hmono := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s^2+ε)
    hB (by norm_num : (-3/2:ℝ) ≤ 0)
  have hrpow : (s^2)^(-3/2:ℝ) = (s^3)⁻¹ := by
    rw [← Real.rpow_natCast_mul hs0.le, show (2:ℕ)*(-3/2:ℝ) = -(3:ℕ) by norm_num,
      Real.rpow_neg hs0.le, Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 101/100) (sq_nonneg s), hrpow] at hmono
  have h := mul_le_mul_of_nonneg_left hmono (pow_nonneg hs0.le 3)
  have hcancel : s^3*((101/100:ℝ)^(-3/2:ℝ)*(s^3)⁻¹) = (101/100:ℝ)^(-3/2:ℝ) := by
    field_simp [hs0.ne']
  rw [hcancel] at h
  have hbound : (9/10:ℝ) ≤ (101/100:ℝ)^(-3/2:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 101/100)
      (by norm_num : (-2:ℝ) ≤ -3/2)
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 101/100), Real.rpow_two] at hh
    exact (by norm_num : (9/10:ℝ) ≤ ((101/100:ℝ)^2)⁻¹).trans hh
  exact hbound.trans h

end VarianceDFour
#print axioms VarianceDFour.regularized_radial_density_lower

open MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace VarianceDFour
open VarianceCut

theorem sphere_axis_pair_symmetrized {x : Space} (hx : ‖x‖ = 1) :
    (‖axis 1-x‖ + ‖axis 1+x‖)/2 = Real.sqrt (1+‖x.fst‖) := by
  have ha : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  have hn := WithLp.prod_norm_sq_eq_of_L2 x
  rw [hx, Real.norm_eq_abs, sq_abs] at hn
  have hm : ‖axis 1-x‖^2 = 2-2*x.snd := by
    rw [norm_sub_sq_real, ha, hx, axis_inner]
    ring
  have hp : ‖axis 1+x‖^2 = 2+2*x.snd := by
    rw [norm_add_sq_real, ha, hx, axis_inner]
    ring
  have hprod : ‖axis 1-x‖*‖axis 1+x‖ = 2*‖x.fst‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hm,hp,mul_pow]
    nlinarith
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [hm,hp,hprod]

theorem normalized_sphere_four_pair_mean_bound :
    innerSpaceMean normalizedSphereFour normalizedSphereFour < 13582/10000 := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  let e := axis 1
  let Z (x : Space) := ‖x.fst‖
  have he : ‖e‖ = 1 := by simpa [e] using norm_axis 1
  have hσ := normalized_sphere_four_ae_unit
  have hZ : ∀ᵐ x ∂σ, Z x ≤ 1 := by
    filter_upwards [hσ] with x hx
    have hn := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx, Real.norm_eq_abs, sq_abs] at hn
    dsimp [Z]
    nlinarith [norm_nonneg x.fst, sq_nonneg x.snd]
  have hσ₁ : Integrable (fun x : Space => ‖x‖) σ :=
    (integrable_const (1:ℝ)).congr (hσ.mono fun _ hx => hx.symm)
  have hM : innerSpaceMean σ σ = distancePotential σ e := by
    rw [← potential_integral σ σ hσ₁ hσ₁]
    have hp : (fun x => distancePotential σ x) =ᵐ[σ] fun _ => distancePotential σ e := by
      filter_upwards [hσ] with x hx
      exact potential_eq_of_norm_eq σ normalized_sphere_four_invariant (hx.trans he.symm)
    rw [MeasureTheory.integral_congr_ae hp]
    simp
  have hneg : (∫ x : Space, ‖e+x‖ ∂σ) = ∫ x : Space, ‖e-x‖ ∂σ := by
    let neg : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have h := normalized_sphere_four_invariant neg
    have hm : (∫ x : Space, ‖e-x‖ ∂σ.map neg) = ∫ x : Space, ‖e+x‖ ∂σ := by
      rw [integral_map neg.continuous.measurable.aemeasurable (by fun_prop)]
      simp [neg, sub_eq_add_neg]
    exact hm.symm.trans (by rw [show σ.map neg = σ from h])
  have hi₁ := integrable_potential_slice σ e hσ₁
  have hi₂ : Integrable (fun x : Space => ‖e+x‖) σ := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    filter_upwards [hσ] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_add_le e x).trans (by rw [he,hx]; norm_num)
  have hSym : (∫ x : Space, Real.sqrt (1+Z x) ∂σ) = distancePotential σ e := by
    have hs : (fun x : Space => Real.sqrt (1+Z x)) =ᵐ[σ]
        fun x => (‖e-x‖+‖e+x‖)/2 := by
      filter_upwards [hσ] with x hx
      exact (sphere_axis_pair_symmetrized hx).symm
    rw [MeasureTheory.integral_congr_ae hs, MeasureTheory.integral_div,
      MeasureTheory.integral_add hi₁ hi₂, hneg]
    unfold distancePotential
    ring
  have hZI (k : ℕ) : Integrable (fun x : Space => Z x ^ k) σ := by
    apply (integrable_const (1:ℝ)).mono' (by unfold Z; fun_prop)
    filter_upwards [hZ] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← one_pow k]
    exact pow_le_pow_left₀ (norm_nonneg _) hx k
  have hSQ : Integrable (fun x : Space => Real.sqrt (1+Z x)) σ := by
    apply (integrable_const (2:ℝ)).mono' (by unfold Z; fun_prop)
    filter_upwards [hZ] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  let Q (x : Space) := Z x^3 - 7*Z x^2 + 43*Z x + 91
  have hQI : Integrable Q σ := by
    have hZ' : Integrable Z σ := by simpa using hZI 1
    exact (((hZI 3).sub ((hZI 2).const_mul 7)).add (hZ'.const_mul 43)).add (integrable_const _)
  have hC := integral_mono_ae hSQ ((hQI.const_mul (Real.sqrt 2)).div_const 128)
    (hZ.mono (fun x hx => square_root_cubic_upper (norm_nonneg _) hx))
  have hQv : (∫ x, Q x ∂σ) = 128*(2336/(2560*Real.pi)+1715/2560) := by
    have hZ' : Integrable Z σ := by simpa using hZI 1
    let g₁ (x : Space) := Z x^3
    let g₂ (x : Space) := 7*Z x^2
    let g₃ (x : Space) := 43*Z x
    have hg₁ : Integrable g₁ σ := hZI 3
    have hg₂ : Integrable g₂ σ := (hZI 2).const_mul 7
    have hg₃ : Integrable g₃ σ := hZ'.const_mul 43
    change (∫ x : Space, (g₁-g₂+g₃) x+(fun _ : Space => (91:ℝ)) x ∂σ) = _
    rw [MeasureTheory.integral_add ((hg₁.sub hg₂).add hg₃) (integrable_const _)]
    change (∫ x : Space, (g₁-g₂) x+g₃ x ∂σ) + ∫ _ : Space, (91:ℝ) ∂σ = _
    rw [MeasureTheory.integral_add (hg₁.sub hg₂) hg₃]
    change (∫ x : Space, g₁ x-g₂ x ∂σ) + (∫ x, g₃ x ∂σ) + ∫ _ : Space, (91:ℝ) ∂σ = _
    rw [MeasureTheory.integral_sub hg₁ hg₂]
    unfold g₁ g₂ g₃
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    change (∫ x : Space, ‖x.fst‖^3 ∂σ) - 7*(∫ x : Space, ‖x.fst‖^2 ∂σ)
      + 43*(∫ x : Space, ‖x.fst‖ ∂σ) + ∫ _ : Space, (91:ℝ) ∂σ = _
    rw [sphere_transverse_cube,sphere_transverse_square,sphere_transverse_first]
    simp
    ring
  rw [hSym,MeasureTheory.integral_div,MeasureTheory.integral_const_mul,hQv] at hC
  have hC' : distancePotential σ e ≤ Real.sqrt 2 * (2336/(2560*Real.pi)+1715/2560) := by
    calc
      _ ≤ (Real.sqrt 2 * (128*(2336/(2560*Real.pi)+1715/2560)))/128 := hC
      _ = _ := by ring
  rw [show normalizedSphereFour=σ from rfl,hM]
  exact hC'.trans_lt sphere_cubic_constant_upper

end VarianceDFour
#print axioms VarianceDFour.normalized_sphere_four_pair_mean_bound

open MeasureTheory Set
namespace VarianceDFour
open VarianceCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem distance_mean_map_scale (α : Measure E) [IsProbabilityMeasure α] {r : ℝ} (hr : 0 < r) :
    innerSpaceMean (α.map (fun z : E => r • z)) (α.map (fun z : E => r • z)) =
      r*innerSpaceMean α α := by
  let g (z : E) := r • z
  have hg : Measurable g := by unfold g; fun_prop
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  change innerSpaceMean (α.map g) (α.map g) = _
  unfold innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop)]
  have hdist (p : E × E) : ‖g p.1-g p.2‖ = r*‖p.1-p.2‖ := by
    change ‖r • p.1-r • p.2‖ = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  change (∫ p : E × E, ‖g p.1-g p.2‖ ∂α.prod α) = _
  simp_rw [hdist, MeasureTheory.integral_const_mul]

theorem variance_lower_from_sphere_reference
    (hd : 4 ≤ Module.finrank ℝ E) (μ σ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hμ₁ : Integrable (fun x : E => ‖x‖) μ)
    (hμ₂ : Integrable (fun x : E => ‖x‖^2) μ)
    (hμc : (∫ x : E, x ∂μ) = 0)
    (hq : 0 < ∫ x : E, ‖x‖^2 ∂μ)
    (hσ : ∀ L : E ≃ₗᵢ[ℝ] E, σ.map L = σ)
    (hsph : ∀ᵐ x ∂σ, ‖x‖ = 1)
    {b : ℝ} (hb : 0 < b) (hbσ : innerSpaceMean σ σ ≤ b) :
    (2/b^2-1)*(innerSpaceMean μ μ)^2 ≤ pairDistanceVariance μ := by
  let q := ∫ x : E, ‖x‖^2 ∂μ
  let r := Real.sqrt q
  let g (x : E) := r⁻¹ • x
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hrsq : r^2=q := Real.sq_sqrt hq.le
  have hI : 0 < r⁻¹ := inv_pos.mpr hr
  have hg : Measurable g := by unfold g; fun_prop
  let _ := μ.isProbabilityMeasure_map hg.aemeasurable
  have hScaled₁ : Integrable (fun x : E => ‖x‖) (μ.map g) := by
    apply (integrable_map_measure (f:=g) (g:=fun x : E => ‖x‖)
      continuous_norm.aestronglyMeasurable hg.aemeasurable).2
    change Integrable (fun x : E => ‖r⁻¹ • x‖) μ
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hI] using hμ₁.const_mul r⁻¹
  have hScaled₂ : Integrable (fun x : E => ‖x‖^2) (μ.map g) := by
    apply (integrable_map_measure (f:=g) (g:=fun x : E => ‖x‖^2)
      ((continuous_norm.pow 2).aestronglyMeasurable) hg.aemeasurable).2
    change Integrable (fun x : E => ‖r⁻¹ • x‖^2) μ
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hI,mul_pow] using hμ₂.const_mul ((r⁻¹)^2)
  have hScaledq : (∫ x : E, ‖x‖^2 ∂μ.map g) = 1 := by
    rw [integral_map hg.aemeasurable (by fun_prop)]
    simp only [g,norm_smul,Real.norm_eq_abs,abs_of_pos hI,mul_pow,MeasureTheory.integral_const_mul]
    change (r⁻¹)^2*q=1
    rw [← hrsq, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have hM := (spherical_mean_dominates_unit_second_moment hd (μ.map g) σ hScaled₁ hScaled₂ hScaledq hσ hsph).trans hbσ
  rw [show μ.map g = μ.map (fun x : E => r⁻¹ • x) from rfl, distance_mean_map_scale μ hI] at hM
  have hM' : innerSpaceMean μ μ ≤ r*b := by
    have hh := mul_le_mul_of_nonneg_left hM hr.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hh
  have hM0 : 0 ≤ innerSpaceMean μ μ := integral_nonneg (fun _ => norm_nonneg _)
  have hMsq := pow_le_pow_left₀ hM0 hM' 2
  rw [mul_pow, hrsq] at hMsq
  have hf2 : (2/b^2)*(innerSpaceMean μ μ)^2 ≤ 2*q := by
    have he := mul_le_mul_of_nonneg_left hMsq (show 0 ≤ 2/b^2 by positivity)
    have heq : (2/b^2)*(q*b^2)=2*q := by field_simp [hb.ne']
    exact he.trans_eq heq
  unfold pairDistanceVariance
  rw [centered_pair_square μ hμ₁ hμ₂ hμc]
  change (2/b^2-1)*(innerSpaceMean μ μ)^2 ≤ 2*q-(innerSpaceMean μ μ)^2
  nlinarith

end VarianceDFour
#print axioms VarianceDFour.variance_lower_from_sphere_reference

open MeasureTheory Set Metric Filter intervalIntegral
open scoped ENNReal
namespace VarianceDFour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem integrable_polar_volume_iff (f : E → ℝ) :
    Integrable f (volume : Measure E) ↔
      Integrable (fun q : sphere (0:E) 1 × Ioi (0:ℝ) => f (q.2.1 • q.1.1))
        ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  let F : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun q => f (q.2.1 • q.1.1)
  have he (x : ({(0:E)}ᶜ : Set E)) : F (homeomorphUnitSphereProd E x) = f x.1 := by
    unfold F
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
  have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (g := F) (Homeomorph.measurableEmbedding _)
  nth_rw 1 [← restrict_compl_singleton (μ := (volume : Measure E)) 0]
  rw [← IntegrableOn, integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  simpa only [Function.comp_def, he] using h

theorem integral_radial_four (f : ℝ → ℝ) :
    (∫ q : Ioi (0:ℝ), f q.1 ∂Measure.volumeIoiPow 3) =
      ∫ r : ℝ in Ioi 0, r^3*f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^3) • f r)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change Real.toNNReal (r^3) • f r = r^3*f r
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem integrable_radial_four_iff (f : ℝ → ℝ) :
    Integrable (fun q : Ioi (0:ℝ) => f q.1) (Measure.volumeIoiPow 3) ↔
      IntegrableOn (fun r : ℝ => r^3*f r) (Ioi 0) := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integrable_withDensity_iff_integrable_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  apply integrable_congr
  refine Filter.Eventually.of_forall ?_
  intro r
  change Real.toNNReal (r.1^3) • f r.1 = r.1^3*f r.1
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.out.le _),smul_eq_mul]
  
theorem radial_four_indicator_pow (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    (∫ q : Ioi (0:ℝ), (Iio R).indicator (fun x : ℝ => x^k) q.1
      ∂Measure.volumeIoiPow 3) = R^(k+4)/((k:ℝ)+4) := by
  rw [integral_radial_four]
  have he : (∫ r : ℝ in Ioi (0:ℝ), r^3*(Iio R).indicator (fun x : ℝ => x^k) r) =
      ∫ r : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun r => r^(3+k)) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    change r^3*(Iio R).indicator (fun x : ℝ => x^k) r =
      (Iio R).indicator (fun r => r^(3+k)) r
    by_cases h : r ∈ Iio R
    · rw [indicator_of_mem h,indicator_of_mem h,pow_add]
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  rw [he,MeasureTheory.integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hR,integral_pow]
  simp only [show 3+k+1 = k+4 by omega, Nat.cast_add,Nat.cast_ofNat]
  norm_num
  ring

end VarianceDFour
#print axioms VarianceDFour.integrable_polar_volume_iff

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

noncomputable def fifthHeightPrimitive (t : ℝ) : ℝ :=
  -(1-t^2)^(5/2:ℝ)/5+2*(1-t^2)^(7/2:ℝ)/7-(1-t^2)^(9/2:ℝ)/9

theorem fifthHeightPrimitive_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt fifthHeightPrimitive (t^5*heightWeight t) t := by
  have hu : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hd (p : ℝ) (hp : 1 ≤ p) :
      HasDerivAt (fun z : ℝ => (1-z^2)^p) ((-2)*t*p*(1-t^2)^(p-1)) t := by
    have h := (Real.hasDerivAt_rpow_const (x := 1-t^2) (p:=p) (Or.inr hp)).comp t
      ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2))
    have h' : HasDerivAt (fun z : ℝ => (1-z^2)^p)
        (p*(1-t^2)^(p-1)*(0-(2:ℕ)*id t^(2-1)*1)) t := h
    convert h' using 1
    norm_num
    ring
  have h₅ := ((hd (5/2) (by norm_num)).neg).div_const 5
  have h₇ := (((hd (7/2) (by norm_num)).const_mul 2)).div_const 7
  have h₉ := (hd (9/2) (by norm_num)).div_const 9
  have h := (h₅.add h₇).sub h₉
  have he₇ : (1-t^2)^(7/2:ℝ) = (1-t^2)*heightPrimitive t := by
    unfold heightPrimitive
    rw [show (7/2:ℝ)=1+5/2 by norm_num,Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num),Real.rpow_one]
  have heD : t^5*heightWeight t =
      -((-2)*t*(5/2:ℝ)*(1-t^2)^((5/2:ℝ)-1))/5 +
      2*((-2)*t*(7/2:ℝ)*(1-t^2)^((7/2:ℝ)-1))/7 -
      ((-2)*t*(9/2:ℝ)*(1-t^2)^((9/2:ℝ)-1))/9 := by
    rw [show (5/2:ℝ)-1=3/2 by norm_num,show (7/2:ℝ)-1=5/2 by norm_num,
      show (9/2:ℝ)-1=7/2 by norm_num,he₇,
      show (1-t^2)^(5/2:ℝ) = heightPrimitive t from rfl]
    rw [heightPrimitive_eq_mul_weight ⟨by linarith [ht.1],ht.2⟩]
    unfold heightWeight
    ring
  rw [heD]
  exact h

theorem fifth_height_integral :
    (∫ t in (0:ℝ)..1, t^5*heightWeight t) = 8/315 := by
  have hc : Continuous (fun t : ℝ => t^5*heightWeight t) :=
    (continuous_id.pow 5).mul heightWeight_continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    fifthHeightPrimitive_deriv (by rwa [uIcc_of_le zero_le_one] at ht))
      (hc.intervalIntegrable 0 1)]
  norm_num [fifthHeightPrimitive, Real.zero_rpow (show (5/2:ℝ) ≠ 0 by norm_num),
    Real.zero_rpow (show (7/2:ℝ) ≠ 0 by norm_num),Real.zero_rpow (show (9/2:ℝ) ≠ 0 by norm_num)]

theorem height_even_abs_fifth_integral :
    (∫ t in (-1:ℝ)..1, heightWeight t*|t|^5) = 16/315 := by
  let f (t : ℝ) := heightWeight t*|t|^5
  have hf : Continuous f := heightWeight_continuous.mul (continuous_id.abs.pow 5)
  change (∫ t in (-1:ℝ)..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
    (hf.intervalIntegrable 0 1)]
  have h₀ : (∫ t in (-1:ℝ)..0, f t) = ∫ t in (0:ℝ)..1, f t := by
    have h := intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=1)
    have h' (t : ℝ) : f (-t) = f t := by simp [f,heightWeight]
    simp_rw [h',neg_zero] at h
    exact h.symm
  have h₁ : (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..1, t^5*heightWeight t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [f,abs_of_nonneg ht.1,mul_comm]
  rw [h₀,h₁,fifth_height_integral]
  norm_num

theorem normalized_ball_four_height_abs_fifth :
    (∫ x : Space, |x.snd|^5 ∂normalizedBallFour) = 128/(945*Real.pi) := by
  rw [vertical_integral_normalized_ball_four (fun t : ℝ => |t|^5) (by fun_prop)]
  change (8/(3*Real.pi)) * (∫ t in (-1:ℝ)..1, heightWeight t*|t|^5) = _
  rw [height_even_abs_fifth_integral]
  ring

theorem sphere_height_abs_fifth :
    (∫ x : Space, |x.snd|^5 ∂normalizedSphereFour) = 32/(105*Real.pi) := by
  rw [sphere_moment_from_ball _ (by fun_prop) 5, normalized_ball_four_height_abs_fifth]
  · norm_num
    ring
  · intro r hr x
    change |r*x.snd|^5 = _
    rw [abs_mul,abs_of_nonneg hr,mul_pow]

end VarianceDFour
#print axioms VarianceDFour.sphere_height_abs_fifth

open MeasureTheory Set Metric intervalIntegral
open scoped RealInnerProductSpace ENNReal
namespace VarianceDFour

noncomputable def inward (e z : Space) : ℝ := max 0 (-⟪e,z⟫)

theorem endpoint_ray_iff {e θ : Space} (he : ‖e‖ = 1) (hθ : ‖θ‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    e+r • θ ∈ ball 0 1 ↔ r < 2*inward e θ := by
  rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
    norm_smul,he,hθ,Real.norm_eq_abs,abs_of_pos hr,mul_one,real_inner_smul_right]
  unfold inward
  have h : (1:ℝ)^2+2*(r*⟪e,θ⟫)+r^2 < 1^2 ↔ r < -2*⟪e,θ⟫ := by
    constructor <;> intro hh
    · by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hr.le]
    · nlinarith [mul_pos (sub_pos.mpr hh) hr]
  rw [h]
  by_cases h0 : 0 ≤ -⟪e,θ⟫
  · rw [max_eq_right h0]
    ring_nf
  · rw [max_eq_left (le_of_not_ge h0)]
    constructor <;> intro hh <;> exfalso <;> linarith

theorem sphere_integral_from_normalized (f : Space → ℝ) (hf : Continuous f) :
    (∫ θ : sphere (0:Space) 1, f θ.1 ∂(volume : Measure Space).toSphere) =
      2*Real.pi^2 * ∫ x : Space, f x ∂normalizedSphereFour := by
  rw [normalizedSphereFour,integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure,sphere_volume_four]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi^2 by positivity),smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem sphere_reflect_integral (f : Space → ℝ) (hf : Continuous f) :
    (∫ x : Space, f (-x) ∂normalizedSphereFour) = ∫ x : Space, f x ∂normalizedSphereFour := by
  let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have h := normalized_sphere_four_invariant L
  change (∫ x : Space, f (L x) ∂normalizedSphereFour) = _
  rw [← integral_map L.continuous.measurable.aemeasurable hf.aestronglyMeasurable, h]

theorem normalized_ball_four_boundary_profile_aux (e : Space) (he : ‖e‖ = 1) :
    (∫ x : Space, ‖e-x‖ ∂normalizedBallFour) =
      (4/5)*(∫ z : Space, (2*inward e z)^5 ∂normalizedSphereFour) := by
  let B := ball (0:Space) 1
  let F := B.indicator (fun x : Space => ‖e-x‖)
  have hI : Integrable F (volume : Measure Space) := by
    apply (integrable_indicator_iff isOpen_ball.measurableSet).2
    have hC : Continuous (fun x : Space => ‖e-x‖) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hI' := hI.comp_add_left e
  have hP := (integrable_polar_volume_iff (fun z : Space => F (e+z))).mp hI'
  rw [normalizedBallFour,MeasureTheory.integral_smul_measure,← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
  change (ENNReal.ofReal (Real.pi^2/2))⁻¹.toReal * (∫ x : Space, F x) = _
  rw [← integral_add_left_eq_self (f := F) e,integral_polar_volume,MeasureTheory.integral_prod _ hP]
  have hEq :
      (∫ θ : sphere (0:Space) 1, ∫ r : Ioi (0:ℝ), F (e+r.1 • θ.1)
        ∂Measure.volumeIoiPow (Module.finrank ℝ Space-1) ∂(volume : Measure Space).toSphere) =
      ∫ θ : sphere (0:Space) 1, (2*inward e θ.1)^5/5 ∂(volume : Measure Space).toSphere := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun θ => ?_
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hfunction : (fun r : Ioi (0:ℝ) => F (e+r.1 • θ.1)) =
        fun r => (Iio (2*inward e θ.1)).indicator (fun s : ℝ => s^1) r.1 := by
      funext r
      have hiff := endpoint_ray_iff he hθ r.2.out
      by_cases h : r.1 ∈ Iio (2*inward e θ.1)
      · unfold F
        rw [indicator_of_mem (hiff.mpr h),indicator_of_mem h,pow_one]
        rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos r.2.out,hθ,mul_one]
      · unfold F
        rw [indicator_of_notMem (mt hiff.mp h),indicator_of_notMem h]
    change (∫ r : Ioi (0:ℝ), F (e+r.1 • θ.1) ∂Measure.volumeIoiPow (Module.finrank ℝ Space-1)) = _
    rw [hfunction,finrank_space]
    norm_num only [Nat.reduceSub]
    rw [radial_four_indicator_pow _ (by unfold inward; positivity) 1]
    norm_num
  rw [hEq,sphere_integral_from_normalized (fun z => (2*inward e z)^5/5) (by unfold inward; fun_prop)]
  rw [MeasureTheory.integral_div]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity)]
  field_simp [Real.pi_ne_zero]
  ring

theorem normalized_ball_four_boundary_profile :
    (∫ x : Space, ‖axis 1-x‖ ∂normalizedBallFour) = 2048/(525*Real.pi) := by
  let e := axis 1
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  have he : ‖e‖ = 1 := by simpa [e] using norm_axis 1
  change (∫ x : Space, ‖e-x‖ ∂normalizedBallFour) = _
  rw [normalized_ball_four_boundary_profile_aux e he]
  let F (z : Space) := (2*inward e z)^5
  have hF : Continuous F := by unfold F inward; fun_prop
  have hI : Integrable F σ := by
    apply (integrable_const (32:ℝ)).mono' hF.aestronglyMeasurable
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    have hh : |⟪e,z⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [he,hz,mul_one])
    have ht := (abs_le.mp hh).1
    have hin : inward e z ≤ 1 := max_le (by norm_num) (by linarith)
    have ho : 0 ≤ 2*inward e z := by unfold inward; positivity
    have hle := pow_le_pow_left₀ ho (show 2*inward e z ≤ 2 by linarith) 5
    rw [show ‖F z‖ = (2*inward e z)^5 from Real.norm_of_nonneg (pow_nonneg ho _)]
    norm_num at hle
    exact hle
  have hI' : Integrable (fun x : Space => F (-x)) σ := by
    let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have hp : Integrable F (σ.map L) := by rw [show σ.map L = σ from normalized_sphere_four_invariant L]; exact hI
    exact (integrable_map_measure hF.aestronglyMeasurable L.continuous.measurable.aemeasurable).mp hp
  have hPair' (x : Space) : F x + F (-x) = 32*|x.snd|^5 := by
    unfold F inward e
    rw [axis_inner,axis_inner]
    simp only [one_mul,WithLp.neg_snd,neg_neg]
    rcases le_total x.snd 0 with hs | hs
    · rw [max_eq_right (neg_nonneg.mpr hs), max_eq_left hs, abs_of_nonpos hs]
      ring
    · rw [max_eq_left (neg_nonpos.mpr hs), max_eq_right hs, abs_of_nonneg hs]
      ring
  have hP : (∫ x : Space, F x + F (-x) ∂σ) = 32*(∫ x : Space, |x.snd|^5 ∂σ) := by
    simp_rw [hPair',MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add hI hI',show (∫ x : Space, F (-x) ∂σ) = ∫ x : Space, F x ∂σ from sphere_reflect_integral F hF,
    show (∫ x : Space, |x.snd|^5 ∂σ) = 32/(105*Real.pi) from sphere_height_abs_fifth] at hP
  change (4/5)*(∫ x : Space, F x ∂σ) = _
  calc
    _ = (2/5)*((∫ x : Space, F x ∂σ)+(∫ x : Space, F x ∂σ)) := by ring
    _ = _ := by rw [hP]; ring

end VarianceDFour
#print axioms VarianceDFour.normalized_ball_four_boundary_profile

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal Topology Laplacian
namespace VarianceDFour
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage

noncomputable def rayLengthLower (e z : Space) : ℝ :=
  2*inward e z-(inward e z)^2

theorem sphere_integral_rayLengthLower_axis :
    (∫ z : Space, rayLengthLower (axis 1) z ∂normalizedSphereFour) =
      4/(3*Real.pi)-1/8 := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  let f := rayLengthLower (axis 1)
  have hf : Continuous f := by unfold f rayLengthLower inward; fun_prop
  have hI : Integrable f σ := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    have h1 : ‖axis 1‖ = 1 := by simpa using norm_axis 1
    have hT := (abs_real_inner_le_norm (axis 1) z).trans (by rw [h1,hz,mul_one])
    have hg0 : 0 ≤ inward (axis 1) z := le_max_left _ _
    have hg1 : inward (axis 1) z ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp hT).1])
    have hp : 0 ≤ f z := by
      unfold f rayLengthLower
      nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hg1)]
    rw [Real.norm_of_nonneg hp]
    unfold f rayLengthLower
    nlinarith [sq_nonneg (1-inward (axis 1) z)]
  have hI' : Integrable (fun z : Space => f (-z)) σ := by
    let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have hh : Integrable f (σ.map L) := by
      rw [show σ.map L = σ from normalized_sphere_four_invariant L]
      exact hI
    exact (integrable_map_measure hf.aestronglyMeasurable L.continuous.measurable.aemeasurable).mp hh
  have hU (z : Space) : f z + f (-z) = 2*|z.snd|-z.snd^2 := by
    unfold f rayLengthLower inward
    rw [axis_inner,axis_inner]
    simp only [one_mul,WithLp.neg_snd,neg_neg]
    rcases le_total z.snd 0 with hz | hz
    · rw [max_eq_right (neg_nonneg.mpr hz),max_eq_left hz,abs_of_nonpos hz]
      ring
    · rw [max_eq_left (neg_nonpos.mpr hz),max_eq_right hz,abs_of_nonneg hz]
      ring
  have h₁ : Integrable (fun z : Space => |z.snd|) σ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    rw [Real.norm_eq_abs, abs_abs]
    have hq := WithLp.prod_norm_sq_eq_of_L2 z
    rw [hz, Real.norm_eq_abs] at hq
    nlinarith [abs_nonneg z.snd, sq_nonneg ‖z.fst‖]
  have h₂ : Integrable (fun z : Space => z.snd^2) σ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq := WithLp.prod_norm_sq_eq_of_L2 z
    rw [hz, Real.norm_eq_abs, sq_abs] at hq
    nlinarith [sq_nonneg ‖z.fst‖]
  have he : (∫ z : Space, f z+f (-z) ∂σ) = ∫ z : Space, 2*|z.snd|-z.snd^2 ∂σ := by
    simp_rw [hU]
  rw [MeasureTheory.integral_add hI hI',show (∫ z : Space, f (-z) ∂σ) = ∫ z : Space, f z ∂σ
    from sphere_reflect_integral f hf,
    MeasureTheory.integral_sub (h₁.const_mul 2) h₂, MeasureTheory.integral_const_mul,
    show (∫ z : Space, |z.snd| ∂σ) = 4/(3*Real.pi) from sphere_height_abs,
    show (∫ z : Space, z.snd^2 ∂σ) = 1/4 from sphere_height_square] at he
  change (∫ z : Space, f z ∂σ) = _
  linarith

theorem regularized_inverse_cube_unit_ball_axis {ε r : ℝ}
    (he : 0 < ε) (heU : ε ≤ 1/1000000) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ kernelAverage normalizedBallFour (radialPower ε (-3/2)) (r • axis 1) := by
  let e := axis 1
  let x := r • e
  let G := rayLengthLower e
  let B := ball (0:Space) 1
  let K (y : Space) := radialPower ε (-3/2) (x-y)
  let F := B.indicator K
  have hK : Continuous K := (radialPower_smooth ε (-3/2) he).continuous.comp (by fun_prop)
  have hI : Integrable F (volume : Measure Space) := by
    apply (integrable_indicator_iff isOpen_ball.measurableSet).2
    exact (hK.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hI' := hI.comp_add_left x
  have hP := (integrable_polar_volume_iff (fun y : Space => F (x+y))).mp hI'
  let ρ := Measure.volumeIoiPow (Module.finrank ℝ Space-1)
  let σA := (volume : Measure Space).toSphere
  let A (z : sphere (0:Space) 1) (t : Ioi (0:ℝ)) := F (x+t.1 • z.1)
  have hPa : Integrable (fun q : sphere (0:Space) 1 × Ioi (0:ℝ) => A q.1 q.2)
      (σA.prod ρ) := hP
  have hOuter : Integrable (fun z : sphere (0:Space) 1 => ∫ t, A z t ∂ρ) σA :=
    hPa.integral_prod_left
  have hG : Continuous G := by unfold G rayLengthLower inward; fun_prop
  have hGi : Integrable (fun z : sphere (0:Space) 1 => (9/10:ℝ)*(G z.1-1/100)) σA := by
    apply (integrable_const (2:ℝ)).mono' (by unfold G rayLengthLower inward; fun_prop)
    refine Filter.Eventually.of_forall fun z => ?_
    have he' : ‖e‖ = 1 := by simpa [e] using norm_axis 1
    have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have ht := (abs_real_inner_le_norm e z.1).trans (by rw [he',hz,mul_one])
    have hg0 : 0 ≤ inward e z.1 := le_max_left _ _
    have hg1 : inward e z.1 ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp ht).1])
    have hp : 0 ≤ G z.1 := by unfold G rayLengthLower; nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hg1)]
    have hq : G z.1 ≤ 1 := by unfold G rayLengthLower; nlinarith [sq_nonneg (1-inward e z.1)]
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hLocal : ∀ᵐ z ∂σA, (9/10:ℝ)*(G z.1-1/100) ≤ ∫ t, A z t ∂ρ := by
    filter_upwards [hPa.prod_right_ae] with z hzI
    have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have he' : ‖e‖ = 1 := by simpa [e] using norm_axis 1
    have hIreal : IntegrableOn (fun t : ℝ => t^3*F (x+t • z.1)) (Ioi (0:ℝ)) := by
      apply (integrable_radial_four_iff _).1
      simpa only [A,ρ,finrank_space,Nat.reduceSub] using hzI
    have hrewrite : (∫ t, A z t ∂ρ) = ∫ t : ℝ in Ioi 0, t^3*F (x+t • z.1) := by
      unfold A ρ
      rw [finrank_space]; norm_num only [Nat.reduceSub]
      exact integral_radial_four (fun t => F (x+t • z.1))
    rw [hrewrite]
    let T := Ioo (1/100:ℝ) (G z.1)
    have hTi : Integrable (T.indicator fun _ => (9/10:ℝ)) (volume.restrict (Ioi 0)) := by
      apply (integrable_indicator_iff measurableSet_Ioo).2
      refine integrableOn_const ?_ (by simp)
      rw [Measure.restrict_apply measurableSet_Ioo]
      exact ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne
    have hTcol : (∫ t : ℝ in Ioi (0:ℝ), T.indicator (fun _ => (9/10:ℝ)) t) =
        (9/10:ℝ)*max (G z.1-1/100) 0 := by
      have hsub : T ⊆ Ioi (0:ℝ) := fun t ht => mem_Ioi.mpr (by have ht' := ht.1; linarith)
      rw [MeasureTheory.integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal',mul_comm]
    calc
      _ ≤ (9/10:ℝ)*max (G z.1-1/100) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ = _ := hTcol.symm
      _ ≤ _ := by
        apply integral_mono_ae hTi hIreal
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        by_cases h : t ∈ T
        · rw [indicator_of_mem h]
          have htG : t < G z.1 := h.2
          have hg : 0 < inward e z.1 := by
            have h0 : 0 ≤ inward e z.1 := le_max_left _ _
            by_contra! hn
            have hzero : inward e z.1 = 0 := le_antisymm hn h0
            unfold G rayLengthLower at htG
            rw [hzero] at htG
            linarith
          have htReal : 0 < -⟪e,z.1⟫ := by
            unfold inward at hg
            by_contra! hh
            rw [max_eq_left hh] at hg
            linarith
          have hmem : x+t • z.1 ∈ B := by
            change x+t • z.1 ∈ ball 0 1
            rw [mem_ball,dist_zero_right]
            apply short_inward_ray_mem_unit_ball he' hz hr0 hr1 ht0 (t:=-⟪e,z.1⟫) rfl
            unfold G rayLengthLower inward at htG
            rwa [max_eq_right htReal.le] at htG
          rw [show F (x+t • z.1) = K (x+t • z.1) from indicator_of_mem hmem _]
          unfold K radialPower
          rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht0,hz,mul_one]
          exact regularized_radial_density_lower he heU h.1.le
        · rw [indicator_of_notMem h]
          apply mul_nonneg (pow_nonneg ht0.le _)
          unfold F K radialPower
          exact indicator_nonneg (fun y _ => Real.rpow_nonneg (by positivity) _) _
  have hB : (∫ z : sphere (0:Space) 1, (9/10:ℝ)*(G z.1-1/100) ∂σA) ≤
      ∫ y : Space, F y := by
    have h := integral_mono_ae hGi hOuter hLocal
    rw [← MeasureTheory.integral_prod _ hPa] at h
    change _ ≤ ∫ q : sphere (0:Space) 1 × Ioi (0:ℝ), F (x+q.2.1 • q.1.1)
      ∂((volume : Measure Space).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space-1))) at h
    rw [← integral_polar_volume (fun y : Space => F (x+y)), integral_add_left_eq_self] at h
    exact h
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  have hGa : Integrable G σ := by
    apply (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    have he' : ‖e‖ = 1 := by simpa [e] using norm_axis 1
    have ht := (abs_real_inner_le_norm e z).trans (by rw [he',hz,mul_one])
    have hg0 : 0 ≤ inward e z := le_max_left _ _
    have hg1 : inward e z ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp ht).1])
    have hp : 0 ≤ G z := by unfold G rayLengthLower; nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hg1)]
    rw [Real.norm_of_nonneg hp]
    unfold G rayLengthLower
    nlinarith [sq_nonneg (1-inward e z)]
  have hEq :
      (∫ z : sphere (0:Space) 1, (9/10:ℝ)*(G z.1-1/100) ∂σA) =
      2*Real.pi^2*((9/10:ℝ)*(4/(3*Real.pi)-1/8-1/100)) := by
    rw [show σA = (volume : Measure Space).toSphere from rfl,
      sphere_integral_from_normalized (fun x => (9/10:ℝ)*(G x-1/100)) (by fun_prop), MeasureTheory.integral_const_mul]
    change 2*Real.pi^2*((9/10:ℝ)*(∫ z, G z-1/100 ∂σ)) = _
    rw [MeasureTheory.integral_sub hGa (integrable_const _),
      show (∫ z : Space, G z ∂σ) = 4/(3*Real.pi)-1/8 from sphere_integral_rayLengthLower_axis]
    simp
  rw [hEq] at hB
  have hv : 0 < Real.pi^2/2 := by positivity
  have ht := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hv.le)
  have hQ : 1 < (36/10:ℝ)*(4/(3*Real.pi)-1/8-1/100) := by
    have hπ := Real.pi_lt_d4
    have hi : (4:ℝ)/(3*3.1416) ≤ 4/(3*Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  unfold kernelAverage
  rw [normalizedBallFour,MeasureTheory.integral_smul_measure,← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
  change 1 ≤ (ENNReal.ofReal (Real.pi^2/2))⁻¹.toReal * (∫ y : Space, F y)
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal hv.le]
  have hR : (Real.pi^2/2)⁻¹ *
      (2*Real.pi^2*((9/10:ℝ)*(4/(3*Real.pi)-1/8-1/100))) =
      (36/10:ℝ)*(4/(3*Real.pi)-1/8-1/100) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hR] at ht
  exact (hQ.le.trans ht)

end VarianceDFour
#print axioms VarianceDFour.regularized_inverse_cube_unit_ball_axis

open MeasureTheory Set
open scoped ENNReal
namespace VarianceDFour

theorem cap_restrict_balanced_decomposition {X : Type*} [MeasurableSpace X]
    {μ ν cap : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : Set X} (hB : MeasurableSet B) (hμc : μ ≤ cap) (hν : ν = cap.restrict B)
    (hne : μ ≠ ν) :
    ∃ η ρ : Measure X, η ≤ ν ∧ ρ ≤ μ ∧
      (∀ᵐ x ∂η, x ∈ B) ∧ (∀ᵐ x ∂ρ, x ∉ B) ∧
      η univ = ρ univ ∧ η ≠ 0 ∧
      ∀ f : X → ℝ, Integrable f μ → Integrable f ν →
        (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
          (∫ x, f x ∂ρ) - (∫ x, f x ∂η) := by
  let α := μ.restrict B
  let ρ := μ.restrict Bᶜ
  let η := ν-α
  have hαρ : α + ρ = μ := Measure.restrict_add_restrict_compl hB
  have hαν : α ≤ ν := by rw [hν]; exact Measure.restrict_mono_measure hμc B
  have hηα : η + α = ν := Measure.sub_add_cancel_of_le hαν
  have hη : η ≤ ν := Measure.sub_le
  have hρ : ρ ≤ μ := Measure.restrict_le_self
  have hmass : η univ = ρ univ := by
    have h₁ := congrArg (fun γ : Measure X => γ.real univ) hαρ
    have h₂ := congrArg (fun γ : Measure X => γ.real univ) hηα
    have hηfin : η univ ≠ ∞ := ((hη univ).trans_lt (measure_lt_top ν _)).ne
    have hρfin : ρ univ ≠ ∞ := ((hρ univ).trans_lt (measure_lt_top μ _)).ne
    have hαfin : α univ ≠ ∞ := ((hαν univ).trans_lt (measure_lt_top ν _)).ne
    simp only [measureReal_def,Measure.add_apply,ENNReal.toReal_add hαfin hρfin,
      ENNReal.toReal_add hηfin hαfin, measure_univ,ENNReal.toReal_one] at h₁ h₂
    apply (ENNReal.toReal_eq_toReal_iff' hηfin hρfin).mp
    linarith
  have hη0 : η ≠ 0 := by
    intro hzero
    have hρ0 : ρ = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [← hmass,hzero]
      simp
    apply hne
    rw [hρ0,add_zero] at hαρ
    rw [hzero,zero_add] at hηα
    exact hαρ.symm.trans hηα
  refine ⟨η,ρ,hη,hρ,?_,?_,hmass,hη0,?_⟩
  · apply ae_mono hη
    rw [hν]
    exact ae_restrict_mem hB
  · exact ae_restrict_mem hB.compl
  · intro f hμf hνf
    have hαf := hνf.mono_measure hαν
    have hρf := hμf.mono_measure hρ
    have hηf := hνf.mono_measure hη
    rw [← hαρ,← hηα,MeasureTheory.integral_add_measure hαf hρf,
      MeasureTheory.integral_add_measure hηf hαf]
    ring

end VarianceDFour
#print axioms VarianceDFour.cap_restrict_balanced_decomposition

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal
namespace VarianceDFour
open VarianceCut

noncomputable def capFour : ℝ≥0∞ := (ENNReal.ofReal (Real.pi^2/2))⁻¹

theorem normalized_ball_four_as_restrict :
    normalizedBallFour = (capFour • (volume : Measure Space)).restrict (ball 0 1) := by
  rw [normalizedBallFour,capFour,Measure.restrict_smul]

theorem normalizedBallFour_centered_capped : CenteredCappedLaw capFour normalizedBallFour := by
  have hM : (capFour • (volume : Measure Space)) (ball 0 1) = 1 := by
    have h := normalized_ball_four_probability.measure_univ
    rwa [normalized_ball_four_as_restrict,Measure.restrict_apply_univ] at h
  rw [normalized_ball_four_as_restrict]
  exact symmetric_cap_restrict_feasible capFour (ball 0 1) isOpen_ball.measurableSet 1
    (fun x hx => (show ‖x‖ < 1 by simpa only [mem_ball,dist_zero_right] using hx).le)
    (fun x => by simp [mem_ball,dist_zero_right]) hM

theorem normalized_ball_four_positive_part :
    (∫ x : Space, max (1/4-‖x‖^2) 0 ∂normalizedBallFour) = 1/192 := by
  rw [radial_integral_normalized_ball_four (fun t => max (1/4-t^2) 0)]
  have hf : Continuous (fun t : ℝ => t^3*max (1/4-t^2) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) (1/2))
    (hf.intervalIntegrable (1/2) 1)]
  have h₁ : (∫ t in (0:ℝ)..(1/2), t^3*max (1/4-t^2) 0) =
      ∫ t in (0:ℝ)..(1/2), t^3*(1/4-t^2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    change t^3*max (1/4-t^2) 0 = _
    rw [max_eq_left (by nlinarith [ht.1,ht.2])]
  have h₂ : (∫ t in (1/2:ℝ)..1, t^3*max (1/4-t^2) 0) = 0 := by
    have heq : (∫ t in (1/2:ℝ)..1, t^3*max (1/4-t^2) 0) =
        ∫ _ in (1/2:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
      change t^3*max (1/4-t^2) 0 = 0
      rw [max_eq_right (by nlinarith [ht.1]),mul_zero]
    rw [heq,intervalIntegral.integral_zero]
  rw [h₁,h₂,add_zero]
  let F (t : ℝ) := t^4/16-t^6/6
  have hD (t : ℝ) : HasDerivAt F (t^3*(1/4-t^2)) t := by
    convert (((hasDerivAt_id t).pow 4).div_const 16).sub
      (((hasDerivAt_id t).pow 6).div_const 6) using 1 <;> try rfl
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((show Continuous (fun t : ℝ => t^3*(1/4-t^2)) by fun_prop).intervalIntegrable _ _)]
  norm_num [F]

theorem absolute_competing_law_mean_deficit_four
    (μ : Measure Space) (hμ : CenteredCappedLaw capFour μ) (hne : μ ≠ normalizedBallFour)
    (F : ℝ → ℝ) (hF : ∀ x : Space, distancePotential normalizedBallFour x = F (‖x‖^2))
    (hc : ConcaveOn ℝ (Ici 0) F)
    (hq : ConcaveOn ℝ (Icc 0 1) (fun s => F s + (1/64)*s^2)) :
    let δ := (∫ x : Space, ‖x‖^2 ∂μ) - 2/3
    let D := innerSpaceMean μ μ - innerSpaceMean normalizedBallFour normalizedBallFour
    let A := 2*(F 1-F 0)
    0 < δ ∧ D < A*δ ∧ D < A*δ-(1/32)*(δ/4-1/192) := by
  let ν := normalizedBallFour
  let hν : CenteredCappedLaw capFour ν := normalizedBallFour_centered_capped
  let _ := hμ.probability
  let _ := hν.probability
  let s (x : Space) := ‖x‖^2
  let A := 2*(F 1-F 0)
  let t (x : Space) := distancePotential ν x
  let B := ball (0:Space) 1
  have hsν : (∫ x, s x ∂ν) = 2/3 := by
    have h := radial_moment_normalized_ball_four 2
    norm_num at h
    exact h
  obtain ⟨η,ρ,hην,hρμ,hηB,hρB,hmass,hη0,hpert⟩ :=
    cap_restrict_balanced_decomposition (μ:=μ) (ν:=ν) (cap:=capFour • volume)
      (B:=B) isOpen_ball.measurableSet hμ.cap normalized_ball_four_as_restrict hne
  have hηfin : IsFiniteMeasure η := ⟨((hην univ).trans_lt (measure_lt_top ν _))⟩
  have hρfin : IsFiniteMeasure ρ := ⟨((hρμ univ).trans_lt (measure_lt_top μ _))⟩
  have hsη : ∀ᵐ x ∂η, s x < 1 := by
    filter_upwards [hηB] with x hx
    have hn : ‖x‖ < 1 := by simpa only [B,mem_ball,dist_zero_right] using hx
    dsimp [s]
    nlinarith [norm_nonneg x]
  have hsρ : ∀ᵐ x ∂ρ, 1 ≤ s x := by
    filter_upwards [hρB] with x hx
    have hn : 1 ≤ ‖x‖ := le_of_not_gt (by simpa only [B,mem_ball,dist_zero_right] using hx)
    dsimp [s]
    nlinarith [norm_nonneg x]
  let I := ∫ x : Space, 1-s x ∂η
  let O := ∫ x : Space, s x-1 ∂ρ
  have hIη : Integrable (fun x => 1-s x) η := (integrable_const _).sub (hν.h₂.mono_measure hην)
  have hOρ : Integrable (fun x => s x-1) ρ := (hμ.h₂.mono_measure hρμ).sub (integrable_const _)
  have hηpos : 0 < I := by
    have hSupp : Function.support (fun x : Space => 1-s x) =ᵐ[η] univ := by
      filter_upwards [hsη] with x hx
      apply propext
      change (1-s x ≠ 0) ↔ True
      exact iff_true_intro (sub_pos.mpr hx).ne'
    unfold I
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (hsη.mono fun _ hx => (sub_nonneg.mpr hx.le)) hIη, measure_congr hSupp]
    exact pos_iff_ne_zero.mpr (fun hz => hη0 (Measure.measure_univ_eq_zero.mp hz))
  have hρnn : 0 ≤ O := integral_nonneg_of_ae (hsρ.mono fun _ hx => sub_nonneg.mpr hx)
  have hδ : (∫ x : Space, s x ∂μ) - 2/3 = O+I := by
    have h := hpert s hμ.h₂ hν.h₂
    rw [hsν] at h
    dsimp [O,I]
    rw [MeasureTheory.integral_sub (hμ.h₂.mono_measure hρμ) (integrable_const _),
      MeasureTheory.integral_sub (integrable_const _) (hν.h₂.mono_measure hην)]
    simp only [MeasureTheory.integral_const,smul_eq_mul,measureReal_def,hmass,mul_one]
    linarith
  have hδp : 0 < (∫ x : Space, s x ∂μ) - 2/3 := by rw [hδ]; linarith
  have htμ : Integrable t μ := integrable_distancePotential μ ν hμ.firstMoment hν.firstMoment
  have htν : Integrable t ν := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have htη := htν.mono_measure hην
  have htρ := htμ.mono_measure hρμ
  have hNeg := distance_mean_deficit_strict μ ν hμ.firstMoment hν.firstMoment hne
  change innerSpaceMean μ μ - innerSpaceMean ν ν <
    2 * ((∫ x : Space, t x ∂μ) - (∫ x : Space, t x ∂ν)) at hNeg
  rw [hpert t htμ htν] at hNeg
  have hInInt : Integrable (fun x => 2*(F 1-t x)) η :=
    ((integrable_const _).sub htη).const_mul 2
  have hOutInt : Integrable (fun x => 2*(t x-F 1)) ρ :=
    (htρ.sub (integrable_const _)).const_mul 2
  have hpC : (∫ x : Space, 2*(t x-F 1) ∂ρ) + ∫ x : Space, 2*(F 1-t x) ∂η =
      2*((∫ x : Space,t x ∂ρ)-(∫ x : Space,t x ∂η)) := by
    rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub htρ (integrable_const _),
      MeasureTheory.integral_sub (integrable_const _) htη]
    simp only [MeasureTheory.integral_const,smul_eq_mul,measureReal_def,hmass]
    ring
  have hOutPt : ∀ᵐ x ∂ρ, 2*(t x-F 1) ≤ (A-(1/32)/4)*(s x-1) := by
    filter_upwards [hsρ] with x hx
    change 2*(distancePotential ν x-F 1) ≤ _
    rw [hF x]
    have hh := outward_corrected_secant hc hq hx
    dsimp only [A,s] at *
    nlinarith [mul_nonneg (show 0 ≤ (1/64:ℝ)-(1/32)/4 by norm_num) (sub_nonneg.mpr hx)]
  have hInPt : ∀ᵐ x ∂η, 2*(F 1-t x) ≤ A*(1-s x) := by
    filter_upwards [hsη] with x hx
    change 2*(F 1-distancePotential ν x) ≤ _
    rw [hF x]
    have hs0 : 0 ≤ s x := sq_nonneg _
    have hh := inward_corrected_secant hq hs0 hx.le
    dsimp only [A,s] at *
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hx.le)]

  have hOutRef := integral_mono_ae hOutInt (hOρ.const_mul (A-(1/32)/4)) hOutPt
  rw [MeasureTheory.integral_const_mul (A-(1/32)/4)] at hOutRef
  have hInBase := integral_mono_ae hInInt (hIη.const_mul A) hInPt
  rw [MeasureTheory.integral_const_mul A] at hInBase
  let g (x : Space) := max (1/4-s x) 0
  have hGν : Integrable g ν := by
    apply (integrable_const (1/4:ℝ)).mono' (by unfold g s; fun_prop)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    apply max_le
    · have h := sq_nonneg ‖x‖
      dsimp [s]
      linarith
    · norm_num
  have hInRefPt : ∀ᵐ x ∂η, 2*(F 1-t x) ≤
      (A-(1/32)/4)*(1-s x)+(1/32)*g x := by
    filter_upwards [hsη] with x hx
    change 2*(F 1-distancePotential ν x) ≤ _
    rw [hF x]
    have hs0 : 0 ≤ s x := sq_nonneg _
    have hh := inward_corrected_secant hq hs0 hx.le
    have hy : (1/4-s x)*(1-s x) ≤ g x := by
      unfold g
      by_cases h : 1/4-s x ≤ 0
      · rw [max_eq_right h]
        exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hx.le)
      · rw [max_eq_left (le_of_not_ge h)]
        nlinarith [mul_nonneg (le_of_not_ge h) hs0]
    dsimp only [A,s] at *
    nlinarith
  have hInRef := integral_mono_ae hInInt
    ((hIη.const_mul (A-(1/32)/4)).add ((hGν.mono_measure hην).const_mul (1/32))) hInRefPt
  simp only [Pi.add_apply] at hInRef
  rw [MeasureTheory.integral_add (hIη.const_mul (A-(1/32)/4))
    ((hGν.mono_measure hην).const_mul (1/32)), MeasureTheory.integral_const_mul (A-(1/32)/4),
    MeasureTheory.integral_const_mul (1/32)] at hInRef
  have hGη := integral_mono_measure (f:=g) hην
    (Filter.Eventually.of_forall (fun _ => le_max_right _ _)) hGν
  rw [show (∫ x : Space, g x ∂ν) = 1/192 from normalized_ball_four_positive_part] at hGη
  have hBase : innerSpaceMean μ μ-innerSpaceMean ν ν < A*((∫ x,s x ∂μ)-2/3) := by
    rw [hδ]
    linarith only [hNeg,hpC,hOutRef,hInBase,hρnn]
  have hRef : innerSpaceMean μ μ-innerSpaceMean ν ν <
      A*((∫ x,s x ∂μ)-2/3)-(1/32)*(((∫ x,s x ∂μ)-2/3)/4-1/192) := by
    rw [hδ]
    linarith only [hNeg,hpC,hOutRef,hInRef,hGη]
  exact ⟨hδp,hBase,hRef⟩

end VarianceDFour

#print axioms VarianceDFour.absolute_competing_law_mean_deficit_four

open MeasureTheory Set Filter Metric
open scoped Laplacian Topology
namespace VarianceDFour
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage VarianceCut

theorem regularized_inverse_cube_unit_ball {ε : ℝ}
    (he : 0 < ε) (heU : ε ≤ 1/1000000) {x : Space} (hx : ‖x‖ ≤ 1) :
    1 ≤ kernelAverage normalizedBallFour (radialPower ε (-3/2)) x := by
  let _ := normalized_ball_four_probability
  have he' : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  have hnorm : ‖x‖ = ‖‖x‖ • axis 1‖ := by
    simp [norm_smul, he']
  rw [kernelAverage_radial normalizedBallFour _
    (radialPower_smooth ε (-3/2) he).continuous
    (by intro y z h; simp only [radialPower,h]) normalized_ball_four_invariant hnorm]
  exact regularized_inverse_cube_unit_ball_axis he heU (norm_nonneg _) hx

theorem normalized_ball_four_regularized_bilaplacian {ε : ℝ} (he : 0 < ε)
    (heU : ε ≤ 1/1000000) {x : Space} (hx : ‖x‖ ≤ 1) :
    (Δ (Δ (kernelAverage normalizedBallFour (radialPower ε (1/2))))) x ≤ -3 := by
  let ν := normalizedBallFour
  let _ := normalized_ball_four_probability
  have hν := normalizedBallFour_centered_capped
  rw [bilaplacian_regularized_norm_average ν ε he hν.firstMoment]
  have hi : Integrable (fun y : Space => (Δ (Δ (radialPower (E:=Space) ε (1/2)))) (x-y)) ν := by
    simp_rw [laplacian_squared_regularized_norm_exact ε he]
    exact (((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul
      (-((Module.finrank ℝ Space : ℝ)-1)*((Module.finrank ℝ Space : ℝ)-3))).sub
      ((integrable_negative_radial_translate ε he (-5/2) (by norm_num) x).const_mul
        (6*((Module.finrank ℝ Space : ℝ)-3)*ε))).sub
      ((integrable_negative_radial_translate ε he (-7/2) (by norm_num) x).const_mul (15*ε^2))
  have hp (y : Space) : (Δ (Δ (radialPower (E:=Space) ε (1/2)))) (x-y) ≤
      (-3:ℝ)*radialPower ε (-3/2) (x-y) := by
    rw [laplacian_squared_regularized_norm_exact ε he,finrank_space]
    have hh₁ := mul_nonneg he.le
      (Real.rpow_nonneg (show 0 ≤ ‖x-y‖^2+ε by positivity) (-5/2))
    have hh₂ := mul_nonneg (sq_nonneg ε)
      (Real.rpow_nonneg (show 0 ≤ ‖x-y‖^2+ε by positivity) (-7/2))
    unfold radialPower
    norm_num
    nlinarith
  have hh := integral_mono hi
    ((integrable_negative_radial_translate (μ:=ν) ε he (-3/2) (by norm_num) x).const_mul (-3)) hp
  rw [MeasureTheory.integral_const_mul] at hh
  have hk := regularized_inverse_cube_unit_ball he heU hx
  change 1 ≤ ∫ y : Space, radialPower ε (-3/2) (x-y) ∂ν at hk
  exact hh.trans (by linarith)

noncomputable def ballProfileFour (s : ℝ) : ℝ :=
    kernelAverage normalizedBallFour (fun w : Space => ‖w‖) (Real.sqrt s • axis 1)

theorem ballProfileFour_concave : ConcaveOn ℝ (Ici 0) ballProfileFour := by
  let _ := normalized_ball_four_probability
  have he : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  exact (strictConcaveOn_kernelAverage_norm_squared_radius (μ:=normalizedBallFour)
    normalizedBallFour_centered_capped.firstMoment (by rw [finrank_space])
    normalized_ball_four_invariant _ he).concaveOn

theorem ballProfileFour_quantitative :
    ConcaveOn ℝ (Icc 0 1) (fun s => ballProfileFour s+(1/64)*s^2) := by
  let _ := normalized_ball_four_probability
  have he : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ n : ℕ in atTop, (1:ℝ)/((n:ℝ)+1) < 1/1000000 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  have hcurv := quantitative_potential_concavity_of_bilaplacian finrank_space normalizedBallFour
    normalizedBallFour_centered_capped.firstMoment normalized_ball_four_invariant _ he 3
    (hsmall.mono fun n hn x hx =>
      normalized_ball_four_regularized_bilaplacian (by positivity) hn.le hx)
  convert hcurv using 1
  norm_num [ballProfileFour]

theorem ballProfileFour_represents (x : Space) :
    distancePotential normalizedBallFour x = ballProfileFour (‖x‖^2) := by
  change kernelAverage normalizedBallFour (fun w : Space => ‖w‖) x = _
  unfold ballProfileFour
  rw [Real.sqrt_sq (norm_nonneg _)]
  have he : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  exact kernelAverage_radial normalizedBallFour _ continuous_norm (fun h => h)
    normalized_ball_four_invariant (by
      simp [norm_smul, he])

end VarianceDFour
#print axioms VarianceDFour.ballProfileFour_quantitative

namespace VarianceDFour
theorem comparison_excludes_using_high_mean_case {m M A δ v : ℝ}
    (hm : 0 < m) (hmu : m ≤ meanU) (hAl : slopeL ≤ A) (hAu : A ≤ slopeU)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hEq : v = 4/3-m^2 + (2*δ-(M-m)*(M+m)))
    (hHigh : 2/beta-m < M → 4/3-m^2 < v)
    (hBase : M-m < A*δ)
    (hRefined : 638/10000 < δ → M-m < beta*δ) :
    4/3-m^2 < v := by
  obtain ⟨_,hAl0,hb0,_,hPos,hδ0,_,_,_,_,_⟩ := rational_certificate
  have ha : 0 < A := hAl0.trans_le hAl
  have hAu0 := ha.trans_le hAu
  have hsum : 0 < M+m := add_pos_of_nonneg_of_pos hM hm
  by_cases hM0 : M+m ≤ 2/A
  · have h1 := mul_lt_mul_of_pos_right hBase hsum
    have h2 := mul_le_mul_of_nonneg_left hM0 (mul_pos ha hδ).le
    have h3 : (A*δ)*(2/A) = 2*δ := by field_simp [ha.ne']
    linarith [h1.trans_le (h2.trans_eq h3)]
  · have hgap : 2/slopeU-2*meanU < M-m := by
      have hrecip := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ha hAu
      linarith [lt_of_not_ge hM0]
    have hδlarge : 638/10000 < δ := by
      have hAU := mul_le_mul_of_nonneg_right hAu hδ.le
      have hlt := hgap.trans (hBase.trans_le hAU)
      have hdiv := (div_lt_iff₀ hAu0).2 (by simpa only [mul_comm slopeU δ] using hlt)
      exact hδ0.trans hdiv
    by_cases hM1 : M+m ≤ 2/beta
    · have h1 := mul_lt_mul_of_pos_right (hRefined hδlarge) hsum
      have h2 := mul_le_mul_of_nonneg_left hM1 (mul_pos hb0 hδ).le
      have h3 : (beta*δ)*(2/beta) = 2*δ := by field_simp [hb0.ne']
      linarith [h1.trans_le (h2.trans_eq h3)]
    · exact hHigh (by linarith [lt_of_not_ge hM1])


theorem relaxed_high_mean_inequality {m M v : ℝ}
    (hml : meanL ≤ m) (hmu : m ≤ meanU)
    (hM : 2/beta-m < M)
    (hv : (2/(13582/10000:ℝ)^2-1)*M^2 ≤ v) :
    4/3-m^2 < v := by
  obtain ⟨hm0,_,_,_,_,_,_,_,hT,_,hBall⟩ := rational_certificate
  have hC : 0 < 2/(13582/10000:ℝ)^2-1 := by norm_num
  have hMM : 2/beta-meanU < M := by linarith
  have hsM := pow_lt_pow_left₀ hMM hT.le (by decide : (2:ℕ) ≠ 0)
  have hsm := pow_le_pow_left₀ hm0.le hml 2
  have hSC := mul_lt_mul_of_pos_left hsM hC
  have hNum : 1155/10000 <
      (2/(13582/10000:ℝ)^2-1)*(2/beta-meanU)^2 := by
    norm_num [beta,meanU,piL]
  linarith

theorem refined_mean_gap_adequate {δ : ℝ} (hδ : 638/10000 < δ) :
      (46/10000)*δ < (1/32)*(δ/4-1/192) := by linarith
end VarianceDFour

open MeasureTheory Set Metric
namespace VarianceDFour
open VarianceCut VarianceKernelAverage

theorem ballProfileFour_zero : ballProfileFour 0 = 4/5 := by
  unfold ballProfileFour kernelAverage
  simp only [Real.sqrt_zero,zero_smul,zero_sub,norm_neg]
  have h := radial_moment_normalized_ball_four 1
  norm_num at h
  exact h

theorem ballProfileFour_one : ballProfileFour 1 = 2048/(525*Real.pi) := by
  unfold ballProfileFour kernelAverage
  simp only [Real.sqrt_one,one_smul]
  exact normalized_ball_four_boundary_profile

theorem normalized_ball_four_variance_value :
    pairDistanceVariance normalizedBallFour = 4/3-(16384/(4725*Real.pi))^2 := by
  let h := normalizedBallFour_centered_capped
  let _ := h.probability
  unfold pairDistanceVariance
  rw [centered_pair_square _ h.firstMoment h.h₂ h.centered]
  have hQ := radial_moment_normalized_ball_four 2
  norm_num at hQ
  have hM : innerSpaceMean normalizedBallFour normalizedBallFour = 16384/(4725*Real.pi) :=
    normalized_ball_four_pair_mean
  rw [hQ,hM]
  ring

theorem normalized_ball_four_unique_centered_minimizer
    (μ : Measure Space) (hμ : CenteredCappedLaw capFour μ) :
    pairDistanceVariance normalizedBallFour ≤ pairDistanceVariance μ ∧
      (pairDistanceVariance μ = pairDistanceVariance normalizedBallFour ↔ μ = normalizedBallFour) := by
  by_cases heq : μ=normalizedBallFour
  · simp [heq]
  have hν := normalizedBallFour_centered_capped
  let _ := hν.probability
  let _ := hμ.probability
  let _ := normalized_sphere_four_probability
  let m : ℝ := 16384/(4725*Real.pi)
  let M := innerSpaceMean μ μ
  let r := ∫ x : Space, ‖x‖^2 ∂μ
  let δ := r-2/3
  let A := 2*(ballProfileFour 1-ballProfileFour 0)
  let v := pairDistanceVariance μ
  have hm : innerSpaceMean normalizedBallFour normalizedBallFour = m :=
    normalized_ball_four_pair_mean
  have hm0 : 0 < m := by unfold m; positivity
  have hM0 : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hA : A = (9/4)*m-8/5 := by
    unfold A m
    rw [ballProfileFour_one,ballProfileFour_zero]
    ring
  have hml : meanL ≤ m := by
    unfold meanL m piU
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h := Real.pi_lt_d4
    linarith
  have hmu : m ≤ meanU := by
    unfold meanU m piL
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have h := Real.pi_gt_d6
    linarith
  have hAl : slopeL ≤ A := by rw [hA]; unfold slopeL; linarith
  have hAu : A ≤ slopeU := by rw [hA]; unfold slopeU; linarith
  have hEq : v = 4/3-m^2 + (2*δ-(M-m)*(M+m)) := by
    unfold v pairDistanceVariance
    rw [centered_pair_square μ hμ.firstMoment hμ.h₂ hμ.centered]
    change 2*r-M^2 = _
    unfold δ
    ring
  have hcmp := absolute_competing_law_mean_deficit_four μ hμ heq ballProfileFour
    ballProfileFour_represents ballProfileFour_concave ballProfileFour_quantitative
  change 0 < δ ∧ M-innerSpaceMean normalizedBallFour normalizedBallFour < A*δ ∧
    M-innerSpaceMean normalizedBallFour normalizedBallFour < A*δ-(1/32)*(δ/4-1/192) at hcmp
  rw [hm] at hcmp
  obtain ⟨hδ,hBase,hRef⟩ := hcmp
  have hr : 0 < r := by dsimp [δ] at hδ; linarith
  have hSph := variance_lower_from_sphere_reference (by rw [finrank_space]) μ normalizedSphereFour
    hμ.firstMoment hμ.h₂ hμ.centered hr normalized_sphere_four_invariant
    normalized_sphere_four_ae_unit
    (by norm_num : (0:ℝ) < 13582/10000) normalized_sphere_four_pair_mean_bound.le
  change (2/(13582/10000:ℝ)^2-1)*M^2 ≤ v at hSph
  have hMil (hδbig : 638/10000 < δ) : M-m < beta*δ := by
    obtain ⟨_,_,_,_,_,_,_,hnum,_,_,_⟩ := rational_certificate
    have hh := refined_mean_gap_adequate hδbig
    have hbound : (A-46/10000)*δ < beta*δ :=
      mul_lt_mul_of_pos_right (by linarith) hδ
    nlinarith
  have hv := comparison_excludes_using_high_mean_case hm0 hmu hAl hAu hM0 hδ hEq
    (fun hmhi => relaxed_high_mean_inequality hml hmu hmhi hSph) hBase hMil
  have hlt : pairDistanceVariance normalizedBallFour < pairDistanceVariance μ := by
    rw [normalized_ball_four_variance_value]
    exact hv
  exact ⟨hlt.le,⟨fun h => False.elim ((ne_of_lt hlt) h.symm),
    fun h => False.elim (heq h)⟩⟩

end VarianceDFour
#print axioms VarianceDFour.normalized_ball_four_unique_centered_minimizer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour
open VarianceCut
theorem volume_four_ball_pos {r : ℝ} (hr : 0 < r) :
    (volume : Measure Space) (ball 0 r) = ENNReal.ofReal (r^4)*ENNReal.ofReal (Real.pi^2/2) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_space, volume_four_ball_unit]

theorem normalized_four_dilate_map {r : ℝ} (hr : 0 < r) :
    normalizedBallFour.map (fun x : Space => r • x) =
      (ENNReal.ofReal (r^4)⁻¹) • ((capFour • (volume : Measure Space)).restrict (ball 0 r)) := by
  let g (x : Space) := r • x
  let ω := capFour • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' ball (0:Space) r = ball 0 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, g, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h
      exact (mul_lt_mul_iff_of_pos_left hr).mp (by simpa only [mul_one] using h)
    · intro h
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hr).mpr h
  have hscale : ω.map g = (ENNReal.ofReal (r^4)⁻¹) • ω := by
    unfold ω g
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), smul_comm]
  rw [normalized_ball_four_as_restrict]
  change (ω.restrict (ball 0 1)).map g = _
  rw [← Measure.restrict_smul, ← hscale]
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet)]

theorem ballLaw_four_dilate_centeredCap {c : ℝ≥0∞} {α : Measure Space}
    (hα : CenteredCappedLaw c α) {r : ℝ} (hr : 0 < r) :
    CenteredCappedLaw (c*(ENNReal.ofReal (r^4))⁻¹) (α.map (fun x : Space => r • x)) := by
  let _ := hα.probability
  let g (x : Space) := r • x
  have hg : Measurable g := by unfold g; fun_prop
  change CenteredCappedLaw _ (α.map g)
  refine ⟨α.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · have h := Measure.map_mono hα.cap hg
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ENNReal.ofReal_inv_of_pos (pow_pos hr _),
      smul_smul] at h
    exact h
  · exact finite_second_moment_map_positive_smul α hr hα.h₂
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    change (∫ x : Space, r • x ∂α) = 0
    rw [MeasureTheory.integral_smul, hα.centered, smul_zero]


theorem scaled_ball_four_unique_centered_minimizer {c : ℝ≥0∞} {r : ℝ}
    (hr : 0 < r) (hcap : c = capFour*(ENNReal.ofReal (r^4))⁻¹)
    (μ : Measure Space) (hμ : CenteredCappedLaw c μ) :
    let ν := (c • (volume : Measure Space)).restrict (ball 0 r)
    CenteredCappedLaw c ν ∧ pairDistanceVariance ν ≤ pairDistanceVariance μ ∧
      (pairDistanceVariance μ = pairDistanceVariance ν ↔ μ = ν) := by
  let ν := (c • (volume : Measure Space)).restrict (ball 0 r)
  have hνmap : normalizedBallFour.map (fun x : Space => r • x) = ν := by
    rw [normalized_four_dilate_map hr,Measure.restrict_smul,smul_smul,mul_comm,
      ENNReal.ofReal_inv_of_pos (pow_pos hr _),← hcap,← Measure.restrict_smul]
  have hν : CenteredCappedLaw c ν := by
    rw [hcap,← hνmap]
    exact ballLaw_four_dilate_centeredCap normalizedBallFour_centered_capped hr
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  let g (x : Space) := r • x
  let f (x : Space) := r⁻¹ • x
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hfg : f ∘ g = id := by funext x; simp [f,g,smul_smul,inv_mul_cancel₀ hr.ne']
  have hgf : g ∘ f = id := by funext x; simp [f,g,smul_smul,mul_inv_cancel₀ hr.ne']
  have hnormalize : ν.map f = normalizedBallFour := by
    rw [← hνmap,show (fun x : Space => r • x) = g from rfl,Measure.map_map hf hg,
      hfg,Measure.map_id]
  have hc' : c*(ENNReal.ofReal ((r⁻¹)^4))⁻¹ = capFour := by
    rw [hcap,inv_pow,ENNReal.ofReal_inv_of_pos (pow_pos hr _),inv_inv,mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)) ENNReal.ofReal_ne_top,
      mul_one]
  have hμ' : CenteredCappedLaw capFour (μ.map f) := by
    rw [← hc']
    exact ballLaw_four_dilate_centeredCap hμ hr'
  have h := normalized_ball_four_unique_centered_minimizer (μ.map f) hμ'
  rw [← hnormalize] at h
  let _ := hμ.probability
  let _ := hν.probability
  change pairDistanceVariance (ν.map (fun x : Space => r⁻¹ • x)) ≤
    pairDistanceVariance (μ.map (fun x : Space => r⁻¹ • x)) ∧
    (pairDistanceVariance (μ.map (fun x : Space => r⁻¹ • x)) =
      pairDistanceVariance (ν.map (fun x : Space => r⁻¹ • x)) ↔ μ.map f = ν.map f) at h
  rw [pairDistanceVariance_map_positive_smul ν hr',pairDistanceVariance_map_positive_smul μ hr'] at h
  refine ⟨hν, (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr')).mp h.1, ?_⟩
  constructor
  · intro heq
    have he : μ.map f = ν.map f := h.2.mp (congrArg ((r⁻¹)^2 * ·) heq)
    have hh := congrArg (fun a : Measure Space => a.map g) he
    rwa [Measure.map_map hg hf,Measure.map_map hg hf,hgf,Measure.map_id,Measure.map_id] at hh
  · rintro rfl
    rfl

end VarianceDFour
#print axioms VarianceDFour.scaled_ball_four_unique_centered_minimizer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour
open VarianceCut

noncomputable def volumeRadiusFour (v : ℝ≥0∞) : ℝ :=
  Real.sqrt (Real.sqrt (v.toReal/(Real.pi^2/2)))

theorem volume_radius_four_pos {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    0 < volumeRadiusFour v := by
  unfold volumeRadiusFour
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (ENNReal.toReal_pos hv hvt) (by positivity)))

theorem volume_radius_four_pow (v : ℝ≥0∞) :
    (volumeRadiusFour v)^4 = v.toReal/(Real.pi^2/2) := by
  unfold volumeRadiusFour
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

theorem volume_radius_four_vol {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    (volume : Measure Space) (ball 0 (volumeRadiusFour v)) = v := by
  rw [volume_four_ball (volumeRadiusFour v) (by unfold volumeRadiusFour; exact Real.sqrt_nonneg _),
    volume_radius_four_pow,
    mul_div_cancel₀ _ (by positivity : (Real.pi^2/2:ℝ) ≠ 0),ENNReal.ofReal_toReal hvt]

theorem volume_radius_four_cap {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    v⁻¹ = capFour*(ENNReal.ofReal ((volumeRadiusFour v)^4))⁻¹ := by
  have hV0 : ENNReal.ofReal (Real.pi^2/2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  rw [capFour,← ENNReal.mul_inv (Or.inl hV0) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ Real.pi^2/2),
    volume_radius_four_pow,mul_div_cancel₀ _ (by positivity : (Real.pi^2/2:ℝ) ≠ 0),
    ENNReal.ofReal_toReal hvt]

theorem prescribed_volume_ball_four_centered_minimum
    {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (μ : Measure Space) (hμ : CenteredCappedLaw v⁻¹ μ) :
    let ν := (v⁻¹ • (volume : Measure Space)).restrict (ball 0 (volumeRadiusFour v))
    CenteredCappedLaw v⁻¹ ν ∧ pairDistanceVariance ν ≤ pairDistanceVariance μ ∧
      (pairDistanceVariance μ = pairDistanceVariance ν ↔ μ = ν) :=
  scaled_ball_four_unique_centered_minimizer
    (volume_radius_four_pos hv hvt) (volume_radius_four_cap hvt) μ hμ

theorem volume_radius_four_squared (v : ℝ≥0∞) :
    (volumeRadiusFour v)^2 = Real.sqrt (v.toReal/(Real.pi^2/2)) := by
  unfold volumeRadiusFour
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem normalized_four_ball_fixed_volume_variance {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    pairDistanceVariance ((v⁻¹ • (volume : Measure Space)).restrict (ball 0 (volumeRadiusFour v))) =
      (4/3-(16384/(4725*Real.pi))^2)*Real.sqrt (v.toReal/(Real.pi^2/2)) := by
  let r := volumeRadiusFour v
  have hr := volume_radius_four_pos hv hvt
  have hmap : normalizedBallFour.map (fun z : Space => r • z) =
      (v⁻¹ • (volume : Measure Space)).restrict (ball 0 r) := by
    rw [normalized_four_dilate_map hr,Measure.restrict_smul,smul_smul,mul_comm,
      ENNReal.ofReal_inv_of_pos (pow_pos hr _),← volume_radius_four_cap hvt,← Measure.restrict_smul]
  let _ := normalized_ball_four_probability
  change pairDistanceVariance ((v⁻¹ • (volume : Measure Space)).restrict (ball 0 r)) = _
  rw [← hmap,pairDistanceVariance_map_positive_smul normalizedBallFour hr,
    normalized_ball_four_variance_value,show r^2 = _ from volume_radius_four_squared v]
  ring

end VarianceDFour
#print axioms VarianceDFour.prescribed_volume_ball_four_centered_minimum

open MeasureTheory Set Metric
open scoped ENNReal
namespace DistanceVarianceSet
open VarianceDFour VarianceCut

theorem positive_volume_four_ball_is_competitor {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (z : Space) :
    SetCompetitor v (ball z (volumeRadiusFour v)) := by
  let S := ball z (volumeRadiusFour v)
  let σ := uniformOn v S
  have hVS : (volume : Measure Space) S = v := by
    rw [show S = ball z (volumeRadiusFour v) from rfl, Measure.addHaar_ball_center volume z,
      volume_radius_four_vol hvt]
  let _ := uniformOn_probability v S hv hvt hVS
  have hae : ∀ᵐ x ∂σ, x ∈ S := by
    unfold σ uniformOn
    exact ae_restrict_mem isOpen_ball.measurableSet
  refine ⟨isOpen_ball.measurableSet,hVS,?_⟩
  apply (integrable_const ((2*volumeRadiusFour v)^2 : ℝ)).mono' (by fun_prop)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae,
    measurePreserving_snd.quasiMeasurePreserving.ae hae] with p hp hq
  have hB : ‖p.1-p.2‖ ≤ 2*volumeRadiusFour v := by
    have h := dist_triangle p.1 z p.2
    rw [dist_comm z p.2] at h
    rw [← dist_eq_norm]
    exact h.trans (by linarith [mem_ball.mp hp,mem_ball.mp hq])
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

theorem prescribed_volume_four_ball_sharp_shape {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set Space) (hS : MeasurableSet S) (hSV : (volume : Measure Space) S = v) :
    let C := ENNReal.ofReal ((4/3-(16384/(4725*Real.pi))^2)*Real.sqrt (v.toReal/(Real.pi^2/2)))
    C ≤ pairEvariance (uniformOn v S) ∧
      (pairEvariance (uniformOn v S) = C ↔
        ∃ z : Space, S =ᵐ[(volume : Measure Space)] ball z (volumeRadiusFour v)) := by
  let C := ENNReal.ofReal ((4/3-(16384/(4725*Real.pi))^2)*Real.sqrt (v.toReal/(Real.pi^2/2)))
  let r := volumeRadiusFour v
  let B := ball (0:Space) r
  let ballLaw := uniformOn v B
  let α := uniformOn v S
  have hBC : SetCompetitor v B := positive_volume_four_ball_is_competitor hv hvt 0
  let _ := uniformOn_probability v B hv hvt hBC.2.1
  let _ := uniformOn_probability v S hv hvt hSV
  have hballLaw : pairEvariance ballLaw = C := by
    rw [pairEvariance_eq, if_pos hBC.2.2]
    congr 1
    exact normalized_four_ball_fixed_volume_variance hv hvt
  have hconverse : (∃ z : Space, S =ᵐ[(volume : Measure Space)] ball z r) →
      pairEvariance α = C := by
    rintro ⟨z,hz⟩
    let T := ball z r
    have hTC := positive_volume_four_ball_is_competitor hv hvt z
    let _ := uniformOn_probability v T hv hvt hTC.2.1
    have hα : α = uniformOn v T := by
      unfold α uniformOn
      rw [Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_congr_set hz]
    rw [hα,pairEvariance_eq,if_pos hTC.2.2]
    rw [← hballLaw,pairEvariance_eq,if_pos hBC.2.2]
    have ht : T = (fun x : Space => x-z) ⁻¹' B := by
      ext x
      simp [T,B,mem_ball,dist_eq_norm]
    rw [ht,← uniformOn_translate v B z,variance_map_add]
  by_cases hf : Integrable (fun x : Space × Space => ‖x.1-x.2‖^2) (α.prod α)
  · let z := ∫ x : Space, x ∂α
    let β := α.map (fun x : Space => x + -z)
    have hbC := recenter_cap v⁻¹ α (uniformOn_cap v S) ((second_iff_pair_second α).mpr hf)
    change CappedCentered v⁻¹ β at hbC
    have hbC' : CenteredCappedLaw v⁻¹ β :=
      ⟨hbC.probability,hbC.cap,hbC.second,hbC.centered⟩
    have hvβ : pairVariance β = pairVariance α := variance_map_add α (-z)
    have hmin := prescribed_volume_ball_four_centered_minimum hv hvt β hbC'
    change CenteredCappedLaw v⁻¹ ballLaw ∧ pairVariance ballLaw ≤ pairVariance β ∧
      (pairVariance β = pairVariance ballLaw ↔ β = ballLaw) at hmin
    change C ≤ pairEvariance α ∧ (pairEvariance α = C ↔ _)
    rw [← hballLaw,pairEvariance_eq (μ:=ballLaw),if_pos hBC.2.2,pairEvariance_eq (μ:=α),if_pos hf,← hvβ]
    refine ⟨ENNReal.ofReal_le_ofReal hmin.2.1, ?_⟩
    constructor
    · intro he
      let _ := hbC.probability
      have hbq := ((second_iff_pair_second β).mp hbC.second)
      have he' := (ENNReal.ofReal_eq_ofReal_iff (pairVariance_nonneg β hbq)
        (pairVariance_nonneg ballLaw hBC.2.2)).mp he
      have hBLaw : β = ballLaw := hmin.2.2.mp he'
      have hScenter : ((fun x : Space => x-(-z)) ⁻¹' S) =ᵐ[(volume : Measure Space)] B := by
        apply uniformOn_same_law_ae v hvt ((by fun_prop : Measurable (fun x : Space => x-(-z))) hS)
          isOpen_ball.measurableSet
        exact (uniformOn_translate v S (-z)).symm.trans hBLaw
      have hp : MeasurePreserving (fun x : Space => x+(-z)) volume volume :=
        measurePreserving_add_right volume (-z)
      refine ⟨z,?_⟩
      filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually hScenter] with x hx
      change (x+(-z)-(-z) ∈ S) = (x+(-z) ∈ B) at hx
      change (x ∈ S) = (x ∈ ball z r)
      rw [add_sub_cancel_right] at hx
      have hball : (x+(-z) ∈ B) ↔ x ∈ ball z r := by
        simp [B,mem_ball,dist_eq_norm,sub_eq_add_neg]
      rw [hball] at hx
      exact hx
    · intro h
      have hh := hconverse h
      rw [← hballLaw,pairEvariance_eq (μ:=ballLaw),if_pos hBC.2.2,pairEvariance_eq (μ:=α),if_pos hf,← hvβ] at hh
      exact hh
  · have htop : pairEvariance α = ∞ := by rw [pairEvariance_eq,if_neg hf]
    change C ≤ pairEvariance α ∧ (pairEvariance α = C ↔ _)
    refine ⟨(by rw [htop]; exact le_top),⟨fun h => False.elim ?_, hconverse⟩⟩
    rw [htop] at h
    exact ENNReal.ofReal_ne_top h.symm

end DistanceVarianceSet

open MeasureTheory Set Metric
open scoped ENNReal
namespace DistanceVarianceSet
open VarianceDFour

noncomputable def sharpConstantFour : ℝ :=
  (4/3-(16384/(4725*Real.pi))^2)*(Real.sqrt 2/Real.pi)

theorem explicit_sharp_evariance_four {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set Space) (hS : MeasurableSet S) (hSV : (volume : Measure Space) S = v) :
    let C := ENNReal.ofReal (sharpConstantFour*Real.sqrt v.toReal)
    C ≤ pairEvariance (uniformOn v S) ∧
      (pairEvariance (uniformOn v S) = C ↔
        ∃ z : Space, S =ᵐ[(volume : Measure Space)] ball z (volumeRadiusFour v)) := by
  have h := prescribed_volume_four_ball_sharp_shape hv hvt S hS hSV
  dsimp only at h ⊢
  have hs : Real.sqrt (v.toReal/(Real.pi^2/2)) =
      (Real.sqrt 2/Real.pi)*Real.sqrt v.toReal := by
    rw [Real.sqrt_div ENNReal.toReal_nonneg,
      Real.sqrt_div (sq_nonneg Real.pi),Real.sqrt_sq Real.pi_pos.le]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne']
  rw [hs, ← mul_assoc] at h
  exact h

end DistanceVarianceSet
#print axioms DistanceVarianceSet.explicit_sharp_evariance_four
