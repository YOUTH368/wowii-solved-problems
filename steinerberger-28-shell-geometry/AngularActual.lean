import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped Topology Filter Interval

namespace GenericAngularODE

noncomputable section

def q (r z : ℝ) : ℝ := 1 + r ^ 2 - 2 * r * z

def w (p z : ℝ) : ℝ := (1 - z ^ 2) ^ p

def flux (p r z : ℝ) : ℝ := w (p + 1) z * q r z ^ (-1 / 2 : ℝ)

def k₀ (p r z : ℝ) : ℝ := w p z * q r z ^ (-1 / 2 : ℝ)

def k₁ (p r z : ℝ) : ℝ := w p z * (r - z) * q r z ^ (-1 / 2 : ℝ)

def k₂ (p r z : ℝ) : ℝ := w (p + 1) z * q r z ^ (-3 / 2 : ℝ)

def kz (p r z : ℝ) : ℝ := w p z * z * q r z ^ (-1 / 2 : ℝ)

def ka (p r z : ℝ) : ℝ := w p z * q r z ^ (1 / 2 : ℝ)

private theorem q_pos {r z : ℝ} (hr : r ∈ Ioo (-1) 1) (hz : z ∈ Icc (-1) 1) :
    0 < q r z := by
  have hza : |z| ≤ 1 := abs_le.mpr hz
  have hra : |r| < 1 := abs_lt.mpr hr
  have hm : r * z ≤ |r| := (le_abs_self (r * z)).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) hza)
  have hsq : 0 < (1 - |r|) ^ 2 := sq_pos_of_ne_zero (by linarith)
  unfold q
  nlinarith [sq_abs r]

private theorem w_cont (p : ℝ) (hp : 0 ≤ p) : Continuous (w p) :=
  (Real.continuous_rpow_const hp).comp (by fun_prop)

private theorem qpow_cont {r : ℝ} (hr : r ∈ Ioo (-1) 1) (a : ℝ) :
    ContinuousOn (fun z => q r z ^ a) (Icc (-1) 1) := by
  intro z hz
  exact (Real.continuousAt_rpow_const (q r z) a (Or.inl (q_pos hr hz).ne')).comp_continuousWithinAt
    (show ContinuousAt (q r) z by unfold q; fun_prop).continuousWithinAt

private theorem hasDerivAt_flux {p r z : ℝ} (hr : r ∈ Ioo (-1) 1) (hz : z ∈ Ioo (-1) 1) :
    HasDerivAt (flux p r) (r * k₂ p r z - (2 * p + 2) * kz p r z) z := by
  have hq : 0 < q r z := q_pos hr ⟨hz.1.le, hz.2.le⟩
  have hm : 0 < 1 - z := by linarith [hz.2]
  have hp : 0 < 1 + z := by linarith [hz.1]
  have hw : 0 < 1 - z ^ 2 := by nlinarith [mul_pos hm hp]
  have dw : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * z) z := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    apply ((hasDerivAt_const z (1 : ℝ)).sub h2).congr_deriv
    ring
  have dq : HasDerivAt (q r) (-2 * r) z := by
    have hh := (hasDerivAt_const z (1 + r ^ 2)).sub ((hasDerivAt_id z).const_mul (2 * r))
    rw [show (0 : ℝ) - (2 * r) * 1 = -2 * r by ring] at hh
    exact hh
  have dhw := dw.rpow_const (p := p + 1) (Or.inl hw.ne')
  have dhq := dq.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hq.ne')
  rw [show p + 1 - 1 = p by ring] at dhw
  rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring] at dhq
  have hh := dhw.mul dhq
  change HasDerivAt (flux p r) _ z at hh
  convert! hh using 1
  unfold k₂ kz w
  ring

/-- The endpoint identity from weighted Euler integration by parts. -/
theorem angular_ibp {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    r * (∫ z in (-1 : ℝ)..1, k₂ p r z) =
      (2 * p + 2) * (∫ z in (-1 : ℝ)..1, kz p r z) := by
  have hf : ContinuousOn (flux p r) (Icc (-1) 1) :=
    (w_cont _ (by linarith)).continuousOn.mul (qpow_cont hr (-1 / 2))
  have h₂ : ContinuousOn (k₂ p r) (Icc (-1) 1) :=
    (w_cont _ (by linarith)).continuousOn.mul (qpow_cont hr (-3 / 2))
  have hz : ContinuousOn (kz p r) (Icc (-1) 1) :=
    ((w_cont _ hp).mul continuous_id).continuousOn.mul (qpow_cont hr (-1 / 2))
  have i₂ := h₂.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have iz := hz.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hf (fun _ hz' => hasDerivAt_flux hr hz')
    (i₂.const_mul r |>.sub (iz.const_mul (2 * p + 2)))
  rw [intervalIntegral.integral_sub (i₂.const_mul r) (iz.const_mul (2 * p + 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
  have hp' : p + 1 ≠ 0 := by linarith
  have he : flux p r 1 = 0 := by
    simp [flux, w, Real.zero_rpow hp']
  have he' : flux p r (-1) = 0 := by
    norm_num [flux, w, Real.zero_rpow hp']
  rw [he, he', sub_zero] at hh
  exact sub_eq_zero.mp hh

#print axioms angular_ibp


def A (p r : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, ka p r z

def A₁ (p r : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, k₁ p r z

def A₂ (p r : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, k₂ p r z

private theorem k₀_cont {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    ContinuousOn (k₀ p r) (Icc (-1) 1) :=
  (w_cont _ hp).continuousOn.mul (qpow_cont hr (-1 / 2))

private theorem k₁_cont {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    ContinuousOn (k₁ p r) (Icc (-1) 1) :=
  ((w_cont _ hp).mul (continuous_const.sub continuous_id)).continuousOn.mul (qpow_cont hr (-1 / 2))

private theorem ka_cont {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    ContinuousOn (ka p r) (Icc (-1) 1) :=
  (w_cont _ hp).continuousOn.mul (qpow_cont hr (1 / 2))

private theorem k₂_cont {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    ContinuousOn (k₂ p r) (Icc (-1) 1) :=
  (w_cont _ (by linarith)).continuousOn.mul (qpow_cont hr (-3 / 2))

private theorem kz_cont {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    ContinuousOn (kz p r) (Icc (-1) 1) :=
  ((w_cont _ hp).mul continuous_id).continuousOn.mul (qpow_cont hr (-1 / 2))

/-- The weighted angular integral and its two differential kernels obey the ODE. -/
theorem angular_ode_kernels {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    (1 - r ^ 2) * (r * A₂ p r) + (2 * p + 2) * (1 + r ^ 2) * A₁ p r
      - (2 * p + 2) * r * A p r = 0 := by
  let B := ∫ z in (-1 : ℝ)..1, k₀ p r z
  let Z := ∫ z in (-1 : ℝ)..1, kz p r z
  have i₁ := (k₁_cont hp hr).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have i₀ := (k₀_cont hp hr).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have ia := (ka_cont hp hr).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have iz := (kz_cont hp hr).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have h₁ : r * B = A₁ p r + Z := by
    unfold B A₁ Z
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i₁ iz]
    apply intervalIntegral.integral_congr
    intro z _
    unfold k₀ k₁ kz
    ring
  have h₂ : 2 * r * A₁ p r = A p r + (r ^ 2 - 1) * B := by
    unfold A A₁ B
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ia (i₀.const_mul (r ^ 2 - 1))]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hq := q_pos hr hz
    simp only [k₁, ka, k₀]
    rw [show q r z ^ (1 / 2 : ℝ) = q r z ^ (-1 / 2 : ℝ) * q r z by
      rw [← Real.rpow_add_one hq.ne']
      congr 1
      norm_num]
    unfold q
    ring
  have h := angular_ibp hp hr
  change r * A₂ p r = (2 * p + 2) * Z at h
  calc
    _ = (2 * p + 2) * r * ((1 - r ^ 2) * B + 2 * r * A₁ p r - A p r) := by
      rw [h, show Z = r * B - A₁ p r by linarith]
      ring
    _ = 0 := by rw [h₂]; ring

private theorem hasDerivAt_q {r z : ℝ} : HasDerivAt (fun x => q x z) (2 * (r - z)) r := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hm : HasDerivAt (fun x : ℝ => 2 * z * x) (2 * z) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * z)
  have hh := (((hasDerivAt_const r (1 : ℝ)).add h2).sub hm).congr_deriv
    (show (0 : ℝ) + 2 * r - 2 * z = 2 * (r - z) by ring)
  have hfun : (fun y : ℝ => 1 + y ^ 2 - 2 * z * y) = fun y => q y z := by
    funext y
    unfold q
    ring
  change HasDerivAt (fun y : ℝ => 1 + y ^ 2 - 2 * z * y) _ _ at hh
  rwa [hfun] at hh

private theorem hasDerivAt_ka {p r z : ℝ} (hr : r ∈ Ioo (-1) 1) (hz : z ∈ Icc (-1) 1) :
    HasDerivAt (fun x => ka p x z) (k₁ p r z) r := by
  have hq := q_pos hr hz
  have hh := (hasDerivAt_q (r := r) (z := z)).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hq.ne')
  have hs := hh.const_mul (w p z)
  change HasDerivAt (fun x => ka p x z) _ r at hs
  rw [show w p z * (2 * (r - z) * (1 / 2 : ℝ) * q r z ^ (1 / 2 - 1 : ℝ)) =
      k₁ p r z by
    unfold k₁
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    ring] at hs
  exact hs

private theorem hasDerivAt_k₁ {p r z : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1)
    (hz : z ∈ Icc (-1) 1) : HasDerivAt (fun x => k₁ p x z) (k₂ p r z) r := by
  have hq := q_pos hr hz
  have hb : 0 ≤ 1 - z ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith [hz.2])
      (show 0 ≤ 1 + z by linarith [hz.1])]
  have dh := (hasDerivAt_q (r := r) (z := z)).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hq.ne')
  have hh := (((hasDerivAt_id r).sub_const z).mul dh).const_mul (w p z)
  simp only [Pi.mul_apply, id_eq, one_mul, ← mul_assoc] at hh
  change HasDerivAt (fun y => k₁ p y z) _ r at hh
  convert! hh using 1
  unfold k₂
  rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num,
    show q r z ^ (-1 / 2 : ℝ) = q r z ^ (-3 / 2 : ℝ) * q r z by
      rw [← Real.rpow_add_one hq.ne']
      congr 1
      norm_num]
  unfold w
  rw [Real.rpow_add_one' hb (by linarith : p + 1 ≠ 0)]
  unfold q
  ring

private theorem rect_qpow_cont (a : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ => q x.1 x.2 ^ a) (Ioo (-1) 1 ×ˢ Icc (-1) 1) := by
  intro x hx
  have hi : ContinuousAt (fun y : ℝ × ℝ => q y.1 y.2) x := by unfold q; fun_prop
  change ContinuousWithinAt ((fun y : ℝ => y ^ a) ∘ (fun y : ℝ × ℝ => q y.1 y.2)) _ x
  exact (Real.continuousAt_rpow_const _ a (Or.inl (q_pos hx.1 hx.2).ne')).comp_continuousWithinAt
    (f := fun y : ℝ × ℝ => q y.1 y.2) hi.continuousWithinAt

private theorem rect_k₁_cont {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun x : ℝ × ℝ => k₁ p x.1 x.2) (Ioo (-1) 1 ×ˢ Icc (-1) 1) :=
  (((w_cont _ hp).comp continuous_snd).mul (continuous_fst.sub continuous_snd)).continuousOn.mul
    (rect_qpow_cont (-1 / 2))

private theorem rect_k₂_cont {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun x : ℝ × ℝ => k₂ p x.1 x.2) (Ioo (-1) 1 ×ˢ Icc (-1) 1) :=
  ((w_cont _ (by linarith)).comp continuous_snd).continuousOn.mul (rect_qpow_cont (-3 / 2))

private theorem param_interval_deriv {F G : ℝ → ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (-1) 1)
    (hF : ∀ x ∈ Ioo (-1) 1, ContinuousOn (F x) (Icc (-1) 1))
    (hG : ∀ x ∈ Ioo (-1) 1, ContinuousOn (G x) (Icc (-1) 1))
    (hGc : ContinuousOn (fun x : ℝ × ℝ => G x.1 x.2) (Ioo (-1) 1 ×ˢ Icc (-1) 1))
    (hD : ∀ x ∈ Ioo (-1) 1, ∀ z ∈ Icc (-1) 1, HasDerivAt (fun w => F w z) (G x z) x) :
    HasDerivAt (fun x => ∫ z in (-1 : ℝ)..1, F x z) (∫ z in (-1 : ℝ)..1, G r z) r := by
  let s := Icc ((r - 1) / 2) ((r + 1) / 2)
  have hss : s ⊆ Ioo (-1) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1, hr.1], by linarith [hx.2, hr.2]⟩
  have hs : s ∈ 𝓝 r := Icc_mem_nhds (show (r - 1) / 2 < r by linarith [hr.1]) (show r < (r + 1) / 2 by linarith [hr.2])
  have hK : IsCompact (s ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (continuous_norm.comp_continuousOn (hGc.mono (prod_mono hss Subset.rfl)))
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hI : uIoc (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) hs
    ?_ ((hF _ hr).intervalIntegrable_of_Icc (μ := volume) hab)
    (((hG _ hr).intervalIntegrable_of_Icc (μ := volume) hab).aestronglyMeasurable_restrict_uIoc)
    (bound := fun _ => B) ?_ (continuous_const.intervalIntegrable _ _) ?_).2
  · filter_upwards [hs] with x hx
    exact ((hF _ (hss hx)).intervalIntegrable_of_Icc (μ := volume) hab).aestronglyMeasurable_restrict_uIoc
  · exact Filter.Eventually.of_forall fun z hz x hx => hB ⟨(x, z), ⟨hx, hI hz⟩, rfl⟩
  · exact Filter.Eventually.of_forall fun z hz x hx => hD x (hss hx) z (hI hz)

/-- First derivative of the actual (unnormalized) weighted angular integral. -/
theorem angular_hasDerivAt_A {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    HasDerivAt (A p) (A₁ p r) r :=
  param_interval_deriv hr (fun _ hx => ka_cont hp hx) (fun _ hx => k₁_cont hp hx)
    (rect_k₁_cont hp) (fun _ hx _ hz => hasDerivAt_ka hx hz)

/-- Second derivative, expressed via the shifted-weight kernel. -/
theorem angular_hasDerivAt_A₁ {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    HasDerivAt (A₁ p) (A₂ p r) r :=
  param_interval_deriv hr (fun _ hx => k₁_cont hp hx) (fun _ hx => k₂_cont hp hx)
    (rect_k₂_cont hp) (fun _ hx _ hz => hasDerivAt_k₁ hp hx hz)

open Filter in
/-- The ODE holds for actual derivatives of the Lebesgue angular integral. -/
theorem angular_ode {p r : ℝ} (hp : 0 ≤ p) (hr : r ∈ Ioo (-1) 1) :
    (1 - r ^ 2) * (r * deriv (deriv (A p)) r)
      + (2 * p + 2) * (1 + r ^ 2) * deriv (A p) r - (2 * p + 2) * r * A p r = 0 := by
  have hEq : deriv (A p) =ᶠ[𝓝 r] A₁ p := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using (angular_hasDerivAt_A hp hx).deriv
  rw [hEq.deriv_eq, (angular_hasDerivAt_A hp hr).deriv, (angular_hasDerivAt_A₁ hp hr).deriv]
  exact angular_ode_kernels hp hr

#print axioms angular_ode_kernels
#print axioms angular_hasDerivAt_A
#print axioms angular_hasDerivAt_A₁
#print axioms angular_ode

end
end GenericAngularODE
