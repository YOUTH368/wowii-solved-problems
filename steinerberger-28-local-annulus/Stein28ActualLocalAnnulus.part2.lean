  simp only [one_pow, zero_pow (show d + 1 + 1 ≠ 0 by omega), sub_zero,
    Nat.cast_add, Nat.cast_one, nsmul_eq_mul, smul_eq_mul]
  change (d : ℝ) * (μ.real (ball 0 1) * (1 / ((d : ℝ) + 1 + 1))) = _
  have hd'' : (d : ℝ) + 1 + 1 = (d : ℝ) + 2 := by ring
  rw [hd'']
  field_simp
  simp only [d]
  ring

#print axioms unit_ball_norm_sq_integral

end Stein28BallMoment

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal

namespace Stein28ActualMargin

variable {X : Type*} [MeasurableSpace X]

/-- Scalar Jensen for squaring, proved by integrating the nonnegative
squared deviation. -/
theorem jensen_square (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have hpoint (x : X) : 0 ≤ f x^2 - (2*a)*f x + a^2 := by nlinarith [sq_nonneg (f x-a)]
  have H := integral_nonneg_of_ae (μ := μ) (Filter.Eventually.of_forall hpoint)
  have hadd := integral_add (h2.sub (hf.const_mul (2*a))) (integrable_const (a^2))
  have hsub := integral_sub h2 (hf.const_mul (2*a))
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const] at H
  simp only [probReal_univ, one_smul] at H
  change a^2 ≤ _
  change 0 ≤ (∫ x, f x^2 ∂μ) - (2*a)*a + a^2 at H
  nlinarith only [H]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The canonical uniform probability law in the Euclidean unit ball. -/
noncomputable def ballProb (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (volume (ball (0 : E) 1))⁻¹ • volume.restrict (ball (0 : E) 1)

omit [Nontrivial E] in
theorem ball_volume_real_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne

instance ballProb_isProbability : IsProbabilityMeasure (ballProb E) :=
  ⟨by
    rw [ballProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne⟩

omit [Nontrivial E] in
theorem integral_ballProb (f : E → ℝ) :
    (∫ y, f y ∂ballProb E) =
      ((volume : Measure E).real (ball (0 : E) 1))⁻¹ * ∫ y in ball (0 : E) 1, f y := by
  rw [ballProb, integral_smul_measure, ENNReal.toReal_inv, measureReal_def, smul_eq_mul]

theorem integral_ballProb_norm_sq :
    (∫ y, ‖y‖^2 ∂ballProb E) = (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ)+2) := by
  rw [integral_ballProb, Stein28BallMoment.unit_ball_norm_sq_integral]
  have hv : (volume : Measure E).real (ball (0 : E) 1) ≠ 0 := ne_of_gt ball_volume_real_pos
  have hd : (Module.finrank ℝ E : ℝ) + 2 ≠ 0 := by positivity
  field_simp

omit [Nontrivial E] in
theorem integral_ballProb_inner_eq_zero (e : E) :
    (∫ y, ⟪e,y⟫ ∂ballProb E) = 0 := by
  rw [integral_ballProb]
  have h := Stein28BoundaryOfBall.translated_ball_integral (volume : Measure E) 0
      (fun y : E => ⟪e,y⟫)
  simp only [zero_sub, inner_neg_right, integral_neg] at h
  have hz : (∫ y in ball (0 : E) 1, ⟪e,y⟫) = 0 := by linarith
  rw [hz, mul_zero]

omit [Nontrivial E] in
theorem ballProb_integrable_of_continuous (f : E → ℝ) (hf : Continuous f) :
    Integrable f (ballProb E) := by
  have hi : IntegrableOn f (ball (0 : E) 1) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set ball_subset_closedBall
  rw [ballProb]
  exact hi.smul_measure (by
    exact ENNReal.inv_ne_top.mpr (measure_ball_pos _ _ zero_lt_one).ne')

/-- Jensen's upper bound on the square of the boundary potential. -/
theorem boundary_potential_sq_bound {e : E} (he : ‖e‖ = 1) :
    (((Module.finrank ℝ E : ℝ) + 2) * (∫ y, ‖e-y‖ ∂ballProb E)^2)
      ≤ 2 * ((Module.finrank ℝ E : ℝ)+1) := by
  let d := Module.finrank ℝ E
  have hi := ballProb_integrable_of_continuous (fun y => ‖e-y‖) (by fun_prop)
  have hi2 := ballProb_integrable_of_continuous (fun y => ‖e-y‖^2) (by fun_prop)
  have hin := ballProb_integrable_of_continuous (fun y => ⟪e,y⟫) (by fun_prop)
  have hnorm := ballProb_integrable_of_continuous (fun y : E => ‖y‖^2) (by fun_prop)
  have hu2 : (∫ y, ‖e-y‖^2 ∂ballProb E) = 1 + (d : ℝ)/((d : ℝ)+2) := by
    simp_rw [norm_sub_sq_real, he, one_pow]
    have hadd := integral_add ((integrable_const (1 : ℝ)).sub (hin.const_mul 2)) hnorm
    have hsub := integral_sub (integrable_const (1 : ℝ)) (hin.const_mul 2)
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_ballProb_inner_eq_zero,
      integral_ballProb_norm_sq]
    ring
  have hB := jensen_square (ballProb E) (fun y => ‖e-y‖) hi hi2
  rw [hu2] at hB
  have hd : 0 < (d : ℝ) + 2 := by positivity
  have hs := mul_le_mul_of_nonneg_left hB hd.le
  have heval : ((d : ℝ)+2) * (1 + (d : ℝ)/((d : ℝ)+2)) = 2 * ((d : ℝ)+1) := by
    field_simp
    ring
  rw [heval] at hs
  exact hs

#print axioms jensen_square
#print axioms boundary_potential_sq_bound

end Stein28ActualMargin

/-! # Scalar and transport components of annular local variance stability

These lemmas do not, by themselves, establish a local stability theorem for the
Euclidean ball. The signed perturbation is represented by its positive and
negative parts. The bounds on the radial potential and the distance-energy
difference are explicit hypotheses.
-/

open MeasureTheory

namespace Stein28AnnularTransport

/-- A strict numerical margin for the estimate at the boundary of the ball. -/
theorem boundary_margin (d m u : ℝ) (hd : 2 ≤ d)
    (hmu : m * u ≤ 8 * d^4 / ((d+1) * (4*d^2-1) * (2*d-1))) :
    m * u < 1 := by
  have hd2 : 0 ≤ d - 2 := sub_nonneg.mpr hd
  have hd3 : 0 < 4*d^3 - 6*d^2 - d + 1 := by
    nlinarith [sq_nonneg (d-2), mul_nonneg hd2 (sq_nonneg (d-2))]
  have h₁ : 0 < d+1 := by linarith
  have h₂ : 0 < 4*d^2-1 := by nlinarith [sq_nonneg (d-2)]
  have h₃ : 0 < 2*d-1 := by linarith
  have hh := mul_pos (mul_pos h₁ h₂) h₃
  apply lt_of_le_of_lt hmu
  apply (div_lt_iff₀ hh).2
  nlinarith only [hd3]

/-- A simpler boundary margin using only the bulk second moment. The first
two identities come from polar coordinates at the ball center and at a
boundary point, respectively; no spherical distance formula is required. -/
theorem boundary_margin_bulk (d U m u : ℝ) (hd : 0 < d)
    (hm : (2*d+1)*m = 2*d*U) (hu : 2*d*u = (d+1)*U)
    (hU : (d+2)*U^2 ≤ 2*(d+1)) :
    m * u < 1 := by
  have hdp : 0 < d + 2 := by linarith
  have hdq : 0 < 2*d + 1 := by linarith
  have hd2 : 0 < 2*d := by linarith
  have hdk : 0 < d+1 := by linarith
  have hid : (2*d+1)*(m*u) = (d+1)*U^2 := by
    apply mul_left_cancel₀ (ne_of_gt hd2)
    calc
      (2*d) * ((2*d+1)*(m*u)) = ((2*d+1)*m) * ((2*d)*u) := by ring
      _ = (2*d) * ((d+1)*U^2) := by rw [hm, hu]; ring
  have hbound := mul_le_mul_of_nonneg_left hU (le_of_lt hdk)
  have hb' : ((d+2)*(2*d+1)) * (m*u) ≤ 2*(d+1)^2 := by
    calc
      ((d+2)*(2*d+1)) * (m*u) = (d+2)*((2*d+1)*(m*u)) := by ring
      _ = (d+1)*((d+2)*U^2) := by rw [hid]; ring
      _ ≤ 2*(d+1)^2 := by nlinarith only [hbound]
  apply (mul_lt_mul_iff_right₀ (mul_pos hdp hdq)).1
  nlinarith only [hb', hd]

variable {X : Type*} [MeasurableSpace X]

/-- The signed second-moment surplus, written with two positive measures,
so that it can be bounded without a signed integral API. -/
noncomputable def surplus (r : X → ℝ) (add remove : Measure X) : ℝ :=
  (∫ x, r x ^ 2 - 1 ∂add) + ∫ x, 1 - r x ^ 2 ∂remove

/-- On the outer addition and the inner removal, a one-sided potential
bound integrates in the right direction. No symmetry of either part is used. -/
theorem potential_transport (r U : X → ℝ) (add remove : Measure X) (k : ℝ)
    (hadd_r : Integrable (fun x => r x ^ 2 - 1) add)
    (hrem_r : Integrable (fun x => 1 - r x ^ 2) remove)
    (hadd_U : Integrable U add) (hrem_U : Integrable U remove)
    (hadd : ∀ᵐ x ∂add, 2 * U x ≤ k * (r x ^ 2 - 1))
    (hrem : ∀ᵐ x ∂remove, 2 * (-U x) ≤ k * (1 - r x ^ 2)) :
    2 * ((∫ x, U x ∂add) - ∫ x, U x ∂remove) ≤ k * surplus r add remove := by
  have ha := integral_mono_ae (hadd_U.const_mul 2) (hadd_r.const_mul k) hadd
  have hb := integral_mono_ae (hrem_U.neg.const_mul 2) (hrem_r.const_mul k) hrem
  simp only [integral_const_mul] at ha hb
  rw [show (-U) = (fun x => - U x) from rfl, integral_neg] at hb
  unfold surplus
  nlinarith only [ha, hb]

/-- If the entire change is confined to an annulus of thickness parameter
`δ ≤ 1/2`, the second-moment surplus is nonnegative and at most `5 * δ`.
Each of the two parts is assumed to carry mass at most one. -/
theorem surplus_le (r : X → ℝ) (add remove : Measure X) [IsFiniteMeasure add]
    [IsFiniteMeasure remove] (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hma : add.real Set.univ ≤ 1) (hmr : remove.real Set.univ ≤ 1)
    (ha : ∀ᵐ x ∂add, 1 ≤ r x ∧ r x ≤ 1 + δ)
    (hr : ∀ᵐ x ∂remove, 1 - δ ≤ r x ∧ r x ≤ 1)
    (hia : Integrable (fun x => r x ^ 2 - 1) add)
    (hir : Integrable (fun x => 1 - r x ^ 2) remove) :
    0 ≤ surplus r add remove ∧ surplus r add remove ≤ 5 * δ := by
  have h0a : ∀ᵐ x ∂add, 0 ≤ r x ^ 2 - 1 := by
    filter_upwards [ha] with x hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (show 0 ≤ r x + 1 by linarith [hx.1])]
  have h0r : ∀ᵐ x ∂remove, 0 ≤ 1 - r x ^ 2 := by
    filter_upwards [hr] with x hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1 + r x by linarith [hx.1])]
  have hua : ∀ᵐ x ∂add, r x ^ 2 - 1 ≤ 2 * δ + δ^2 := by
    filter_upwards [ha] with x hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2)
      (show 0 ≤ 1 + δ + r x by linarith [hx.1])]
  have hur : ∀ᵐ x ∂remove, 1 - r x ^ 2 ≤ 2 * δ + δ^2 := by
    filter_upwards [hr] with x hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1)
      (show 0 ≤ r x + (1 - δ) by linarith [hx.1]), sq_nonneg δ]
  have ua := integral_mono_ae hia (integrable_const (2 * δ + δ^2)) hua
  have ur := integral_mono_ae hir (integrable_const (2 * δ + δ^2)) hur
  rw [integral_const] at ua ur
  simp only [smul_eq_mul] at ua ur
  have hc : 0 ≤ 2 * δ + δ ^ 2 := by positivity
  have aa := mul_le_mul_of_nonneg_right hma hc
  have rr := mul_le_mul_of_nonneg_right hmr hc
  unfold surplus
  constructor
  · exact add_nonneg (integral_nonneg_of_ae h0a) (integral_nonneg_of_ae h0r)
  · nlinarith [mul_nonneg hδ (show 0 ≤ 1/2 - δ by linarith)]

/-- Scalar assembly: the pair-distance mean increase is at most `k*h`,
the squared-distance mean increase is exactly `2*h`, and a small surplus
forces a positive variance margin. -/
theorem variance_margin (m D Q₀ Q h k η : ℝ)
    (hm : 0 ≤ m) (hD : 0 ≤ D) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hmean : D ≤ m + k * h) (hsquare : Q - Q₀ = 2 * h)
    (hsmall : η ≤ 2 - 2*m*k - k^2*h) :
    η * h ≤ (Q - D^2) - (Q₀ - m^2) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hmean)
    (show 0 ≤ m + k * h + D by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hsmall hh
  nlinarith only [h₁, h₂, hsquare]

/-- Integrate a radial derivative upper bound, with the reversed sign for
radii below one. Here `U` is an abstract continuous radial potential. -/
theorem radial_potential_envelope (U u : ℝ → ℝ) (δ k : ℝ) (hδ : 0 ≤ δ)
    (hU : ContinuousOn U (Set.Icc (1 - δ) (1 + δ)))
    (hu : ∀ x ∈ Set.Ioo (1 - δ) (1 + δ), HasDerivAt U (u x) x)
    (hle : ∀ x ∈ Set.Ioo (1 - δ) (1 + δ), u x ≤ k * x) :
    (∀ x ∈ Set.Icc (1 - δ) (1 + δ), 1 ≤ x →
      2 * (U x - U 1) ≤ k * (x^2 - 1)) ∧
    (∀ x ∈ Set.Icc (1 - δ) (1 + δ), x ≤ 1 →
      2 * (U 1 - U x) ≤ k * (1 - x^2)) := by
  let f : ℝ → ℝ := fun x => k * x^2 - 2 * U x
  have hf : ContinuousOn f (Set.Icc (1 - δ) (1 + δ)) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousOn.sub (continuousOn_const.mul hU)
  have hm : MonotoneOn f (Set.Icc (1 - δ) (1 + δ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => k * (2 * x) - 2 * u x)
      (convex_Icc _ _) hf
    · intro x hx
      rw [interior_Icc] at hx
      have hp : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
        simpa using hasDerivAt_pow 2 x
      exact ((hp.const_mul k).sub ((hu x hx).const_mul 2)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      nlinarith only [hle x hx]
  have h1 : (1 : ℝ) ∈ Set.Icc (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
  constructor
  · intro x hx hx'
    have := hm h1 hx hx'
    dsimp [f] at this
    nlinarith only [this]
  · intro x hx hx'
    have := hm hx h1 hx'
    dsimp [f] at this
    nlinarith only [this]

/-- Away from the central sphere, the surplus is strictly positive unless
both parts of the signed change vanish. -/
theorem surplus_pos (r : X → ℝ) (add remove : Measure X)
    (ha : ∀ᵐ x ∂add, 1 < r x) (hr : ∀ᵐ x ∂remove, 0 ≤ r x ∧ r x < 1)
    (hia : Integrable (fun x => r x ^ 2 - 1) add)
    (hir : Integrable (fun x => 1 - r x ^ 2) remove)
    (hne : add ≠ 0 ∨ remove ≠ 0) : 0 < surplus r add remove := by
  have inta : ∀ᵐ x ∂add, 0 < r x ^ 2 - 1 := by
    filter_upwards [ha] with x hx
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < r x + 1 by linarith)]
  have intr : ∀ᵐ x ∂remove, 0 < 1 - r x ^ 2 := by
    filter_upwards [hr] with x hx
    nlinarith only [mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + r x by linarith [hx.1])]
  have H (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x) :
      0 ≤ ∫ x, f x ∂μ ∧ (μ ≠ 0 → 0 < ∫ x, f x ∂μ) := by
    have hn := hp.mono (fun _ h => le_of_lt h)
    have Hn := integral_nonneg_of_ae hn
    refine ⟨Hn, fun hne => lt_of_le_of_ne Hn (Ne.symm ?_)⟩
    intro hz
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hf).1 hz
    have hfals : ∀ᵐ x ∂μ, False := by
      filter_upwards [hp, hzero] with x hpos hzero
      exact (ne_of_gt hpos) hzero
    exact hne (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfals))
  obtain ⟨ha₁, ha₂⟩ := H add _ hia inta
  obtain ⟨hr₁, hr₂⟩ := H remove _ hir intr
  rcases hne with hh | hh
  · exact add_pos_of_pos_of_nonneg (ha₂ hh) hr₁
  · exact add_pos_of_nonneg_of_pos ha₁ (hr₂ hh)

/-- Conditional annular variance comparison. The distance-kernel energy
expansion and negative-type term are supplied by `hkernel`; this result
formalizes the subsequent transport and variance comparison. -/
theorem conditional_annular_variance (r : X → ℝ) (U u : ℝ → ℝ)
    (add remove : Measure X) [IsFiniteMeasure add] [IsFiniteMeasure remove]
    (δ k m D Q₀ Q η : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hma : add.real Set.univ ≤ 1) (hmr : remove.real Set.univ ≤ 1)
    (ha : ∀ᵐ x ∂add, 1 ≤ r x ∧ r x ≤ 1 + δ)
    (hr : ∀ᵐ x ∂remove, 1 - δ ≤ r x ∧ r x ≤ 1)
    (hia : Integrable (fun x => r x ^ 2 - 1) add)
    (hir : Integrable (fun x => 1 - r x ^ 2) remove)
    (hiUa : Integrable (fun x => U (r x) - U 1) add)
    (hiUr : Integrable (fun x => U (r x) - U 1) remove)
    (hU : ContinuousOn U (Set.Icc (1 - δ) (1 + δ)))
    (hu : ∀ x ∈ Set.Ioo (1 - δ) (1 + δ), HasDerivAt U (u x) x)
    (hle : ∀ x ∈ Set.Ioo (1 - δ) (1 + δ), u x ≤ k * x)
    (hm : 0 ≤ m) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hη : η ≤ 2 - 2*m*k - k^2 * (5*δ))
    (hkernel : D ≤ m + 2 * ((∫ x, U (r x) - U 1 ∂add) -
      ∫ x, U (r x) - U 1 ∂remove))
    (hsquare : Q - Q₀ = 2 * surplus r add remove) :
    η * surplus r add remove ≤ (Q - D^2) - (Q₀ - m^2) := by
  obtain ⟨hoa, hori⟩ := radial_potential_envelope U u δ k hδ hU hu hle
  obtain ⟨hhn, hhB⟩ := surplus_le r add remove δ hδ hδ' hma hmr ha hr hia hir
  have hpa : ∀ᵐ x ∂add, 2 * (U (r x) - U 1) ≤ k * (r x ^ 2 - 1) := by
    filter_upwards [ha] with x hx
    exact hoa (r x) ⟨by linarith [hx.1], hx.2⟩ hx.1
  have hpr : ∀ᵐ x ∂remove, 2 * (-(U (r x) - U 1)) ≤ k * (1 - r x ^ 2) := by
    filter_upwards [hr] with x hx
    simpa only [neg_sub] using hori (r x) ⟨hx.1, by linarith [hx.2]⟩ hx.2
  have hpt := potential_transport r (fun x => U (r x) - U 1) add remove k hia hir
    hiUa hiUr hpa hpr
  apply variance_margin m D Q₀ Q (surplus r add remove) k η hm hD hhn hk
    (by linarith only [hkernel, hpt]) hsquare
  linarith only [hη, mul_le_mul_of_nonneg_left hhB (sq_nonneg k)]

/-- A derivative at radius one is enough: secant slopes satisfy the
annular potential envelope on some positive closed annulus. No continuity
of the derivative or explicit quantitative bound is required. -/
theorem radial_potential_envelope_at_one (U : ℝ → ℝ) (u k : ℝ)
    (hU : HasDerivAt U u 1) (huk : u < k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      (∀ x ∈ Set.Icc (1 - δ) (1 + δ), 1 ≤ x →
        2 * (U x - U 1) ≤ k * (x^2 - 1)) ∧
      (∀ x ∈ Set.Icc (1 - δ) (1 + δ), x ≤ 1 →
        2 * (U 1 - U x) ≤ k * (1 - x^2)) := by
  have hc : Continuous (fun x : ℝ => k * (x+1) / 2) := by fun_prop
  have hc' : Filter.Tendsto (fun x : ℝ => k * (x+1) / 2) (𝓝[≠] (1 : ℝ)) (𝓝 k) := by
    have H : Filter.Tendsto (fun x : ℝ => k * (x+1)/2) (𝓝[≠] (1 : ℝ))
        (𝓝 (k * (1+1)/2)) := hc.continuousAt.continuousWithinAt
    have eqk : k * ((1 : ℝ) + 1) / 2 = k := by ring
    rw [eqk] at H
    exact H
  have hpos : ∀ᶠ x in 𝓝[≠] (1 : ℝ), 0 < k * (x+1)/2 - slope U 1 x :=
    (hc'.sub hU.tendsto_slope).eventually (eventually_gt_nhds (sub_pos.mpr huk))
  obtain ⟨s, hsn, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpos
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.1 hsn
  let δ : ℝ := min (1/2) (a/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ' : δ ≤ 1/2 := min_le_left _ _
  have hδa : δ ≤ a/2 := min_le_right _ _
  have hsl {x : ℝ} (hx : x ∈ Set.Icc (1 - δ) (1 + δ)) (hne : x ≠ 1) :
      (U x - U 1) / (x-1) ≤ k * (x+1)/2 := by
    have hxs : x ∈ s := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have h := hsub ⟨hxs, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hne⟩
    change 0 < k * (x+1)/2 - slope U 1 x at h
    rw [slope_def_field] at h
    linarith only [h]
  refine ⟨δ, hδ, hδ', ?_, ?_⟩
  · intro x hx hx'
    rcases eq_or_lt_of_le hx' with rfl | hlt
    · simp
    have hs := (div_le_iff₀ (sub_pos.mpr hlt)).1 (hsl hx hlt.ne')
    nlinarith only [hs]
  · intro x hx hx'
    rcases eq_or_lt_of_le hx' with rfl | hlt
    · simp
    have hs := (div_le_iff_of_neg (sub_neg.mpr hlt)).1 (hsl hx hlt.ne)
    nlinarith only [hs]

/-- A derivative at one with `m*u<1` gives a common annular radius
and a strictly positive margin for the conditional variance estimate. -/
theorem local_constants (U : ℝ → ℝ) (m u : ℝ)
    (hm : 0 < m) (hU : HasDerivAt U u 1) (hmu : m*u < 1) :
    ∃ δ k η : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < k ∧ 0 < η ∧
      η ≤ 2 - 2*m*k - k^2*(5*δ) ∧
      (∀ x ∈ Set.Icc (1 - δ) (1 + δ), 1 ≤ x →
        2 * (U x - U 1) ≤ k * (x^2 - 1)) ∧
      (∀ x ∈ Set.Icc (1 - δ) (1 + δ), x ≤ 1 →
        2 * (U 1 - U x) ≤ k * (1 - x^2)) := by
  have hu : u < 1/m := (lt_div_iff₀ hm).2 (by simpa only [mul_comm] using hmu)
  have hzero : 0 < 1/m := one_div_pos.mpr hm
  obtain ⟨k, hkl, hkr⟩ := exists_between (max_lt hzero hu)
  have hk : 0 < k := lt_of_le_of_lt (le_max_left _ _) hkl
  have huk : u < k := lt_of_le_of_lt (le_max_right _ _) hkl
  have hmk : m*k < 1 := by simpa only [mul_comm] using (lt_div_iff₀ hm).1 hkr
  obtain ⟨δ₀, hδ₀, hδ₀', hA, hR⟩ := radial_potential_envelope_at_one U u k hU huk
  let η : ℝ := 1 - m*k
  have hη : 0 < η := sub_pos.mpr hmk
  let δ := min δ₀ (η / (5*k^2))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδ₁ : δ ≤ δ₀ := min_le_left _ _
  have hδ₂ : δ ≤ η / (5*k^2) := min_le_right _ _
  have hB := (le_div_iff₀ (show 0 < 5*k^2 by positivity)).1 hδ₂
  refine ⟨δ, k, η, hδ, hδ₁.trans hδ₀', hk, hη, ?_, ?_, ?_⟩
  · dsimp only [η] at *
    nlinarith only [hB]
  · intro x hx hx'
    exact hA x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'
  · intro x hx hx'
    exact hR x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'

/-- A local variance comparison for abstract centered pair-distance data.
The geometric potential derivative and the distance energy expansion are
the input assumptions; no local optimality of a specific ball is claimed
without those inputs. The surplus is strictly positive for a nonzero
perturbation off the central sphere, by `surplus_pos`. -/
theorem conditional_local_annular_variance (U : ℝ → ℝ) (m u : ℝ)
    (hm : 0 < m) (hU : HasDerivAt U u 1) (hmu : m*u < 1) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧
    ∀ (r : X → ℝ) (add remove : Measure X) [IsFiniteMeasure add] [IsFiniteMeasure remove]
      (D Q₀ Q : ℝ),
      add.real Set.univ ≤ 1 → remove.real Set.univ ≤ 1 →
      (∀ᵐ x ∂add, 1 ≤ r x ∧ r x ≤ 1 + δ) →
      (∀ᵐ x ∂remove, 1 - δ ≤ r x ∧ r x ≤ 1) →
      Integrable (fun x => r x ^ 2 - 1) add →
      Integrable (fun x => 1 - r x ^ 2) remove →
      Integrable (fun x => U (r x) - U 1) add →
      Integrable (fun x => U (r x) - U 1) remove →
      0 ≤ D →
      D ≤ m + 2 * ((∫ x, U (r x) - U 1 ∂add) - ∫ x, U (r x) - U 1 ∂remove) →
      Q - Q₀ = 2 * surplus r add remove →
      η * surplus r add remove ≤ (Q - D^2) - (Q₀ - m^2) := by
  obtain ⟨δ, k, η, hδ, hδ', hk, hη, hη', hoa, hori⟩ := local_constants U m u hm hU hmu
  refine ⟨δ, η, hδ, hδ', hη, ?_⟩
  intro r add remove _ _ D Q₀ Q hma hmr ha hr hia hir hiUa hiUr hD hkernel hsquare
  obtain ⟨hhn, hhB⟩ := surplus_le r add remove δ hδ.le hδ' hma hmr ha hr hia hir
  have hpa : ∀ᵐ x ∂add, 2 * (U (r x) - U 1) ≤ k * (r x ^ 2 - 1) := by
    filter_upwards [ha] with x hx
    exact hoa (r x) ⟨by linarith [hx.1], hx.2⟩ hx.1
  have hpr : ∀ᵐ x ∂remove, 2 * (-(U (r x) - U 1)) ≤ k * (1 - r x ^ 2) := by
    filter_upwards [hr] with x hx
    simpa only [neg_sub] using hori (r x) ⟨hx.1, by linarith [hx.2]⟩ hx.2
  have hpt := potential_transport r (fun x => U (r x) - U 1) add remove k hia hir
    hiUa hiUr hpa hpr
  apply variance_margin m D Q₀ Q (surplus r add remove) k η hm.le hD hhn hk.le
    (by linarith only [hkernel, hpt]) hsquare
  linarith only [hη', mul_le_mul_of_nonneg_left hhB (sq_nonneg k)]

#print axioms conditional_local_annular_variance

#print axioms local_constants

#print axioms radial_potential_envelope_at_one

#print axioms conditional_annular_variance
#print axioms radial_potential_envelope
#print axioms boundary_margin
#print axioms boundary_margin_bulk
#print axioms potential_transport
#print axioms surplus_le
#print axioms surplus_pos
#print axioms variance_margin

end Stein28AnnularTransport


open MeasureTheory Set Metric

namespace Stein28ActualMargin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
theorem ae_ballProb_mem : ∀ᵐ y ∂ballProb E, y ∈ ball (0 : E) 1 := by
  rw [ballProb, ← Measure.restrict_smul]
  exact ae_restrict_mem measurableSet_ball

omit [Nontrivial E] in
theorem boundary_potential_pos {e : E} (he : ‖e‖ = 1) :
    0 < ∫ y, ‖e-y‖ ∂ballProb E := by
  have hp := ae_ballProb_mem (E := E)
  have hpos : ∀ᵐ y ∂ballProb E, 0 < ‖e-y‖ := by
    filter_upwards [hp] with y hy
    have hy' : ‖y‖ < 1 := by have h := hy; rwa [mem_ball, dist_zero_right] at h
    apply norm_pos_iff.mpr
    intro heq
    rw [sub_eq_zero] at heq
    linarith [heq ▸ he]
  have hn := hpos.mono (fun _ h => h.le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm ?_)
  intro hz
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn
    (ballProb_integrable_of_continuous (fun y => ‖e-y‖) (by fun_prop))).1 hz
  have hfalse : ∀ᵐ y ∂ballProb E, False := by
    filter_upwards [heq, hpos] with y hy₁ hy₂
    exact hy₂.ne' hy₁
  have hzero := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse)
  have oneZero : (1 : ℝ≥0∞) = 0 := by simpa using congrArg (fun μ : Measure E => μ univ) hzero
  exact one_ne_zero oneZero

/-- The actual normalized boundary potential is differentiable at radius
one and its derivative times the actual bulk mean is strictly below one.
This is the strict numerical hypothesis needed by the local transport
lemma. -/
theorem normalized_actual_margin {e : E} (he : ‖e‖ = 1) :
    let U : ℝ → ℝ := fun r => ∫ y, ‖r • e-y‖ ∂ballProb E
    let m : ℝ := ∫ x, ∫ y, ‖x-y‖ ∂ballProb E ∂ballProb E
    ∃ u : ℝ, HasDerivAt U u 1 ∧ 0 < m ∧ m*u < 1 := by
  let B := ball (0 : E) 1
  let v := (volume : Measure E).real B
  let d := Module.finrank ℝ E
  let U : ℝ → ℝ := fun r => ∫ y, ‖r • e-y‖ ∂ballProb E
  let m : ℝ := ∫ x, ∫ y, ‖x-y‖ ∂ballProb E ∂ballProb E
  let V : ℝ → ℝ := fun r => ∫ y in B, ‖r • e-y‖
  let M : ℝ := ∫ x in B, ∫ y in B, ‖x-y‖
  have hv : 0 < v := ball_volume_real_pos
  have hv₀ : v ≠ 0 := hv.ne'
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨u, hu, huId⟩ := Stein28BoundaryOfBall.unit_ball_boundary_derivative volume he
  change HasDerivAt V u 1 at hu
  change (2*(d : ℝ))*u = ((d : ℝ)+1)*V 1 at huId
  have hV (r : ℝ) : U r = v⁻¹ * V r := integral_ballProb _
  have hM : m = v⁻¹ * (v⁻¹ * M) := by
    unfold m M B
    simp_rw [integral_ballProb]
    rw [integral_const_mul]
  have hUdiff : HasDerivAt U (v⁻¹*u) 1 := by
    rw [show U = (fun r => v⁻¹ * V r) from funext hV]
    exact hu.const_mul _
  have hmRaw := Stein28BallBulkBoundary.unit_ball_bulk_boundary_identity he
  change (2*(d : ℝ)+1)*M = 2*(d : ℝ)*v*(∫ y in B, ‖e-y‖) at hmRaw
  have hVe : V 1 = ∫ y in B, ‖e-y‖ := by simp [V]
  have hmId : (2*(d : ℝ)+1)*m = 2*(d : ℝ)*U 1 := by
    calc
      _ = v⁻¹ * (v⁻¹ * ((2*(d : ℝ)+1)*M)) := by rw [hM]; ring
      _ = _ := by rw [hmRaw, hV, hVe]; field_simp
  have huId' : 2*(d : ℝ)*(v⁻¹*u) = ((d : ℝ)+1)*U 1 := by
    calc
      _ = v⁻¹*(2*(d : ℝ)*u) := by ring
      _ = _ := by rw [huId, hV]; ring
  have hUe : U 1 = ∫ y, ‖e-y‖ ∂ballProb E := by simp [U]
  have hj := boundary_potential_sq_bound he
  rw [← hUe] at hj
  change ((d : ℝ)+2) * (U 1)^2 ≤ 2*((d : ℝ)+1) at hj
  have hUp : 0 < U 1 := by simpa [U] using boundary_potential_pos he
  have hmPos : 0 < m := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 2*(d : ℝ)+1 by positivity)
    rw [hmId]
    positivity
  exact ⟨v⁻¹*u, hUdiff, hmPos,
    Stein28AnnularTransport.boundary_margin_bulk (d : ℝ) (U 1) m (v⁻¹*u) hd hmId huId' hj⟩

#print axioms normalized_actual_margin

end Stein28ActualMargin

open MeasureTheory Set

namespace Stein28MeasureDefects

variable {X : Type*} [MeasurableSpace X]

/-- For two positive measures with a common part, subtracting integrals
leaves only the positive added and removed parts. -/
theorem subtract_integrals {μ β a b c : Measure X}
    (hμ : c + a = μ) (hβ : c + b = β) (f : X → ℝ)
    (hiμ : Integrable f μ) (hiβ : Integrable f β) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂β) = (∫ x, f x ∂a) - ∫ x, f x ∂b := by
  rw [← hμ] at hiμ
  rw [← hβ] at hiβ
  obtain ⟨hc, ha⟩ := integrable_add_measure.1 hiμ
  obtain ⟨_, hb⟩ := integrable_add_measure.1 hiβ
  rw [← hμ, ← hβ, integral_add_measure hc ha, integral_add_measure hc hb]
  ring

theorem add_remove_mass_eq {μ β a b c : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure β] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hμ : c + a = μ) (hβ : c + b = β) : a.real univ = b.real univ := by
  have h := subtract_integrals hμ hβ (fun _ => (1 : ℝ))
    (integrable_const _) (integrable_const _)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self] at h
  linarith

theorem subtract_centered (f : X → ℝ) {μ β a b c : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure β] [IsFiniteMeasure a] [IsFiniteMeasure b] (k : ℝ)
    (hμ : c + a = μ) (hβ : c + b = β) (hiμ : Integrable f μ) (hiβ : Integrable f β) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂β) =
      (∫ x, f x-k ∂a) - ∫ x, f x-k ∂b := by
  have ha : Integrable f a := by
    apply hiμ.mono_measure
    rw [← hμ]
    exact Measure.le_add_left le_rfl
  have hb : Integrable f b := by
    apply hiβ.mono_measure
    rw [← hβ]
    exact Measure.le_add_left le_rfl
  have hma := add_remove_mass_eq hμ hβ
  have h := subtract_integrals hμ hβ f hiμ hiβ
  rw [integral_sub ha (integrable_const _), integral_sub hb (integrable_const _),
    integral_const, integral_const, smul_eq_mul, smul_eq_mul, hma]
  linarith only [h]

/-- Difference of second moments equals the signed transport surplus. -/
theorem surplus_eq_second_moment (r : X → ℝ) {μ β a b c : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure β] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hμ : c + a = μ) (hβ : c + b = β) (hiμ : Integrable (fun x => r x^2) μ)
    (hiβ : Integrable (fun x => r x^2) β) :
    Stein28AnnularTransport.surplus r a b = (∫ x, r x^2 ∂μ) - ∫ x, r x^2 ∂β := by
  rw [subtract_centered (fun x => r x^2) 1 hμ hβ hiμ hiβ]
  unfold Stein28AnnularTransport.surplus
  rw [show (fun x => 1-r x^2) = (fun x => -(r x^2-1)) from by funext x; ring, integral_neg]
  ring

#print axioms subtract_centered
#print axioms surplus_eq_second_moment

end Stein28MeasureDefects

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
open VarianceCut Stein28ActualMargin Stein28AnnularTransport Stein28MeasureDefects

namespace Stein28ActualLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Definition of the density cap corresponding to normalized unit-ball volume. -/
noncomputable def localCap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ≥0∞ :=
  ((volume : Measure E) (ball 0 1))⁻¹

omit [Nontrivial E] in
theorem ballProb_centered_capped : CenteredCappedLaw (localCap E) (ballProb E) := by
  have hM : ((localCap E) • (volume : Measure E)) (ball 0 1) = 1 := by
    have h := (inferInstance : IsProbabilityMeasure (ballProb E)).measure_univ
    rwa [ballProb, ← Measure.restrict_smul, Measure.restrict_apply_univ] at h
  rw [ballProb, ← Measure.restrict_smul]
  exact symmetric_cap_restrict_feasible (localCap E) (ball 0 1) isOpen_ball.measurableSet 1
    (fun x hx => (show ‖x‖ < 1 by simpa only [mem_ball, dist_zero_right] using hx).le)
    (fun x => by simp [mem_ball, dist_zero_right]) hM

omit [Nontrivial E] in
theorem ballProb_invariant (L : E ≃ₗᵢ[ℝ] E) : (ballProb E).map L = ballProb E := by
  let B : Set E := ball 0 1
  let ω := (localCap E) • (volume : Measure E)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hν : ballProb E = ω.restrict B := by
    rw [ballProb, Measure.restrict_smul]
    rfl
  rw [hν]
  apply Measure.ext
  intro T hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isOpen_ball.measurableSet)]
  congr 1
  ext z
  simp [B, mem_ball, dist_zero_right]

/-- Actual centered density-capped local optimum of distance variance.
The mass condition on the inner open core, together with the density cap,
is implied by agreement with the uniform ball law there; it is enough
by itself. The competing law has no mass outside the outer closed ball.
For distinct laws the second-moment surplus is strictly positive. -/
theorem local_annular_ball_variance :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧
    ∀ μ : Measure E,
      CenteredCappedLaw (localCap E) μ →
      μ (ball (0 : E) (1-δ)) = (ballProb E) (ball (0 : E) (1-δ)) →
      μ (closedBall (0 : E) (1+δ))ᶜ = 0 →
      η * ((∫ x, ‖x‖^2 ∂μ) - ∫ x, ‖x‖^2 ∂ballProb E) ≤
        pairDistanceVariance μ - pairDistanceVariance (ballProb E) ∧
      (μ ≠ ballProb E → 0 < (∫ x, ‖x‖^2 ∂μ) - ∫ x, ‖x‖^2 ∂ballProb E) := by
  obtain ⟨e, he⟩ := exists_norm_eq E (by norm_num : 0 ≤ (1 : ℝ))
  let β := ballProb E
  let U : ℝ → ℝ := fun r => ∫ y, ‖r • e-y‖ ∂β
  let m := innerSpaceMean β β
  have hβlaw : CenteredCappedLaw (localCap E) β := ballProb_centered_capped
  have hm_eq : (∫ x, ∫ y, ‖x-y‖ ∂β ∂β) = m :=
    potential_integral β β hβlaw.firstMoment hβlaw.firstMoment
  obtain ⟨u, hu, hm, hmu⟩ := normalized_actual_margin he
  change HasDerivAt U u 1 at hu
  rw [hm_eq] at hm hmu
  obtain ⟨δ, η, hδ, hδ', hη, hlocal⟩ :=
    conditional_local_annular_variance (X := E) U m u hm hu hmu
  refine ⟨δ, η, hδ, hδ', hη, ?_⟩
  intro μ hμ hCore hOuter
  let _ := hμ.probability
  let B := ball (0 : E) 1
  let C := ball (0 : E) (1-δ)
  let O := closedBall (0 : E) (1+δ)
  let a := μ.restrict Bᶜ
  let c := μ.restrict B
  let b := β - c
  have hc : c ≤ β := by
    have hc' := Measure.restrict_mono (s := B) (s' := B) Subset.rfl hμ.cap
    simpa only [β, ballProb, localCap, B, Measure.restrict_smul] using hc'
  have hμsplit : c + a = μ := Measure.restrict_add_restrict_compl measurableSet_ball
  have hβsplit : c + b = β := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le hc
  have ha_le : a ≤ μ := Measure.restrict_le_self
  have hb_le : b ≤ β := by
    rw [← hβsplit]
    exact Measure.le_add_left le_rfl
  let _ : IsFiniteMeasure a := isFiniteMeasure_of_le μ ha_le
  let _ : IsFiniteMeasure b := isFiniteMeasure_of_le β hb_le
  have ha_mass : a.real univ ≤ 1 := by
    rw [← probReal_univ (μ := μ)]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (ha_le univ)
  have hb_mass : b.real univ ≤ 1 := by
    rw [← probReal_univ (μ := β)]
    exact ENNReal.toReal_mono (measure_ne_top β _) (hb_le univ)
  have haB : ∀ᵐ x ∂a, x ∈ Bᶜ := ae_restrict_mem measurableSet_ball.compl
  have hSphereμ : μ (sphere (0 : E) 1) = 0 := by
    apply le_antisymm _ bot_le
    have hL := hμ.cap (sphere (0 : E) 1)
    rwa [Measure.smul_apply, (volume : Measure E).addHaar_sphere 0 1, smul_zero] at hL
  have haS : ∀ᵐ x ∂a, x ∉ sphere (0 : E) 1 := by
    have H : ∀ᵐ x ∂μ, x ∉ sphere (0 : E) 1 := by
      rw [ae_iff]
      convert hSphereμ using 2
      ext x
      simp only [Set.mem_ofPred_eq, not_not]
    exact ae_mono ha_le H
  have haO : ∀ᵐ x ∂a, x ∈ O := by
    have H : ∀ᵐ x ∂μ, x ∈ O := by
      rw [ae_iff]
      exact hOuter
    exact ae_mono ha_le H
  have hCsub : C ⊆ B := ball_subset_ball (by linarith)
  have hcC : c C = μ C := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hCsub]
  have hbcZero : b C = 0 := by
    have hsum := congrArg (fun ν : Measure E => ν C) hβsplit
    simp only [Measure.add_apply] at hsum
    rw [hcC, hCore] at hsum
    have hsame : β C + b C = β C + 0 := hsum.trans (add_zero _).symm
    exact (ENNReal.add_right_inj (measure_ne_top β C)).1 hsame
  have hbC : ∀ᵐ x ∂b, x ∉ C := by
    rw [ae_iff]
    simpa using hbcZero
  have hbB : ∀ᵐ x ∂b, x ∈ B := ae_mono hb_le (ae_ballProb_mem (E := E))
  have habounds : ∀ᵐ x ∂a, 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 1+δ := by
    filter_upwards [haB, haO] with x hxB hxO
    exact ⟨le_of_not_gt (by simpa [B, mem_ball, dist_zero_right] using hxB),
      by simpa [O, mem_closedBall, dist_zero_right] using hxO⟩
  have hbbounds : ∀ᵐ x ∂b, 1-δ ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
    filter_upwards [hbC, hbB] with x hxC hxB
    exact ⟨le_of_not_gt (by simpa [C, mem_ball, dist_zero_right] using hxC),
      (show ‖x‖ < 1 by simpa [B, mem_ball, dist_zero_right] using hxB).le⟩
  have haStrict : ∀ᵐ x ∂a, 1 < ‖x‖ := by
    filter_upwards [habounds, haS] with x hx hxS
    exact lt_of_le_of_ne hx.1 (Ne.symm (by simpa [mem_sphere, dist_zero_right] using hxS))
  have hbStrict : ∀ᵐ x ∂b, 0 ≤ ‖x‖ ∧ ‖x‖ < 1 := by
    filter_upwards [hbB] with x hx
    exact ⟨norm_nonneg _, by simpa [B, mem_ball, dist_zero_right] using hx⟩
  let r : E → ℝ := fun x => ‖x‖
  let Q₀ := 2 * ∫ x, ‖x‖^2 ∂β
  let Q := 2 * ∫ x, ‖x‖^2 ∂μ
  let D := innerSpaceMean μ μ
  have hia : Integrable (fun x => r x^2 - 1) a :=
    (hμ.h₂.mono_measure ha_le).sub (integrable_const _)
  have hib : Integrable (fun x => 1 - r x^2) b :=
    (integrable_const _).sub (hβlaw.h₂.mono_measure hb_le)
  have hPot (x : E) : distancePotential β x = U (r x) := by
    apply potential_eq_of_norm_eq β ballProb_invariant
    simp [r, norm_smul, he]
  have hiμ := integrable_distancePotential μ β hμ.firstMoment hβlaw.firstMoment
  have hiβ := integrable_distancePotential β β hβlaw.firstMoment hβlaw.firstMoment
  have hiUa : Integrable (fun x => U (r x)-U 1) a := by
    simp_rw [← hPot]
    exact (hiμ.mono_measure ha_le).sub (integrable_const _)
  have hiUb : Integrable (fun x => U (r x)-U 1) b := by
    simp_rw [← hPot]
    exact (hiβ.mono_measure hb_le).sub (integrable_const _)
  have hD : 0 ≤ D := integral_nonneg (fun _ => norm_nonneg _)
  have hdiff := distance_mean_deficit μ β hμ.firstMoment hβlaw.firstMoment
  rw [subtract_centered (distancePotential β) (U 1) hμsplit hβsplit hiμ hiβ] at hdiff
  simp_rw [hPot] at hdiff
  have hkernel : D ≤ m + 2 * ((∫ x, U (r x) - U 1 ∂a) -
      ∫ x, U (r x) - U 1 ∂b) := by
    change D - m ≤ _ at hdiff
    linarith only [hdiff]
  have hsurp := surplus_eq_second_moment r hμsplit hβsplit hμ.h₂ hβlaw.h₂
  have hsquare : Q-Q₀ = 2 * surplus r a b := by
    dsimp only [Q, Q₀]
    rw [hsurp]
    simp only [r]
    ring
  have hv := hlocal r a b D Q₀ Q ha_mass hb_mass habounds hbbounds hia hib hiUa hiUb hD hkernel hsquare
  have hobjμ : Q - D^2 = pairDistanceVariance μ := hμ.objective_eq
  have hobjβ : Q₀ - m^2 = pairDistanceVariance β := hβlaw.objective_eq
  rw [hsurp, hobjμ, hobjβ] at hv
  refine ⟨hv, ?_⟩
  intro hne
  have hparts : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    apply hne
    rw [hh.1, add_zero] at hμsplit
    rw [hh.2, add_zero] at hβsplit
    exact hμsplit.symm.trans hβsplit
  have hs := surplus_pos r a b haStrict hbStrict hia hib hparts
  rwa [hsurp] at hs

#print axioms local_annular_ball_variance

/-- A centered capped law agreeing with the ball law off a thin
concentric annulus has strictly larger distance variance unless it is the
ball law itself. This is a local result, not a global convex comparison. -/
theorem strict_local_ball_variance_off_annulus :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ μ : Measure E, CenteredCappedLaw (localCap E) μ →
      let A := closedBall (0 : E) (1+δ) \ ball (0 : E) (1-δ)
      μ.restrict Aᶜ = (ballProb E).restrict Aᶜ →
      μ ≠ ballProb E → pairDistanceVariance (ballProb E) < pairDistanceVariance μ := by
  obtain ⟨δ, η, hδ, hδ', hη, H⟩ := local_annular_ball_variance (E := E)
  refine ⟨δ, hδ, hδ', ?_⟩
  intro μ hμ A hEq hne
  let I := ball (0 : E) (1-δ)
  let C := closedBall (0 : E) (1+δ)
  have hI : I ⊆ Aᶜ := fun x hx hAx => hAx.2 hx
  have hC : Cᶜ ⊆ Aᶜ := fun x hx hAx => hx hAx.1
  have hInner := congrArg (fun ν : Measure E => ν I) hEq
  rw [Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr hI] at hInner
  have hOuter := congrArg (fun ν : Measure E => ν Cᶜ) hEq
  rw [Measure.restrict_apply measurableSet_closedBall.compl,
    Measure.restrict_apply measurableSet_closedBall.compl, inter_eq_left.mpr hC] at hOuter
  have hBt : ball (0 : E) 1 ⊆ C := (ball_subset_ball (by linarith : (1 : ℝ) ≤ 1+δ)).trans
    ball_subset_closedBall
  have hnull : (ballProb E) Cᶜ = 0 := by
    have ha : ∀ᵐ x ∂ballProb E, x ∈ C := ae_ballProb_mem.mono (fun _ hx => hBt hx)
    exact ae_iff.1 ha
  rw [hnull] at hOuter
  obtain ⟨Hgap, Hpos⟩ := H μ hμ hInner hOuter
  exact sub_pos.1 ((mul_pos hη (Hpos hne)).trans_le Hgap)

#print axioms strict_local_ball_variance_off_annulus

end Stein28ActualLocal
