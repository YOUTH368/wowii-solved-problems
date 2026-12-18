import Positive
noncomputable section
open MeasureTheory Set Metric VarianceCut VarianceKernelAverage VarianceRegularizedAverage
open scoped ENNReal
namespace ShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
-- Adaptation of the radial threshold and bathtub arguments of BandBase.
theorem exact_cut {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 4 ≤ Module.finrank ℝ E) :
    ∃ (ψ : ℝ → ℝ) (τ : ℝ), Continuous ψ ∧
      (∀ x : E, ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x = ψ (‖x‖^2)) ∧
      μ = (c • (volume : Measure E)).restrict {x | ψ (‖x‖^2) ≤ τ} := by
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
  have hsconv : StrictConvexOn ℝ (Ici 0) ψ := by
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
      have hh := hcost (Real.sqrt s • e)
      rw [hn] at hh
      exact hh.symm
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hz := (convex_Ici (0:ℝ)) hx hy ha.le hb.le hab
    have hp' := hp.2 hx hy hxy ha hb hab
    rw [hEq hz, hEq hx, hEq hy]
    simp only [smul_eq_mul] at hp' ⊢
    nlinarith [mul_lt_mul_of_pos_left hp' hK]
  
  obtain ⟨τ,hMass,hTcompact,hTnonempty⟩ :=
    radial_coercive_unit_threshold (E := E) c hc hc₀ ψ hψ hcoerce hsconv
  have hconv := hsconv.convexOn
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
  let := hν.probability
  have hfa : Integrable f μ := hμ.h₂.sub
    ((integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment).const_mul _)
  have hfb : Integrable f ((c • (volume : Measure E)).restrict S) := hν.h₂.sub
    ((integrable_distancePotential _ μ hν.firstMoment hμ.firstMoment).const_mul _)
  have hbt := capped_linear_cost_bathtub μ (c • volume) S hSm hμ.cap f τ hfa hfb
    (fun x hx => (hcost x).trans_le hx)
    (fun x hx => lt_of_not_ge (fun hh => hx ((hcost x).symm.trans_le hh)))
  have hEq := hbt.2 (pair_variance_minimizer_first_variation hμ hν hmin)
  exact ⟨ψ,τ,hψ,hcost,hEq⟩

open DistanceVarianceSet
theorem radial_contact {a b τ : ℝ} (ha : 0 < a) (hab : a < b) {ψ : ℝ → ℝ}
    (hc : Continuous ψ)
    (he : shell (E := E) a b =ᵐ[(volume : Measure E)] {x | ψ (‖x‖^2) ≤ τ}) :
    ψ a = ψ b := by
  let ρ (x : E) := ‖x‖^2
  have hr : Continuous ρ := by unfold ρ; fun_prop
  have witness (s : ℝ) (hs : 0 ≤ s) : ∃ x : E, ρ x = s := by
    obtain ⟨x,hx⟩ := exists_norm_eq E (Real.sqrt_nonneg s)
    exact ⟨x,by unfold ρ; rw [hx,Real.sq_sqrt hs]⟩
  have bad (U : Set E) (hop : IsOpen U) (hne : U.Nonempty)
      (h : ∀ x ∈ U, ¬ (x ∈ shell a b ↔ ψ (ρ x) ≤ τ)) : False := by
    have hh : ∀ᵐ x : E ∂volume, x ∉ U := by
      filter_upwards [he] with x hx hx'
      exact h x hx' (Iff.of_eq hx)
    exact (hop.measure_pos volume hne).ne' (by simpa using ae_iff.mp hh)
  have incl : Ioo a b ⊆ {s | ψ s ≤ τ} := by
    intro s hs
    by_contra ht
    obtain ⟨x,hx⟩ := witness s (ha.trans hs.1).le
    apply bad (ρ ⁻¹' (Ioo a b ∩ {s | τ < ψ s}))
      ((isOpen_Ioo.inter (isOpen_lt continuous_const hc)).preimage hr)
      ⟨x,by rw [mem_preimage,hx]; exact ⟨hs,show τ < ψ s from not_le.mp (show ¬ ψ s ≤ τ from ht)⟩⟩
    intro y hy hy'
    exact hy.2.not_ge (hy'.mp ⟨hy.1.1.le,hy.1.2.le⟩)
  have extl : Ioo 0 a ∪ Ioo b (b+1) ⊆ {s | τ ≤ ψ s} := by
    intro s hs
    by_contra ht
    have hs0 : 0 < s := hs.elim (fun h => h.1) (fun h => (ha.trans hab).trans h.1)
    obtain ⟨x,hx⟩ := witness s hs0.le
    apply bad (ρ ⁻¹' ((Ioo 0 a ∪ Ioo b (b+1)) ∩ {s | ψ s < τ}))
      (((isOpen_Ioo.union isOpen_Ioo).inter (isOpen_lt hc continuous_const)).preimage hr)
      ⟨x,by rw [mem_preimage,hx]; exact ⟨hs,show ψ s < τ from not_le.mp (show ¬ τ ≤ ψ s from ht)⟩⟩
    intro y hy hy'
    have hh := hy'.mpr hy.2.le
    exact hy.1.elim (fun h => h.2.not_ge hh.1) (fun h => h.1.not_ge hh.2)
  have h1 := closure_minimal incl (isClosed_le hc continuous_const)
  have h2 := closure_minimal extl (isClosed_le continuous_const hc)
  rw [closure_Ioo hab.ne] at h1
  rw [closure_union,closure_Ioo ha.ne,closure_Ioo (show b ≠ b+1 by linarith)] at h2
  exact le_antisymm ((h1 (left_mem_Icc.mpr hab.le)).trans
    (h2 (Or.inr ⟨le_rfl,by linarith⟩))) ((h1 (right_mem_Icc.mpr hab.le)).trans
    (h2 (Or.inl ⟨ha.le,le_rfl⟩)))

theorem endpoint {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hμ : CenteredCappedLaw v⁻¹ (uniformOn v (shell (E := E) a b)))
    (hmin : ∀ ν : Measure E, CenteredCappedLaw v⁻¹ ν →
      pairDistanceVariance (uniformOn v (shell (E := E) a b)) ≤ pairDistanceVariance ν)
    (hd : 4 ≤ Module.finrank ℝ E) (x y : E) (hx : ‖x‖^2 = a) (hy : ‖y‖^2 = b) :
    let μ := uniformOn v (shell (E := E) a b)
    b - a = 2 * innerSpaceMean μ μ * (distancePotential μ y - distancePotential μ x) := by
  obtain ⟨ψ,τ,hc,hcost,he⟩ := exact_cut (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hv))
    (ENNReal.inv_ne_zero.mpr hvt) hμ hmin hd
  have hs : MeasurableSet {z : E | ψ (‖z‖^2) ≤ τ} :=
    (isClosed_le (hc.comp (continuous_norm.pow 2)) continuous_const).measurableSet
  have h := radial_contact ha hab hc (uniformOn_same_law_ae v hvt (shell_measurable _ _) hs he)
  have hx' := hcost x
  have hy' := hcost y
  rw [hx,h] at hx'
  rw [hy] at hy'
  dsimp only
  linarith only [hx',hy']
end ShellReduction
