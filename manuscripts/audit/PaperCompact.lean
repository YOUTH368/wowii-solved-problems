import Steinerberger28Shell
import Mathlib.MeasureTheory.Measure.DiracProba
open MeasureTheory Filter Set VarianceCut DistanceVarianceTight
open scoped Topology ENNReal NNReal
noncomputable section
namespace PaperCompact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def cost (μ : ProbabilityMeasure E) (a : ℝ) :=
  ∫⁻ p : E × E, ENNReal.ofReal ((dist p.1 p.2 - a)^2) ∂(μ.prod μ : Measure (E × E))

theorem joint_lsc (P : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (a : ℕ → ℝ) (b : ℝ) (hP : Tendsto P atTop (𝓝 μ)) (ha : Tendsto a atTop (𝓝 b)) :
    cost μ b ≤ atTop.liminf (fun n => cost (P n) (a n)) := by
  let F : (E × E) × ℝ → ℝ := fun z => (dist z.1.1 z.1.2 - z.2)^2
  let joint := fun (ν : ProbabilityMeasure E) (t : ℝ) => (ν.prod ν).prod (diracProba t)
  have hj : Tendsto (fun n => joint (P n) (a n)) atTop (𝓝 (joint μ b)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        (hP.prodMk_nhds hP)).prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp ha))
  have he (ν : ProbabilityMeasure E) (t : ℝ) :
      cost ν t = ∫⁻ z, ENNReal.ofReal (F z) ∂(joint ν t : Measure ((E × E) × ℝ)) := by
    change _ = ∫⁻ z, ENNReal.ofReal (F z) ∂(ν.prod ν : Measure (E × E)).prod (Measure.dirac t)
    rw [Measure.prod_dirac,lintegral_map (by unfold F; fun_prop) (by fun_prop)]
    rfl
  simp_rw [he]
  apply lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (show Continuous F by unfold F; fun_prop) (fun _ => sq_nonneg _)
  exact fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hj ho

theorem extract (P : ℕ → ProbabilityMeasure E) (B : ℝ≥0)
    (hB : ∀ n, (∫⁻ x : E, ENNReal.ofReal (‖x‖^2) ∂(P n : Measure E)) ≤ (B:ℝ≥0∞))
    (cap : Measure E) [Measure.OuterRegular cap] (hc : ∀ n, (P n : Measure E) ≤ cap)
    (a : ℕ → ℝ) (C : ℝ) (ha : ∀ n, a n ∈ Icc 0 C) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧
      (∫⁻ x : E, ENNReal.ofReal (‖x‖^2) ∂(μ : Measure E)) ≤ (B:ℝ≥0∞) ∧
      ∃ b ∈ Icc 0 C, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 μ) ∧
        Tendsto (a ∘ φ) atTop (𝓝 b) ∧
        cost μ b ≤ atTop.liminf (fun n => cost (P (φ n)) (a (φ n))) := by
  have hK := compact_closure_of_uniform_second (range P) B (by rintro _ ⟨n,rfl⟩; exact hB n)
  obtain ⟨μ,_,φ,hφ,hp⟩ := hK.tendsto_subseq (x := P)
    (fun n => subset_closure (mem_range_self n))
  obtain ⟨b,hb,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq (x := a ∘ φ) (fun n => ha (φ n))
  have hw := hp.comp hψ.tendsto_atTop
  refine ⟨μ,measure_cap_of_weak_limit cap atTop _ μ hp (Eventually.of_forall fun n => hc (φ n)),
    ?_,b,hb,φ ∘ ψ,hφ.comp hψ,hw,ht,joint_lsc _ _ _ _ hw ht⟩
  refine le_trans (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (P (φ n) : Measure E))
    (show Continuous (fun x : E => ‖x‖^2) by fun_prop) (fun _ => sq_nonneg _)
    (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp ho)) ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro c hc'
  obtain ⟨n,hn⟩ := hc'.exists
  exact hn.trans (hB (φ n))

#print axioms joint_lsc
#print axioms extract
#print axioms DistanceVarianceCoercive.uniform_distance_variance
#print axioms VarianceCut.exists_centered_capped_minimizer
#print axioms VarianceCut.pair_variance_minimizer_rotation_invariant
end PaperCompact
