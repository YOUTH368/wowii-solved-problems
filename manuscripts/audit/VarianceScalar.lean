import VarianceRadius
import VarianceEndpoint
open MeasureTheory Set Metric VarianceDGeFive DistanceVarianceSet VarianceCut
open scoped ENNReal
noncomputable section
namespace ShellReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "d" => Module.finrank ℝ E
local notation "ω" => (volume : Measure E) (ball 0 1)

def annulus (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (t : ℝ) : Set E :=
  shell ((innerR (Module.finrank ℝ E) t)^2) ((outer (Module.finrank ℝ E) t)^2)
def law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) : Measure E :=
  uniformOn ((volume : Measure E) (ball 0 1)) (annulus E t)
def ell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) : ℝ :=
  innerSpaceMean (law E t) (law E t)
def objective (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) : ℝ :=
  let k := Module.finrank ℝ E
  2*(k:ℝ)/((k:ℝ)+2) * ((outer k t)^(k+2) - (innerR k t)^(k+2)) - (ell E t)^2

theorem feasible_ratio {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    CenteredCappedLaw (unitCap E) (law E t) := by
  obtain ⟨ha,hb,hv⟩ := radii (show 0 < d from Module.finrank_pos) ht
  exact normalized_shell _ _ ha hb hv

theorem scalar_identity {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    pairDistanceVariance (law E t) = objective E t := by
  have h := feasible_ratio (E := E) ht
  let :=  h.probability
  obtain ⟨ha,hb,_⟩ := radii (show 0 < d from Module.finrank_pos) ht
  rw [pairDistanceVariance,centered_pair_square _ h.firstMoment h.h₂ h.centered]
  have hs : (∫ z : E, ‖z‖^2 ∂law E t) = _ := shell_second (E := E) ha hb
  rw [hs]
  unfold objective ell
  dsimp only
  ring

theorem minimizer_ratio (hd : 5 ≤ d) {μ : Measure E}
    (hμ : CenteredCappedLaw (unitCap E) μ)
    (hm : ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    ∃ t ∈ Ioo (0:ℝ) 1, μ = law E t := by
  obtain ⟨a,b,ha,hab,he⟩ := centered_minimizer_shell_positive_hole_dim_ge_five
    (unitCap_lt_top (Space := E)) (unitCap_ne_zero (Space := E)) hμ hm hd
  have hv : (volume : Measure E) (shell a b) = ω := by
    let :=  hμ.probability
    have hu := measure_univ (μ := μ)
    rw [he,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,unitCap] at hu
    have hh := congrArg (fun z : ℝ≥0∞ => (ω)*z) hu
    simp only [← mul_assoc,ENNReal.mul_inv_cancel unit_volume_pos.ne' unit_volume_lt_top.ne,
      one_mul,mul_one] at hh
    exact hh
  have h1 := Real.sqrt_pos.mpr ha
  have h2 := Real.sqrt_lt_sqrt ha.le hab
  have h3 : (Real.sqrt b)^d - (Real.sqrt a)^d = 1 := by
    apply (volume_identity (E := E) h1 h2).mp
    rwa [Real.sq_sqrt ha.le,Real.sq_sqrt (ha.trans hab).le]
  obtain ⟨t,ht,hi,ho⟩ := unique_radii (by omega) h1 h2 h3
  refine ⟨t,ht,?_⟩
  rw [law,annulus,hi,ho,Real.sq_sqrt ha.le,Real.sq_sqrt (ha.trans hab).le]
  exact he

theorem scalar_minimum (hd : 5 ≤ d) :
    ∃ t ∈ Ioo (0:ℝ) 1, IsMinOn (objective E) (Ioo 0 1) t ∧
    ∀ ν : Measure E, CenteredCappedLaw (unitCap E) ν → objective E t ≤ pairDistanceVariance ν := by
  obtain ⟨μ,hμ,hm⟩ := exists_centered_capped_minimizer (E := E) (by omega)
    (unitCap_lt_top (Space := E)) (unitCap_ne_zero (Space := E))
  obtain ⟨t,ht,rfl⟩ := minimizer_ratio hd hμ hm
  refine ⟨t,ht,?_,?_⟩
  · intro s hs
    change objective E t ≤ objective E s
    rw [← scalar_identity ht,← scalar_identity hs]
    exact hm _ (feasible_ratio hs)
  · rw [← scalar_identity ht]
    exact hm

theorem contact_equation (hd : 5 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : IsMinOn (objective E) (Ioo 0 1) t)
    (x y : E) (hx : ‖x‖ = innerR d t) (hy : ‖y‖ = outer d t) :
    outer d t ^ 2 - innerR d t ^ 2 =
    2 * ell E t * (distancePotential (law E t) y - distancePotential (law E t) x) := by
  obtain ⟨a,b,_⟩ := radii (show 0 < d by omega) ht
  have hmin (ν : Measure E) (hν : CenteredCappedLaw (unitCap E) ν) :
      pairDistanceVariance (law E t) ≤ pairDistanceVariance ν := by
    obtain ⟨s,hs,_,h⟩ := scalar_minimum hd
    rw [scalar_identity ht]
    exact (hm hs).trans (h ν hν)
  exact endpoint (sq_pos_of_pos a) ((sq_lt_sq₀ a.le (a.trans b).le).mpr b)
    (unit_volume_pos (Space := E)).ne' unit_volume_lt_top.ne
    (feasible_ratio ht) hmin (by omega) x y (by rw [hx]) (by rw [hy])
end ShellReduction
