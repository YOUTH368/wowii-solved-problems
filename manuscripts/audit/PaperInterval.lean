import PaperLine
open MeasureTheory Set DistanceVarianceGini
noncomputable section
namespace PaperInterval

theorem mean_interval {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂uniformLine a (Ioc b (b+a)) ∂uniformLine a (Ioc b (b+a))) = a/3 := by
  let q : ℝ → ℝ := fun u => a*u+b
  have hq : Measurable q := by unfold q; fun_prop
  have hi : Integrable q ranks := Continuous.integrableOn_Ioc (by unfold q; fun_prop)
  have hm : MonotoneOn q (Ioo (0:ℝ) 1) := by
    intro x _ y _ h
    unfold q
    gcongr
  have he : uniformLine a (Ioc b (b+a)) = Measure.map q ranks := (map_rankAffine ha).symm
  rw [he]
  have ho : StronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ, |x-y| ∂Measure.map q ranks) :=
    StronglyMeasurable.integral_prod_right (f := fun x y : ℝ ↦ |x-y|)
      ((show Continuous (Function.uncurry (fun x y : ℝ ↦ |x-y|)) by fun_prop).stronglyMeasurable)
  rw [integral_map hq.aemeasurable ho.aestronglyMeasurable]
  have hmap (u : ℝ) : (∫ y : ℝ, |q u-y| ∂Measure.map q ranks) = ∫ v, |q u-q v| ∂ranks :=
    integral_map hq.aemeasurable ((show Continuous (fun y : ℝ ↦ |q u-y|) by fun_prop).aestronglyMeasurable)
  simp_rw [hmap]
  rw [gini_rank_identity hi hm]
  have hpoly (u : ℝ) : (2*u-1)*q u = (2*a)*(u-1/2)^2 + (a+2*b)*(u-1/2) := by unfold q; ring
  simp_rw [hpoly]
  have h1 : Integrable (fun u : ℝ => (2*a)*(u-1/2)^2) ranks := Continuous.integrableOn_Ioc (by fun_prop)
  have h2 : Integrable (fun u : ℝ => (a+2*b)*(u-1/2)) ranks := Continuous.integrableOn_Ioc (by fun_prop)
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,rank_integral_center_sq,rank_integral_center]
  ring

theorem unit_mean :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂uniformLine 2 (Ioc (-1) 1) ∂uniformLine 2 (Ioc (-1) 1)) = 2/3 := by
  simpa only [show (-1:ℝ)+2=1 by norm_num] using mean_interval (a:=2) (by norm_num) (-1)
end PaperInterval
