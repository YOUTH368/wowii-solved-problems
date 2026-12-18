import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Set.Card

open Set MeasureTheory
open scoped Interval

namespace Steinerberger26

private theorem arc (f d : ℝ → ℝ) (c a b : ℝ)
    (hab : a ≤ b) (hd : Continuous d)
    (hf : ∀ x, HasDerivAt f (d x) x)
    (hs : (∀ x ∈ Ioo a b, 0 ≤ d x) ∨ (∀ x ∈ Ioo a b, d x ≤ 0)) :
    (∫ x in a..b, |d x|) = |f b - f a| ∧
    |f b - f a| ^ 3 ≤ 12 * ∫ x in a..b, (f x - c)^2 * |d x| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hA := hd.intervalIntegrable (μ := volume) a b
  have hB := (hfc.sub (continuous_const (y := c))).pow 2 |>.mul hd |>.intervalIntegrable (μ := volume) a b
  have hC := (hfc.sub (continuous_const (y := c))).pow 2 |>.mul hd.abs |>.intervalIntegrable (μ := volume) a b
  have hD := hd.abs.intervalIntegrable (μ := volume) a b
  have hI : (∫ x in a..b, d x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) hA
  have hJ : (∫ x in a..b, (f x - c)^2 * d x) =
      (f b - c)^3 / 3 - (f a - c)^3 / 3 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (f x - c)^3 / 3) _ hB
    intro x _
    have H := (((hf x).sub_const c).pow 3).div_const (3 : ℝ)
    simp only [Nat.cast_ofNat, show 3 - 1 = (2 : ℕ) by decide] at H
    have he : 3 * (f x-c)^2 * d x / 3 = (f x-c)^2 * d x := by ring
    rw [he] at H
    exact H
  rcases hs with hs | hs
  · have hE : (∫ x in a..b, |d x|) = ∫ x in a..b, d x :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hD hA fun x hx => by rw [abs_of_nonneg (hs x hx)])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hA hD fun x hx => by rw [abs_of_nonneg (hs x hx)])
    have hF : (∫ x in a..b, (f x-c)^2 * |d x|) = ∫ x in a..b, (f x-c)^2 * d x :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hC hB fun x hx => by rw [abs_of_nonneg (hs x hx)])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hB hC fun x hx => by rw [abs_of_nonneg (hs x hx)])
    have hh : 0 ≤ f b - f a := by
      rw [← hI, ← hE]
      exact intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg (d x)
    rw [hE, hI, hF, hJ, abs_of_nonneg hh]
    constructor
    · rfl
    · nlinarith [mul_nonneg hh (sq_nonneg (f a + f b - 2*c))]
  · have hE : (∫ x in a..b, |d x|) = ∫ x in a..b, -(d x) :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hD hA.neg fun x hx => by rw [abs_of_nonpos (hs x hx)])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hA.neg hD fun x hx => by rw [abs_of_nonpos (hs x hx)])
    have hF : (∫ x in a..b, (f x-c)^2 * |d x|) = ∫ x in a..b, -((f x-c)^2 * d x) :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hC hB.neg fun x hx => by rw [abs_of_nonpos (hs x hx), mul_neg])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hB.neg hC fun x hx => by rw [abs_of_nonpos (hs x hx), mul_neg])
    have hh : 0 ≤ -(f b - f a) := by
      rw [← hI, ← intervalIntegral.integral_neg, ← hE]
      exact intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg (d x)
    rw [hE, hF, intervalIntegral.integral_neg, intervalIntegral.integral_neg, hI, hJ,
      abs_of_nonpos (neg_nonneg.mp hh)]
    constructor
    · rfl
    · nlinarith [mul_nonneg hh (sq_nonneg (f a + f b - 2*c))]

/-- Cubic variation inequality on a partition with no critical point in any open gap. -/
theorem critical_arc_cubic (f d : ℝ → ℝ) (a : ℕ → ℝ) (K : ℕ) (c M : ℝ)
    (hK : K ≠ 0) (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (ha : Monotone a) (h0 : ∀ i < K, ∀ x ∈ Ioo (a i) (a (i+1)), d x ≠ 0)
    (hM : ∀ x ∈ Icc (a 0) (a K), |d x| ≤ M) :
    (∫ x in a 0..a K, |d x|)^3 ≤
      12 * (K : ℝ)^2 * M * ∫ x in a 0..a K, (f x-c)^2 := by
  let z (i : ℕ) := |f (a (i+1)) - f (a i)|
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hsq : Continuous (fun x => (f x-c)^2) := (hc.sub (continuous_const (y := c))).pow 2
  have hprod : Continuous (fun x => (f x-c)^2 * |d x|) := hsq.mul hd.abs
  have hA (i : ℕ) (hi : i < K) :
      (∫ x in a i..a (i+1), |d x|) = z i ∧
      z i ^ 3 ≤ 12 * ∫ x in a i..a (i+1), (f x-c)^2 * |d x| := by
    apply arc f d c _ _ (ha (Nat.le_succ _)) hd hf
    by_cases h : ∀ x ∈ Ioo (a i) (a (i+1)), 0 ≤ d x
    · exact Or.inl h
    right
    push Not at h
    obtain ⟨u, hu, hdu⟩ := h
    intro x hx
    by_contra! hdx
    obtain ⟨y, hy, hdy⟩ := isPreconnected_Ioo.intermediate_value hu hx hd.continuousOn
      (show 0 ∈ Icc (d u) (d x) from ⟨hdu.le, hdx.le⟩)
    exact h0 i hi y hy hdy
  have hsum : ∑ i ∈ Finset.range K, z i = ∫ x in a 0..a K, |d x| := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals
      (a := a) (n := K) (fun i _ => hd.abs.intervalIntegrable (μ := volume) (a i) (a (i+1)))]
    exact Finset.sum_congr rfl fun i hi => (hA i (Finset.mem_range.mp hi)).1.symm
  have hsum2 : ∑ i ∈ Finset.range K, z i ^ 3 ≤
      12 * ∫ x in a 0..a K, (f x-c)^2 * |d x| := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals
      (a := a) (n := K) (fun i _ => hprod.intervalIntegrable (μ := volume) (a i) (a (i+1))),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (hA i (Finset.mem_range.mp hi)).2
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hj := Real.pow_arith_mean_le_arith_mean_pow (Finset.range K)
    (fun _ => (K : ℝ)⁻¹) z (by intro _ _; positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hKr])
    (by intro _ _; exact abs_nonneg _) 3
  simp only [← Finset.mul_sum, hsum, mul_pow] at hj
  have hj' := mul_le_mul_of_nonneg_left hj (show 0 ≤ (K : ℝ)^3 by positivity)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hKr, one_pow, one_mul] at hj'
  have hcancel : (K : ℝ)^3 * (K : ℝ)⁻¹ = (K : ℝ)^2 := by
    field_simp
  rw [← mul_assoc, hcancel] at hj'
  have hJ : (∫ x in a 0..a K, (f x-c)^2 * |d x|) ≤
      M * ∫ x in a 0..a K, (f x-c)^2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (ha (Nat.zero_le K))
      (hprod.intervalIntegrable _ _) ((continuous_const.mul hsq).intervalIntegrable _ _)
      (fun x hx => by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM x hx) (sq_nonneg _))
  calc
    _ ≤ (K : ℝ)^2 * ∑ i ∈ Finset.range K, z i^3 := by
      exact hj'
    _ ≤ (K : ℝ)^2 * (12 * ∫ x in a 0..a K, (f x-c)^2 * |d x|) :=
      mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
    _ ≤ (K : ℝ)^2 * (12 * (M * ∫ x in a 0..a K, (f x-c)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

/-- Count actual critical points, without requiring a supplied partition.
The count is over the half-open interval with a critical left endpoint. -/
theorem critical_count_cubic (f d : ℝ → ℝ) (u v c M : ℝ)
    (huv : u < v) (hu : d u = 0)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (hfin : {x : ℝ | x ∈ Ico u v ∧ d x = 0}.Finite)
    (hM : ∀ x ∈ Icc u v, |d x| ≤ M) :
    (∫ x in u..v, |d x|)^3 ≤
      12 * (hfin.toFinset.card : ℝ)^2 * M * ∫ x in u..v, (f x-c)^2 := by
  classical
  let s := hfin.toFinset
  have hmem (x : ℝ) : x ∈ s ↔ x ∈ Ico u v ∧ d x = 0 := by simp [s]
  have hus : u ∈ s := (hmem _).2 ⟨⟨le_rfl, huv⟩, hu⟩
  have hk := Finset.card_pos.mpr ⟨u, hus⟩
  let e := s.orderEmbOfFin rfl
  let a : ℕ → ℝ := fun i => if hi : i < s.card then e ⟨i, hi⟩ else v
  have ha0 : a 0 = u := by
    rw [show a 0 = e ⟨0,hk⟩ from dif_pos hk]
    change s.orderEmbOfFin rfl ⟨0,hk⟩ = u
    rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le _ _ hus)
      ((hmem _).1 (Finset.min'_mem _ _)).1.1
  have hak : a s.card = v := dif_neg (lt_irrefl _)
  have ha : Monotone a := by
    intro i j hij
    by_cases hj : j < s.card
    · have hi := hij.trans_lt hj
      simpa only [a, dif_pos hi, dif_pos hj] using
        e.monotone (show (⟨i, hi⟩ : Fin s.card) ≤ ⟨j, hj⟩ from hij)
    · by_cases hi : i < s.card
      · simpa only [a, dif_neg hj, dif_pos hi] using
          ((hmem _).1 (Finset.orderEmbOfFin_mem _ _ ⟨i, hi⟩)).1.2.le
      · simp [a, hi, hj]
  have hgap (i : ℕ) (hi : i < s.card) (x : ℝ) (hx : x ∈ Ioo (a i) (a (i+1))) :
      d x ≠ 0 := by
    intro hx0
    have hx' : x ∈ s := (hmem _).2 ⟨⟨(by rw [← ha0]; exact (ha (Nat.zero_le i)).trans hx.1.le),
        (by rw [← hak]; exact hx.2.trans_le (ha hi))⟩, hx0⟩
    obtain ⟨j, hj⟩ : x ∈ Set.range e := by
      rwa [show Set.range e = (s : Set ℝ) from Finset.range_orderEmbOfFin _ _]
    have hij : i < j.val := by
      change (⟨i,hi⟩ : Fin s.card) < j
      apply e.strictMono.lt_iff_lt.mp
      simpa only [a, dif_pos hi, hj] using hx.1
    have hle : e ⟨i+1, (Nat.succ_le_of_lt hij).trans_lt j.isLt⟩ ≤ x := by
      rw [← hj]
      exact e.monotone (show (⟨i+1, (Nat.succ_le_of_lt hij).trans_lt j.isLt⟩ : Fin s.card) ≤ j from hij)
    exact (not_lt_of_ge hle) (by simpa only [a, dif_pos ((Nat.succ_le_of_lt hij).trans_lt j.isLt)] using hx.2)
  have bound := critical_arc_cubic f d a s.card c M hk.ne' hd hf ha hgap
    (by simpa only [ha0, hak] using hM)
  simpa only [ha0, hak, s] using bound

#print axioms critical_arc_cubic
#print axioms critical_count_cubic

/-- Periodic critical-point bound with count and integrals over the same fixed period.
The base point zero need not be critical. -/
theorem periodic_critical_count_cubic (f d : ℝ → ℝ) (T c M : ℝ)
    (hT : 0 < T) (hper : Function.Periodic f T)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (hfin : {x : ℝ | x ∈ Ico 0 T ∧ d x = 0}.Finite)
    (hM : ∀ x, |d x| ≤ M) :
    (∫ x in 0..T, |d x|)^3 ≤
      12 * (hfin.toFinset.card : ℝ)^2 * M * ∫ x in 0..T, (f x-c)^2 := by
  classical
  have hdp : Function.Periodic d T := fun x =>
    ((by simpa only [show (fun y => f (y+T)) = f from funext hper] using
        (hf (x+T)).comp_add_const x T :
        HasDerivAt f (d (x+T)) x)).unique (hf x)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hT hfc.continuousOn
    (by simpa using (hper 0).symm) (fun x _ => hf x)
  let α := {x : ℝ | x ∈ Ico 0 T ∧ d x = 0}
  let β := {x : ℝ | x ∈ Ico u (u+T) ∧ d x = 0}
  let wrap (x : ℝ) := if x < u then x + T else x
  have hbij : BijOn wrap α β := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨hx,h0⟩
      dsimp [wrap]
      split_ifs with hx'
      · exact ⟨⟨by linarith [hu.2, hx.1], by linarith⟩, (hdp x).trans h0⟩
      · exact ⟨⟨le_of_not_gt hx', by linarith [hu.1, hx.2]⟩, h0⟩
    · rintro x ⟨hx,_⟩ y ⟨hy,_⟩
      dsimp [wrap]
      split_ifs <;> intro H <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · rintro y ⟨hy,h0⟩
      by_cases h : y < T
      · exact ⟨y, ⟨⟨hu.1.le.trans hy.1,h⟩, h0⟩, dif_neg (not_lt.mpr hy.1)⟩
      · have h' : y-T < u := by linarith [hy.2]
        refine ⟨y-T, ⟨⟨by linarith [not_lt.mp h], by linarith [hy.2, hu.2]⟩, ?_⟩, ?_⟩
        · simpa only [sub_add_cancel] using (hdp (y-T)).symm.trans (by simpa only [sub_add_cancel] using h0)
        · simp [wrap,h']
  have hfin' : β.Finite := hbij.finite_iff_finite.mp hfin
  have hcard : hfin'.toFinset.card = hfin.toFinset.card := by
    simpa only [Set.ncard_eq_toFinset_card α hfin, Set.ncard_eq_toFinset_card β hfin'] using
      hbij.ncard_eq.symm
  have h := critical_count_cubic f d u (u+T) c M (by linarith) hu0 hd hf hfin'
    (fun x _ => hM x)
  have hdpA : Function.Periodic (fun x => |d x|) T := fun x => congrArg abs (hdp x)
  have hfpA : Function.Periodic (fun x => (f x-c)^2) T := fun x =>
    congrArg (fun z => (z-c)^2) (hper x)
  rw [hdpA.intervalIntegral_add_eq u 0, hfpA.intervalIntegral_add_eq u 0, hcard, zero_add] at h
  exact h

#print axioms periodic_critical_count_cubic

private theorem range_rpow (p c a b : ℝ) (hp : 0 < p) (hab : a ≤ b) :
    2 * ((b-a)/2) ^ (p+1) / (p+1) ≤ ∫ x in a..b, |x-c| ^ p := by
  let g (x : ℝ) := |x-c| ^ p
  let F (x : ℝ) := x^(p+1)/(p+1)
  have hg : Continuous g := (Real.continuous_rpow_const hp.le).comp
    ((continuous_id.sub (continuous_const (y := c))).abs)
  have hpow := Real.continuous_rpow_const hp.le
  have hxF (x : ℝ) : (∫ y in (0:ℝ)..x, y^p) = F x := by
    rw [integral_rpow (Or.inl (by linarith : -1 < p)),
      Real.zero_rpow (show p+1 ≠ 0 by linarith), sub_zero]
  have hj (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      2 * ((x+y)/2)^(p+1)/(p+1) ≤ F x + F y := by
    have H := (convexOn_rpow (by linarith : 1 ≤ p+1)).2
      (show x ∈ Ici (0:ℝ) from hx) (show y ∈ Ici (0:ℝ) from hy)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2+1/2=1 by norm_num)
    simp only [smul_eq_mul, show (1:ℝ)/2*x+1/2*y = (x+y)/2 by ring] at H
    dsimp [F]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hzero : F 0 = 0 := by dsimp [F]; rw [Real.zero_rpow (by linarith), zero_div]
  have hpos (v : ℝ) (hv : c ≤ v) : (∫ x in c..v, g x) = F (v-c) := by
    rw [← show (∫ x in (0:ℝ)..v-c, g (x+c)) = ∫ x in c..v, g x by
      rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel] ]
    rw [← hxF]
    apply le_antisymm <;> apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hv)
    · exact (hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    · exact hpow.intervalIntegrable _ _
    · intro x hx
      simp [g, abs_of_nonneg hx.1]
    · exact hpow.intervalIntegrable _ _
    · exact (hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    · intro x hx
      simp [g, abs_of_nonneg hx.1]
  have hneg (u : ℝ) (hu : u ≤ c) : (∫ x in u..c, g x) = F (c-u) := by
    rw [← show (∫ x in (0:ℝ)..c-u, g (c-x)) = ∫ x in u..c, g x by
      rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] ]
    rw [← hxF]
    apply le_antisymm <;> apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hu)
    · exact (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    · exact hpow.intervalIntegrable _ _
    · intro x hx
      dsimp [g]; rw [show c-x-c = -x by ring, abs_neg, abs_of_nonneg hx.1]
    · exact hpow.intervalIntegrable _ _
    · exact (hg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    · intro x hx
      dsimp [g]; rw [show c-x-c = -x by ring, abs_neg, abs_of_nonneg hx.1]
  change _ ≤ ∫ x in a..b, g x
  by_cases ha : c ≤ a
  · have hm : (∫ x in (0:ℝ)..b-a, x^p) ≤ ∫ x in (0:ℝ)..b-a, g (x+a) := by
      apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hab) (hpow.intervalIntegrable _ _)
        ((hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      intro x hx
      apply Real.rpow_le_rpow hx.1 _ hp.le
      exact (show x ≤ x+a-c by linarith).trans (le_abs_self _)
    rw [hxF, intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel] at hm
    have H := hj (b-a) 0 (sub_nonneg.mpr hab) le_rfl
    rw [add_zero, hzero, add_zero] at H
    exact H.trans hm
  by_cases hb : b ≤ c
  · have hm : (∫ x in (0:ℝ)..b-a, x^p) ≤ ∫ x in (0:ℝ)..b-a, g (b-x) := by
      apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hab) (hpow.intervalIntegrable _ _)
        ((hg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      intro x hx
      apply Real.rpow_le_rpow hx.1 _ hp.le
      exact (show x ≤ -(b-x-c) by linarith).trans (neg_le_abs _)
    rw [hxF, intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at hm
    have H := hj (b-a) 0 (sub_nonneg.mpr hab) le_rfl
    rw [add_zero, hzero, add_zero] at H
    exact H.trans hm
  have ha' := le_of_not_ge ha
  have hb' := le_of_not_ge hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a c)
      (hg.intervalIntegrable c b), hpos b hb', hneg a ha']
  simpa only [show c-a+(b-c)=b-a by ring] using
    hj (c-a) (b-c) (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')

private theorem arc_rpow (f d : ℝ → ℝ) (c a b p : ℝ)
    (hp : 0 < p) (hab : a ≤ b) (hd : Continuous d)
    (hf : ∀ x, HasDerivAt f (d x) x)
    (hs : (∀ x ∈ Ioo a b, 0 ≤ d x) ∨ (∀ x ∈ Ioo a b, d x ≤ 0)) :
    (∫ x in a..b, |d x|) = |f b - f a| ∧
    2 * (|f b-f a|/2) ^ (p+1) / (p+1) ≤ ∫ x in a..b, |f x-c|^p * |d x| := by
  refine ⟨(arc f d c a b hab hd hf hs).1, ?_⟩
  let g (x : ℝ) := |x-c|^p
  have hg : Continuous g := (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
    ((continuous_id.sub (continuous_const (y := c))).abs)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hgfc : Continuous (fun x => g (f x)) := hg.comp hfc
  have hB : IntervalIntegrable (fun x => g (f x) * d x) volume a b :=
    (hgfc.mul hd).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun x => g (f x) * |d x|) volume a b :=
    (hgfc.mul hd.abs).intervalIntegrable _ _
  have hD := hd.abs.intervalIntegrable (μ := volume) a b
  have hI : (∫ x in a..b, d x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hd.intervalIntegrable _ _)
  have hG (x : ℝ) : HasDerivAt (fun u => ∫ y in f a..u, g y) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hJ : (∫ x in a..b, g (f x) * d x) = ∫ x in f a..f b, g x := by
    simpa only [Function.comp_apply, intervalIntegral.integral_same, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hG (f x)).comp x (hf x)) hB
  change 2 * (|f b-f a|/2)^(p+1)/(p+1) ≤ ∫ x in a..b, g (f x) * |d x|
  rcases hs with hs | hs
  · have hE : (∫ x in a..b, |d x|) = ∫ x in a..b, d x :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hD (hd.intervalIntegrable _ _) fun x hx => by rw [abs_of_nonneg (hs x hx)])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab (hd.intervalIntegrable _ _) hD fun x hx => by rw [abs_of_nonneg (hs x hx)])
    have hF : (∫ x in a..b, g (f x) * |d x|) = ∫ x in a..b, g (f x) * d x :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hC hB fun x hx => by rw [abs_of_nonneg (hs x hx)])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hB hC fun x hx => by rw [abs_of_nonneg (hs x hx)])
    have hh : 0 ≤ f b - f a := by
      rw [← hI, ← hE]
      exact intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg (d x)
    rw [hF, hJ, abs_of_nonneg hh]
    exact range_rpow p c (f a) (f b) hp (sub_nonneg.mp hh)
  · have hE : (∫ x in a..b, |d x|) = ∫ x in a..b, -(d x) :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hD (hd.intervalIntegrable _ _).neg fun x hx => by rw [abs_of_nonpos (hs x hx)])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab (hd.intervalIntegrable _ _).neg hD fun x hx => by rw [abs_of_nonpos (hs x hx)])
    have hF : (∫ x in a..b, g (f x) * |d x|) = ∫ x in a..b, -(g (f x) * d x) :=
      le_antisymm
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hC hB.neg fun x hx => by rw [abs_of_nonpos (hs x hx), mul_neg])
        (intervalIntegral.integral_mono_on_of_le_Ioo hab hB.neg hC fun x hx => by rw [abs_of_nonpos (hs x hx), mul_neg])
    have hh : 0 ≤ -(f b - f a) := by
      rw [← hI, ← intervalIntegral.integral_neg, ← hE]
      exact intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg (d x)
    rw [hF, intervalIntegral.integral_neg, hJ, ← intervalIntegral.integral_symm,
      abs_of_nonpos (neg_nonneg.mp hh), neg_sub]
    exact range_rpow p c (f b) (f a) hp (sub_nonneg.mp (by linarith))

/-- Real-exponent weighted variation inequality on a partition with derivative of constant weak sign in each open gap. -/
theorem signed_partition_weighted (f d : ℝ → ℝ) (a : ℕ → ℝ) (K : ℕ) (c p : ℝ)
    (hp : 0 < p) (hK : K ≠ 0) (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (ha : Monotone a) (hs : ∀ i < K, (∀ x ∈ Ioo (a i) (a (i+1)), 0 ≤ d x) ∨
      (∀ x ∈ Ioo (a i) (a (i+1)), d x ≤ 0)) :
    (K : ℝ) * (2 * (((∫ x in a 0..a K, |d x|)/(K : ℝ))/2)^(p+1)/(p+1)) ≤
      ∫ x in a 0..a K, |f x-c|^p * |d x| := by
  let z (i : ℕ) := |f (a (i+1)) - f (a i)|
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hsq : Continuous (fun x => |f x-c|^p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp (hc.sub (continuous_const (y := c))).abs
  have hprod : Continuous (fun x => |f x-c|^p * |d x|) := hsq.mul hd.abs
  have hA (i : ℕ) (hi : i < K) :
      (∫ x in a i..a (i+1), |d x|) = z i ∧
      2 * (z i/2)^(p+1)/(p+1) ≤ ∫ x in a i..a (i+1), |f x-c|^p * |d x| := by
    exact arc_rpow f d c _ _ p hp (ha (Nat.le_succ _)) hd hf (hs i hi)
  have hsum : ∑ i ∈ Finset.range K, z i = ∫ x in a 0..a K, |d x| := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals
      (a := a) (n := K) (fun i _ => hd.abs.intervalIntegrable (μ := volume) (a i) (a (i+1)))]
    exact Finset.sum_congr rfl fun i hi => (hA i (Finset.mem_range.mp hi)).1.symm
  let C : ℝ := 2 / (p+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum2 : C * ∑ i ∈ Finset.range K, (z i / 2)^(p+1) ≤
      ∫ x in a 0..a K, |f x-c|^p * |d x| := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals
      (a := a) (n := K) (fun i _ => hprod.intervalIntegrable (μ := volume) (a i) (a (i+1))),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by simpa only [C, div_mul_eq_mul_div, mul_comm _ 2]
      using (hA i (Finset.mem_range.mp hi)).2
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.range K)
    (fun _ => (K : ℝ)⁻¹) (fun i => z i/2) (by intro _ _; positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hKr])
    (by intro _ _; dsimp [z]; positivity) (show 1 ≤ p+1 by linarith)
  have hnorm : (∑ i ∈ Finset.range K, (K : ℝ)⁻¹ * (z i/2)) =
      ((∫ x in a 0..a K, |d x|)/(K : ℝ))/2 := by
    rw [← Finset.mul_sum, ← Finset.sum_div, hsum]
    ring
  rw [hnorm, ← Finset.mul_sum] at hj
  have h': (K : ℝ) * (((∫ x in a 0..a K, |d x|)/(K : ℝ))/2)^(p+1) ≤
      ∑ i ∈ Finset.range K, (z i/2)^(p+1) := by
    simpa only [← mul_assoc, mul_inv_cancel₀ hKr, one_mul] using
      mul_le_mul_of_nonneg_left hj (show 0 ≤ (K : ℝ) by positivity)
  calc
    _ = C * ((K : ℝ) * (((∫ x in a 0..a K, |d x|)/(K : ℝ))/2)^(p+1)) := by dsimp [C]; ring
    _ ≤ C * ∑ i ∈ Finset.range K, (z i/2)^(p+1) := mul_le_mul_of_nonneg_left h' hC
    _ ≤ _ := hsum2

/-- Real-exponent weighted variation inequality on a partition with no critical point in any open gap. -/
theorem critical_arc_weighted (f d : ℝ → ℝ) (a : ℕ → ℝ) (K : ℕ) (c p : ℝ)
    (hp : 0 < p) (hK : K ≠ 0) (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (ha : Monotone a) (h0 : ∀ i < K, ∀ x ∈ Ioo (a i) (a (i+1)), d x ≠ 0) :
    (K : ℝ) * (2 * (((∫ x in a 0..a K, |d x|)/(K : ℝ))/2)^(p+1)/(p+1)) ≤
      ∫ x in a 0..a K, |f x-c|^p * |d x| := by
  apply signed_partition_weighted f d a K c p hp hK hd hf ha
  intro i hi
  by_cases h : ∀ x ∈ Ioo (a i) (a (i+1)), 0 ≤ d x
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨u, hu, hdu⟩ := h
  intro x hx
  by_contra! hdx
  obtain ⟨y, hy, hdy⟩ := isPreconnected_Ioo.intermediate_value hu hx hd.continuousOn
    (show 0 ∈ Icc (d u) (d x) from ⟨hdu.le, hdx.le⟩)
  exact h0 i hi y hy hdy

/-- Count actual critical points, without requiring a supplied partition.
The count is over the half-open interval with a critical left endpoint. -/
theorem critical_count_weighted (f d : ℝ → ℝ) (u v c p : ℝ)
    (hp : 0 < p) (huv : u < v) (hu : d u = 0)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (hfin : {x : ℝ | x ∈ Ico u v ∧ d x = 0}.Finite) :
    (hfin.toFinset.card : ℝ) *
      (2 * (((∫ x in u..v, |d x|)/(hfin.toFinset.card : ℝ))/2)^(p+1)/(p+1)) ≤
      ∫ x in u..v, |f x-c|^p * |d x| := by
  classical
  let s := hfin.toFinset
  have hmem (x : ℝ) : x ∈ s ↔ x ∈ Ico u v ∧ d x = 0 := by simp [s]
  have hus : u ∈ s := (hmem _).2 ⟨⟨le_rfl, huv⟩, hu⟩
  have hk := Finset.card_pos.mpr ⟨u, hus⟩
  let e := s.orderEmbOfFin rfl
  let a : ℕ → ℝ := fun i => if hi : i < s.card then e ⟨i, hi⟩ else v
  have ha0 : a 0 = u := by
    rw [show a 0 = e ⟨0,hk⟩ from dif_pos hk]
    change s.orderEmbOfFin rfl ⟨0,hk⟩ = u
    rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le _ _ hus)
      ((hmem _).1 (Finset.min'_mem _ _)).1.1
  have hak : a s.card = v := dif_neg (lt_irrefl _)
  have ha : Monotone a := by
    intro i j hij
    by_cases hj : j < s.card
    · have hi := hij.trans_lt hj
      simpa only [a, dif_pos hi, dif_pos hj] using
        e.monotone (show (⟨i, hi⟩ : Fin s.card) ≤ ⟨j, hj⟩ from hij)
    · by_cases hi : i < s.card
      · simpa only [a, dif_neg hj, dif_pos hi] using
          ((hmem _).1 (Finset.orderEmbOfFin_mem _ _ ⟨i, hi⟩)).1.2.le
      · simp [a, hi, hj]
  have hgap (i : ℕ) (hi : i < s.card) (x : ℝ) (hx : x ∈ Ioo (a i) (a (i+1))) :
      d x ≠ 0 := by
    intro hx0
    have hx' : x ∈ s := (hmem _).2 ⟨⟨(by rw [← ha0]; exact (ha (Nat.zero_le i)).trans hx.1.le),
        (by rw [← hak]; exact hx.2.trans_le (ha hi))⟩, hx0⟩
    obtain ⟨j, hj⟩ : x ∈ Set.range e := by
      rwa [show Set.range e = (s : Set ℝ) from Finset.range_orderEmbOfFin _ _]
    have hij : i < j.val := by
      change (⟨i,hi⟩ : Fin s.card) < j
      apply e.strictMono.lt_iff_lt.mp
      simpa only [a, dif_pos hi, hj] using hx.1
    have hle : e ⟨i+1, (Nat.succ_le_of_lt hij).trans_lt j.isLt⟩ ≤ x := by
      rw [← hj]
      exact e.monotone (show (⟨i+1, (Nat.succ_le_of_lt hij).trans_lt j.isLt⟩ : Fin s.card) ≤ j from hij)
    exact (not_lt_of_ge hle) (by simpa only [a, dif_pos ((Nat.succ_le_of_lt hij).trans_lt j.isLt)] using hx.2)
  have bound := critical_arc_weighted f d a s.card c p hp hk.ne' hd hf ha hgap
  simpa only [ha0, hak, s] using bound

/-- Periodic critical-point bound with count and integrals over the same fixed period.
The base point zero need not be critical. -/
theorem periodic_critical_count_weighted (f d : ℝ → ℝ) (T c p : ℝ)
    (hp : 0 < p) (hT : 0 < T) (hper : Function.Periodic f T)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (hfin : {x : ℝ | x ∈ Ico 0 T ∧ d x = 0}.Finite) :
    (hfin.toFinset.card : ℝ) *
      (2 * (((∫ x in 0..T, |d x|)/(hfin.toFinset.card : ℝ))/2)^(p+1)/(p+1)) ≤
      ∫ x in 0..T, |f x-c|^p * |d x| := by
  classical
  have hdp : Function.Periodic d T := fun x =>
    ((by simpa only [show (fun y => f (y+T)) = f from funext hper] using
        (hf (x+T)).comp_add_const x T :
        HasDerivAt f (d (x+T)) x)).unique (hf x)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hT hfc.continuousOn
    (by simpa using (hper 0).symm) (fun x _ => hf x)
  let α := {x : ℝ | x ∈ Ico 0 T ∧ d x = 0}
  let β := {x : ℝ | x ∈ Ico u (u+T) ∧ d x = 0}
  let wrap (x : ℝ) := if x < u then x + T else x
  have hbij : BijOn wrap α β := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨hx,h0⟩
      dsimp [wrap]
      split_ifs with hx'
      · exact ⟨⟨by linarith [hu.2, hx.1], by linarith⟩, (hdp x).trans h0⟩
      · exact ⟨⟨le_of_not_gt hx', by linarith [hu.1, hx.2]⟩, h0⟩
    · rintro x ⟨hx,_⟩ y ⟨hy,_⟩
      dsimp [wrap]
      split_ifs <;> intro H <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · rintro y ⟨hy,h0⟩
      by_cases h : y < T
      · exact ⟨y, ⟨⟨hu.1.le.trans hy.1,h⟩, h0⟩, dif_neg (not_lt.mpr hy.1)⟩
      · have h' : y-T < u := by linarith [hy.2]
        refine ⟨y-T, ⟨⟨by linarith [not_lt.mp h], by linarith [hy.2, hu.2]⟩, ?_⟩, ?_⟩
        · simpa only [sub_add_cancel] using (hdp (y-T)).symm.trans (by simpa only [sub_add_cancel] using h0)
        · simp [wrap,h']
  have hfin' : β.Finite := hbij.finite_iff_finite.mp hfin
  have hcard : hfin'.toFinset.card = hfin.toFinset.card := by
    simpa only [Set.ncard_eq_toFinset_card α hfin, Set.ncard_eq_toFinset_card β hfin'] using
      hbij.ncard_eq.symm
  have h := critical_count_weighted f d u (u+T) c p hp (by linarith) hu0 hd hf hfin'
  have hdpA : Function.Periodic (fun x => |d x|) T := fun x => congrArg abs (hdp x)
  have hfpA : Function.Periodic (fun x => |f x-c|^p * |d x|) T := fun x => by
    simp only [hper x, hdp x]
  rw [hdpA.intervalIntegral_add_eq u 0, hfpA.intervalIntegral_add_eq u 0, hcard, zero_add] at h
  exact h

#print axioms periodic_critical_count_weighted

/-- Finite derivative exponent version, including the explicit coefficient.
The parameters are the moment exponent p and derivative exponent q. -/
theorem periodic_critical_count_holder (f d : ℝ → ℝ) (T c p q : ℝ)
    (hp : 0 < p) (hq : 1 < q) (hT : 0 < T) (hper : Function.Periodic f T)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (hfin : {x : ℝ | x ∈ Ico 0 T ∧ d x = 0}.Finite) :
    let r := p / Real.conjExponent q
    (hfin.toFinset.card : ℝ) *
      (2 * (((∫ x in 0..T, |d x|)/(hfin.toFinset.card : ℝ))/2)^(r+1)/(r+1)) ≤
        (∫ x in 0..T, |f x-c|^p) ^ (1 / Real.conjExponent q) *
        (∫ x in 0..T, |d x|^q) ^ (1 / q) := by
  dsimp only
  let Q := Real.conjExponent q
  let r := p / Q
  have hqQ : q.HolderConjugate Q := Real.HolderConjugate.conjExponent hq
  have hQ : 0 < Q := hqQ.symm.pos
  have hr : 0 < r := div_pos hp hQ
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume.restrict (Ioc 0 T)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmem (g : ℝ → ℝ) (hg : Continuous g) (s : ℝ) :
      MemLp g (ENNReal.ofReal s) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := g) (s := Icc (0:ℝ) T) hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))
  let g (x : ℝ) := |f x-c|^r
  have hg : Continuous g := (Real.continuous_rpow_const hr.le).comp
    ((hfc.sub (continuous_const (y := c))).abs)
  have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hqQ.symm
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (f x-c)) r :
      0 ≤ᵐ[μ] g)
    (Filter.Eventually.of_forall fun x => abs_nonneg (d x) : 0 ≤ᵐ[μ] fun x => |d x|)
    (hmem g hg Q) (hmem _ hd.abs q)
  have hpow (x : ℝ) : g x ^ Q = |f x-c|^p := by
    dsimp [g]
    rw [← Real.rpow_mul (abs_nonneg (f x-c)), show r * Q = p by exact div_mul_cancel₀ p hQ.ne']
  simp only [hpow, μ, ← intervalIntegral.integral_of_le hT.le] at hh
  exact (periodic_critical_count_weighted f d T c r hr hT hper hd hf hfin).trans hh

#print axioms periodic_critical_count_holder

/-- Infinite derivative exponent version with the explicit coefficient. -/
theorem periodic_critical_count_sup (f d : ℝ → ℝ) (T c p M : ℝ)
    (hp : 0 < p) (hT : 0 < T) (hper : Function.Periodic f T)
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (hfin : {x : ℝ | x ∈ Ico 0 T ∧ d x = 0}.Finite)
    (hM : ∀ x, |d x| ≤ M) :
    (hfin.toFinset.card : ℝ) *
      (2 * (((∫ x in 0..T, |d x|)/(hfin.toFinset.card : ℝ))/2)^(p+1)/(p+1)) ≤
        M * ∫ x in 0..T, |f x-c|^p := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hg : Continuous (fun x => |f x-c|^p) := (Real.continuous_rpow_const hp.le).comp
    ((hfc.sub (continuous_const (y := c))).abs)
  refine (periodic_critical_count_weighted f d T c p hp hT hper hd hf hfin).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT.le
    ((hg.mul hd.abs).intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
    (fun x _ => by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x) (Real.rpow_nonneg (abs_nonneg _) _))

#print axioms signed_partition_weighted
#print axioms periodic_critical_count_sup

noncomputable def smoothTriangle (a x : ℝ) : ℝ := Real.arcsin (-a * Real.cos x)
noncomputable def smoothTriangleDeriv (a x : ℝ) : ℝ :=
  a * Real.sin x / Real.sqrt (1 - (-a * Real.cos x)^2)

theorem smoothTriangle_periodic (a : ℝ) :
    Function.Periodic (smoothTriangle a) (2 * Real.pi) := by
  intro x
  simp only [smoothTriangle, Real.cos_add_two_pi]

private theorem smoothTriangle_inner (a x : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    |(-a * Real.cos x)| < 1 := by
  rw [abs_mul, abs_neg, abs_of_pos ha₀]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) ha₀.le).trans_lt (by simpa using ha₁)

theorem smoothTriangle_hasDerivAt (a x : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    HasDerivAt (smoothTriangle a) (smoothTriangleDeriv a x) x := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (smoothTriangle_inner a x ha₀ ha₁)
  have H := (Real.hasDerivAt_arcsin hl.ne' hr.ne).comp x
    ((Real.hasDerivAt_cos x).const_mul (-a))
  change HasDerivAt (Real.arcsin ∘ fun y => -a * Real.cos y) (smoothTriangleDeriv a x) x
  rw [show smoothTriangleDeriv a x = 1 / Real.sqrt (1 - (-a * Real.cos x)^2) * (-a * -Real.sin x) by
    unfold smoothTriangleDeriv; ring]
  exact H

theorem smoothTriangleDeriv_continuous (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    Continuous (smoothTriangleDeriv a) := by
  unfold smoothTriangleDeriv
  apply (continuous_const.mul Real.continuous_sin).div
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_const.mul Real.continuous_cos).pow 2)))
  intro x
  apply Real.sqrt_ne_zero'.2
  change 0 < 1 - (-a * Real.cos x)^2
  obtain ⟨hl, hr⟩ := abs_lt.mp (smoothTriangle_inner a x ha₀ ha₁)
  nlinarith

theorem smoothTriangleDeriv_bound (a x : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    |smoothTriangleDeriv a x| ≤ 1 := by
  have hc := Real.sin_sq_add_cos_sq x
  have ha₂ : a^2 ≤ 1 := by nlinarith
  have hn : 0 ≤ 1 - (-a * Real.cos x)^2 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp (smoothTriangle_inner a x ha₀ ha₁)
    nlinarith
  have hd : 0 < Real.sqrt (1 - (-a * Real.cos x)^2) := Real.sqrt_pos.2 (by
    obtain ⟨hl, hr⟩ := abs_lt.mp (smoothTriangle_inner a x ha₀ ha₁)
    nlinarith)
  rw [smoothTriangleDeriv, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
  have hh : (a * Real.sin x)^2 ≤ 1 - (-a * Real.cos x)^2 := by
    nlinarith [congrArg (fun y => a^2*y) hc]
  nlinarith [sq_abs (a * Real.sin x), Real.sq_sqrt hn, abs_nonneg (a * Real.sin x)]

private theorem smoothTriangleDeriv_zero_iff (a x : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    smoothTriangleDeriv a x = 0 ↔ Real.sin x = 0 := by
  have hd : 0 < Real.sqrt (1 - (-a * Real.cos x)^2) := Real.sqrt_pos.2 (by
    obtain ⟨hl, hr⟩ := abs_lt.mp (smoothTriangle_inner a x ha₀ ha₁)
    nlinarith)
