import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
open scoped BigOperators
namespace Stein61

theorem sin_grid_telescope (a h : ℝ) (n : ℕ) :
    (2 * Real.sin (h/2)) * (∑ j ∈ Finset.range n, Real.sin (a + (j : ℝ) * h)) =
      Real.cos (a-h/2) - Real.cos (a+(n:ℝ)*h-h/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    have step : (2 * Real.sin (h/2)) * Real.sin (a+(n:ℝ)*h) =
        Real.cos (a+(n:ℝ)*h-h/2) - Real.cos (a+((n:ℝ)+1)*h-h/2) := by
      rw [show a+((n:ℝ)+1)*h-h/2 = (a+(n:ℝ)*h)+h/2 by ring,
        Real.cos_sub (a+(n:ℝ)*h) (h/2), Real.cos_add (a+(n:ℝ)*h) (h/2)]
      ring
    rw [step]
    ring

theorem finite_grid_absolute_sine (q : ℕ) (hq : 0 < q) (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((∑ j ∈ Finset.range q, |Real.sin (Real.pi*(z+(j:ℝ))/q)|) / (q:ℝ)) =
      Real.cos (Real.pi*(z-1/2)/q) / ((q:ℝ)*Real.sin (Real.pi/(2*(q:ℝ)))) := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have hhalf : 0 < Real.pi / (2*(q:ℝ)) := by positivity
  have hhalf' : Real.pi / (2*(q:ℝ)) < Real.pi :=
    (div_lt_iff₀ (by positivity : (0:ℝ) < 2*(q:ℝ))).2 (by nlinarith [Real.pi_pos])
  have hh : 0 < Real.sin (Real.pi / (2*(q:ℝ))) := Real.sin_pos_of_pos_of_lt_pi hhalf hhalf'
  have ha (j : ℕ) (hj : j ∈ Finset.range q) :
      |Real.sin (Real.pi*(z+(j:ℝ))/q)| =
        Real.sin (Real.pi*z/q + (j:ℝ)*(Real.pi/q)) := by
    have hjlt : j < q := Finset.mem_range.mp hj
    have hj' : ((j:ℝ)+1) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hjlt
    have lo : 0 ≤ Real.pi*(z+(j:ℝ))/q := by positivity
    have hi : Real.pi*(z+(j:ℝ))/q ≤ Real.pi :=
      (div_le_iff₀ hqr).2 (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi lo hi)]
    congr 1
    ring
  rw [Finset.sum_congr rfl ha]
  have ht := sin_grid_telescope (Real.pi*z/q) (Real.pi/q) q
  have hx : Real.pi*z/q - Real.pi/q/2 = Real.pi*(z-1/2)/q := by ring
  have hy : Real.pi*z/q + (q:ℝ)*(Real.pi/q) - Real.pi/q/2 =
      Real.pi*(z-1/2)/q + Real.pi := by
    field_simp
    ring
  have hw : Real.pi/q/2 = Real.pi/(2*(q:ℝ)) := by ring
  rw [hx, hy, hw, Real.cos_add_pi] at ht
  apply (div_eq_div_iff hqr.ne' (mul_ne_zero hqr.ne' hh.ne')).2
  nlinarith


noncomputable def gridSine (q : ℕ) (z : ℝ) : ℝ :=
  (∑ j ∈ Finset.range q, |Real.sin (Real.pi*(z+(j:ℝ))/q)|) / (q:ℝ)

theorem gridSine_periodic (q : ℕ) (hq : 0 < q) :
    Function.Periodic (gridSine q) 1 := by
  match q, hq with
  | n+1, _ =>
    intro z
    have hn : ((n+1 : ℕ):ℝ) ≠ 0 := by positivity
    let f (j : ℕ) := |Real.sin (Real.pi*(z+(j:ℝ))/(↑(n+1 : ℕ):ℝ))|
    have hf : f (n+1) = f 0 := by
      dsimp [f]
      rw [Nat.cast_zero, add_zero, show Real.pi*(z+(↑(n+1 : ℕ):ℝ))/(↑(n+1 : ℕ):ℝ) =
        Real.pi*z/(↑(n+1 : ℕ):ℝ)+Real.pi by field_simp,
        Real.sin_add_pi, abs_neg]
    change (∑ j ∈ Finset.range (n+1),
      |Real.sin (Real.pi*((z+1)+(j:ℝ))/(↑(n+1 : ℕ):ℝ))|)/(↑(n+1 : ℕ):ℝ) =
      (∑ j ∈ Finset.range (n+1), f j)/(↑(n+1 : ℕ):ℝ)
    congr 1
    calc
      _ = ∑ j ∈ Finset.range (n+1), f (j+1) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        simp only [Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      _ = (∑ j ∈ Finset.range n, f (j+1)) + f (n+1) := Finset.sum_range_succ _ _
      _ = (∑ j ∈ Finset.range n, f (j+1)) + f 0 := by rw [hf]
      _ = _ := (Finset.sum_range_succ' f n).symm

theorem gridSine_exact (q : ℕ) (hq : 0 < q) (z : ℝ) :
    gridSine q z = Real.cos (Real.pi*(Int.fract z - 1/2)/q) /
      ((q:ℝ)*Real.sin (Real.pi/(2*(q:ℝ)))) := by
  have h : gridSine q (Int.fract z) = gridSine q z := by
    rw [← Int.self_sub_floor]
    simpa using (gridSine_periodic q hq).sub_int_mul_eq (x:=z) ⌊z⌋
  rw [← h]
  exact finite_grid_absolute_sine q hq (Int.fract z)
    (Int.fract_nonneg z) (Int.fract_lt_one z).le


open Filter
open scoped Topology

theorem mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

theorem gridSine_sinc_factor (q : ℕ) (hq : 0 < q) (z : ℝ) :
    (q:ℝ)^2 * (gridSine q z - gridSine q 0) =
      (Real.pi * Int.fract z * (1-Int.fract z)) *
        (Real.sinc (Real.pi*Int.fract z/(2*(q:ℝ))) *
          Real.sinc (Real.pi*(1-Int.fract z)/(2*(q:ℝ))) /
          Real.sinc (Real.pi/(2*(q:ℝ)))) := by
  let s := Int.fract z
  let a := Real.pi / (2*(q:ℝ))
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < Real.pi :=
    (div_lt_iff₀ (by positivity : (0:ℝ) < 2*(q:ℝ))).2 (by nlinarith [Real.pi_pos])
  have hsin : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
  have hsinc : Real.sinc a ≠ 0 := by rw [Real.sinc_of_ne_zero ha.ne']; exact div_ne_zero hsin ha.ne'
  rw [gridSine_exact q hq z, gridSine_exact q hq 0, Int.fract_zero]
  change (q:ℝ)^2 * (Real.cos (Real.pi*(s-1/2)/q)/((q:ℝ)*Real.sin a) -
    Real.cos (Real.pi*(0-1/2)/q)/((q:ℝ)*Real.sin a)) = _
  have hzero : Real.pi*(0-1/2)/(q:ℝ) = -a := by dsimp [a]; ring
  have hplus : (Real.pi*(s-1/2)/(q:ℝ) + a)/2 = a*s := by dsimp [a]; ring
  have hminus : (Real.pi*(s-1/2)/(q:ℝ) - a)/2 = -(a*(1-s)) := by dsimp [a]; ring
  have hsa : Real.pi*s/(2*(q:ℝ)) = a*s := by dsimp [a]; ring
  have hsb : Real.pi*(1-s)/(2*(q:ℝ)) = a*(1-s) := by dsimp [a]; ring
  rw [hzero, Real.cos_neg, div_sub_div_same, Real.cos_sub_cos, hplus, hminus, Real.sin_neg,
      ← mul_sinc_eq_sin (a*s), ← mul_sinc_eq_sin (a*(1-s)), ← mul_sinc_eq_sin a,
      hsa, hsb]
  change _ = (Real.pi*s*(1-s))*(Real.sinc (a*s)*Real.sinc (a*(1-s))/Real.sinc a)
  field_simp
  dsimp only [a]
  field_simp

theorem gridSine_rescaled_limit (z : ℝ) :
    Tendsto (fun q : ℕ => (q:ℝ)^2*(gridSine q z-gridSine q 0)) atTop
      (𝓝 (Real.pi*Int.fract z*(1-Int.fract z))) := by
  let s := Int.fract z
  let a (q : ℕ) := Real.pi/(2*(q:ℝ))
  have hinv : Tendsto (fun q : ℕ => (q:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have ha : Tendsto a atTop (𝓝 0) := by
    have hA := hinv.const_mul (Real.pi*(2:ℝ)⁻¹)
    rw [mul_zero] at hA
    refine hA.congr' (Eventually.of_forall fun q => ?_)
    dsimp [a]
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  have ha0 : Tendsto (fun q : ℕ => a q * s) atTop (𝓝 0) := by simpa using ha.mul_const s
  have ha1 : Tendsto (fun q : ℕ => a q * (1-s)) atTop (𝓝 0) := by
    simpa using ha.mul_const (1-s)
  have hsinc : ∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) →
      Tendsto (fun q : ℕ => Real.sinc (w q)) atTop (𝓝 1) := by
    intro w hw
    simpa [Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp hw
  have h0 := hsinc _ ha0
  have h1 := hsinc _ ha1
  have h := ((h0.mul h1).div (hsinc _ ha) one_ne_zero).const_mul (Real.pi*s*(1-s))
  have hlim : Tendsto (fun q : ℕ => (Real.pi*s*(1-s)) *
      (Real.sinc (a q*s)*Real.sinc (a q*(1-s))/Real.sinc (a q))) atTop
      (𝓝 (Real.pi*s*(1-s))) := by simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  rw [gridSine_sinc_factor q hq]
  dsimp only [a, s]
  rw [show Real.pi/(2*(q:ℝ))*Int.fract z = Real.pi*Int.fract z/(2*(q:ℝ)) by ring,
      show Real.pi/(2*(q:ℝ))*(1-Int.fract z) = Real.pi*(1-Int.fract z)/(2*(q:ℝ)) by ring]


noncomputable def absoluteSine (x : ℝ) : ℝ := |Real.sin (Real.pi*x)|

theorem absoluteSine_periodic : Function.Periodic absoluteSine 1 := by
  intro x
  simp only [absoluteSine, mul_add, mul_one, Real.sin_add_pi, abs_neg]

/-- The original summand has an exact expansion in a small normalized window:
only multiples of the reduced denominator can cross a cusp. -/
theorem absoluteSine_rat_add (p q k : ℕ) (hq : 0 < q) (v : ℝ)
    (hv : |v| ≤ 1/(q:ℝ)) :
    absoluteSine (((k:ℝ)*p)/q+v) =
      if (k*p)%q = 0 then absoluteSine v else
        absoluteSine (((k:ℝ)*p)/q) * Real.cos (Real.pi*v) +
        Real.cos (Real.pi*((k*p)%q:ℕ)/q) * Real.sin (Real.pi*v) := by
  let r := (k*p)%q
  let w := (k*p)/q
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hcast : (r:ℝ)+(q:ℝ)*(w:ℝ) = (k:ℝ)*(p:ℝ) := by
    exact_mod_cast Nat.mod_add_div (k*p) q
  have hbase : ((k:ℝ)*p)/q = (r:ℝ)/q + (w:ℝ) := by
    apply (div_eq_iff hqr.ne').2
    rw [← hcast]
    field_simp
  have hp' (y : ℝ) : absoluteSine (y + (w:ℝ)) = absoluteSine y := by
    simpa using (absoluteSine_periodic.int_mul (w:ℤ)) y
  have hshift : absoluteSine (((k:ℝ)*p)/q+v) = absoluteSine ((r:ℝ)/q+v) := by
    rw [hbase, add_right_comm, hp']
  rw [hshift, hbase, hp']
  by_cases hr : r = 0
  · change absoluteSine ((r:ℝ)/q+v) = if r=0 then absoluteSine v else _
    rw [if_pos hr, hr]
    simp
  · have h1 : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have h2 : (r:ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt (k*p) hq)
    have vmin := (abs_le.mp hv).1
    have vmax := (abs_le.mp hv).2
    have h3 : 1/(q:ℝ) ≤ (r:ℝ)/(q:ℝ) := div_le_div_of_nonneg_right h1 hqr.le
    have h4 : (r:ℝ)/(q:ℝ) + 1/(q:ℝ) ≤ 1 := by
      rw [← add_div, div_le_iff₀ hqr]
      simpa using h2
    have hl : 0 ≤ (r:ℝ)/(q:ℝ)+v := by linarith
    have hu : (r:ℝ)/(q:ℝ)+v ≤ 1 := by linarith
    have hp0 : 0 ≤ (r:ℝ)/(q:ℝ) := by positivity
    have hp1 : (r:ℝ)/(q:ℝ) ≤ 1 := by
      apply (div_le_iff₀ hqr).2
      linarith
    have split (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
        absoluteSine x = Real.sin (Real.pi*x) := by
      apply abs_of_nonneg
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      simpa using mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le
    change absoluteSine ((r:ℝ)/q+v) = if r = 0 then absoluteSine v else _
    rw [if_neg hr, split _ hl hu, split _ hp0 hp1, mul_add, Real.sin_add]
    rw [show Real.pi*((r:ℝ)/q) = Real.pi*(r:ℝ)/q by ring]


theorem cos_taylor_error (x : ℝ) : |Real.cos x - 1 + x^2/2| ≤ |x|^4/24 := by
  have hc : Real.cos x = 1-2*(Real.sin (x/2))^2 := by
    calc
      _ = Real.cos (2*(x/2)) := by congr 1; ring
      _ = _ := by rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (x/2)]
  have hprod : Real.cos x - 1 + x^2/2 =
      2*((x/2)-Real.sin (x/2))*((x/2)+Real.sin (x/2)) := by rw [hc]; ring
  have ha : |x/2 - Real.sin (x/2)| ≤ |x/2|^3/6 := Real.abs_sub_sin_le _
  have hb : |x/2 + Real.sin (x/2)| ≤ 2* |x/2| := by
    calc
      _ ≤ |x/2|+|Real.sin (x/2)| := abs_add_le _ _
      _ ≤ 2* |x/2| := by linarith [Real.abs_sin_le_abs (x:=x/2)] 
  calc
    _ = 2* |x/2-Real.sin (x/2)| * |x/2+Real.sin (x/2)| := by rw [hprod, abs_mul, abs_mul]; norm_num
    _ ≤ 2*(|x/2|^3/6)*(2* |x/2|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (abs_nonneg _) (by positivity)
    _ = |x|^4/24 := by rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]; ring

noncomputable def cosinePhase (p q k : ℕ) : ℝ :=
  Real.cos (Real.pi*((k*p)%q:ℕ)/q)

noncomputable def summandTaylor (p q k : ℕ) (v : ℝ) : ℝ :=
  if (k*p)%q = 0 then Real.pi* |v| else
    cosinePhase p q k * (Real.pi*v) -
    absoluteSine (((k:ℝ)*p)/q)*(Real.pi*v)^2/2

theorem absoluteSine_rat_taylor (p q k : ℕ) (hq : 0 < q) (v : ℝ)
    (hv : |v| ≤ 1/(q:ℝ)) :
    |absoluteSine (((k:ℝ)*p)/q+v) - absoluteSine (((k:ℝ)*p)/q) -
      summandTaylor p q k v| ≤ |Real.pi*v|^3/6 + |Real.pi*v|^4/24 := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  rw [absoluteSine_rat_add p q k hq v hv]
  unfold summandTaylor
  split_ifs with hz
  · have hw : ((k:ℝ)*p)/q = ((k*p)/q:ℕ) := by
      apply (div_eq_iff hqR.ne').2
      have h : q * ((k*p)/q) = k*p := by simpa [hz] using Nat.mod_add_div (k*p) q
      exact_mod_cast (by simpa [Nat.mul_comm] using h.symm : k*p = ((k*p)/q)*q)
    rw [hw]
    have hzero : absoluteSine ((↑((k*p)/q):ℝ)) = 0 := by
      have hz' := absoluteSine_periodic.nat_mul_eq ((k*p)/q)
      simpa [absoluteSine] using hz'
    rw [hzero, sub_zero, absoluteSine,
      show Real.pi*|v| = |Real.pi*v| by rw [abs_mul, abs_of_nonneg Real.pi_pos.le]]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      ((by simpa [abs_sub_comm] using Real.abs_sub_sin_le (Real.pi*v) :
        |Real.sin (Real.pi*v) - Real.pi*v| ≤ |Real.pi*v|^3/6).trans
        (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ |Real.pi*v|^4/24)))
  · let x := Real.pi*v
    let a := absoluteSine (((k:ℝ)*p)/q)
    let b := cosinePhase p q k
    have ha : |a| ≤ 1 := by
      dsimp [a, absoluteSine]
      rw [abs_abs]
      exact Real.abs_sin_le_one _
    have hb : |b| ≤ 1 := by
      dsimp [b, cosinePhase]
      exact Real.abs_cos_le_one _
    change |a*Real.cos x+b*Real.sin x-a-(b*x-a*x^2/2)| ≤ |x|^3/6+|x|^4/24
    rw [show a*Real.cos x+b*Real.sin x-a-(b*x-a*x^2/2) =
      b*(Real.sin x-x) + a*(Real.cos x-1+x^2/2) by ring]
    calc
      _ ≤ |b| * |Real.sin x-x| + |a| * |Real.cos x-1+x^2/2| := by
        rw [← abs_mul b (Real.sin x-x), ← abs_mul a (Real.cos x-1+x^2/2)]
        exact abs_add_le _ _
      _ ≤ _ := add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) hb).trans (by simpa [abs_sub_comm] using Real.abs_sub_sin_le x))
        ((mul_le_of_le_one_left (abs_nonneg _) ha).trans (cos_taylor_error x))


noncomputable def amusing (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, absoluteSine ((i+1:ℕ)*x)/(i+1:ℕ)

noncomputable def phaseLinear (p q k : ℕ) (u : ℝ) : ℝ :=
  if (k*p)%q = 0 then |u| else cosinePhase p q k*u

noncomputable def phaseQuadratic (p q k : ℕ) : ℝ :=
  if (k*p)%q = 0 then 0 else (k:ℝ)*absoluteSine (((k:ℝ)*p)/q)

theorem amusing_taylor_near_rational (p q n : ℕ) (hq : 0 < q) (hn : 0 < n)
    (u : ℝ) (hu : |u| ≤ 1) :
    |amusing n ((p:ℝ)/q+u/((n:ℝ)*q)) - amusing n ((p:ℝ)/q) -
      (Real.pi/((n:ℝ)*q) * (∑ i ∈ Finset.range n, phaseLinear p q (i+1) u) -
        ((Real.pi*u)^2/(2*((n:ℝ)*q)^2)) * (∑ i ∈ Finset.range n, phaseQuadratic p q (i+1)))| ≤
      (Real.pi/q)^3/6 + (Real.pi/q)^4/24 := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let K (i : ℕ) : ℝ := ↑(i+1 : ℕ)
  let D := (n:ℝ)*(q:ℝ)
  have hD : 0 < D := by positivity
  let v (i : ℕ) := K i*u/D
  let T := Real.pi/(q:ℝ)
  have hT : 0 ≤ T := by positivity
  let E := T^3/6+T^4/24
  have hE : 0 ≤ E := by positivity
  have hK (i : ℕ) : 0 < K i := by dsimp [K]; positivity
  have hKv (i : ℕ) (hi : i ∈ Finset.range n) : |v i| ≤ 1/(q:ℝ) := by
    have hKn : K i ≤ (n:ℝ) := by
      dsimp [K]
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    dsimp [v, D]
    rw [abs_div, abs_mul, abs_of_nonneg (hK i).le, abs_of_nonneg hD.le]
    apply (div_le_iff₀ hD).2
    calc
      _ ≤ (n:ℝ)*1 := mul_le_mul hKn hu (abs_nonneg _) hnR.le
      _ = (1/(q:ℝ))*((n:ℝ)*q) := by field_simp
  have hscalar (i : ℕ) :
      summandTaylor p q (i+1) (v i) / K i =
        Real.pi/D * phaseLinear p q (i+1) u -
          ((Real.pi*u)^2/(2*D^2))*phaseQuadratic p q (i+1) := by
    unfold summandTaylor phaseLinear phaseQuadratic
    split_ifs
    · simp only [v, abs_div, abs_mul, abs_of_nonneg (hK i).le, abs_of_nonneg hD.le, mul_zero, sub_zero]
      field_simp [(hK i).ne']
    · dsimp only [v, K]
      field_simp
  have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
      |(absoluteSine (K i*((p:ℝ)/q+u/D)) - absoluteSine (K i*((p:ℝ)/q)) -
        summandTaylor p q (i+1) (v i))/K i| ≤ E/(n:ℝ) := by
    have st := absoluteSine_rat_taylor p q (i+1) hq (v i) (hKv i hi)
    have ha : K i*((p:ℝ)/q+u/D) = K i*p/q + v i := by dsimp [v]; ring
    have hb : K i*((p:ℝ)/q) = K i*p/q := by ring
    change |absoluteSine (K i*p/q+v i) - absoluteSine (K i*p/q) -
      summandTaylor p q (i+1) (v i)| ≤ |Real.pi*v i|^3/6+|Real.pi*v i|^4/24 at st
    rw [ha,hb,abs_div,abs_of_nonneg (hK i).le]
    refine (div_le_div_of_nonneg_right st (hK i).le).trans ?_
    have hT1 : |Real.pi*v i| ≤ T := by
      rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
      simpa only [T, div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left (hKv i hi) Real.pi_pos.le
    have hT2 : |Real.pi*v i| / K i ≤ T/(n:ℝ) := by
      dsimp only [v,T]
      rw [abs_mul, abs_of_nonneg Real.pi_pos.le, abs_div, abs_mul,
        abs_of_nonneg (hK i).le, abs_of_nonneg hD.le]
      calc
        _ ≤ (Real.pi*(K i*1/D)) / K i := by gcongr
        _ = _ := by dsimp [D]; field_simp [(hK i).ne']
    calc
      _ = (|Real.pi*v i|/K i) * (|Real.pi*v i|^2/6+|Real.pi*v i|^3/24) := by ring
      _ ≤ (T/(n:ℝ))*(T^2/6+T^3/24) := by gcongr
      _ = E/(n:ℝ) := by dsimp [E]; ring
  have hs :
      amusing n ((p:ℝ)/q+u/D) - amusing n ((p:ℝ)/q) -
      (Real.pi/D * (∑ i ∈ Finset.range n, phaseLinear p q (i+1) u) -
        ((Real.pi*u)^2/(2*D^2)) * (∑ i ∈ Finset.range n, phaseQuadratic p q (i+1))) =
      ∑ i ∈ Finset.range n,
        (absoluteSine (K i*((p:ℝ)/q+u/D)) - absoluteSine (K i*((p:ℝ)/q)) -
          summandTaylor p q (i+1) (v i))/K i := by
    simp only [amusing, K, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_div, sub_div, hscalar]
  rw [hs]
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        |(absoluteSine (K i*((p:ℝ)/q+u/D)) - absoluteSine (K i*((p:ℝ)/q)) -
          summandTaylor p q (i+1) (v i))/K i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, E/(n:ℝ) := Finset.sum_le_sum hterm
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change (n:ℝ) * (E/(n:ℝ)) = E
      field_simp


theorem sum_mod_mul_perm (p q : ℕ) (hq : 0 < q) (hpq : p.Coprime q) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range q, f ((i*p)%q)) = ∑ i ∈ Finset.range q, f i := by
  let σ (i : Fin q) : Fin q := ⟨(↑i*p)%q, Nat.mod_lt _ hq⟩
  have hσ : Function.Injective σ := by
    intro i j h
    have hm : ((i:ℕ)*p) ≡ ((j:ℕ)*p) [MOD q] := congrArg Fin.val h
    have hm' := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_iff_gcd_eq_one.mp hpq.symm) hm
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm'
  let e := Equiv.ofBijective σ ⟨hσ, Finite.surjective_of_injective hσ⟩
  have he := e.sum_comp (fun i : Fin q => f i)
  change (∑ i : Fin q, f (((i:ℕ)*p)%q)) = ∑ i : Fin q, f i at he
  calc
    _ = ∑ i : Fin q, f (((i:ℕ)*p)%q) := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ i : Fin q, f i := he
    _ = _ := Fin.sum_univ_eq_sum_range _ _

theorem period_prefix_bound (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ)
    (hp : Function.Periodic f q) (hz : (∑ i ∈ Finset.range q, f i) = 0)
    (hf : ∀ i : ℕ, |f i| ≤ 1) (n : ℕ) :
    |∑ i ∈ Finset.range n, f i| ≤ (q:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < q
    · calc
        _ ≤ ∑ i ∈ Finset.range n, |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (n:ℝ) := by
          simpa using Finset.sum_le_sum (s:=Finset.range n) (fun i _ => hf i)
        _ ≤ (q:ℝ) := by exact_mod_cast hn.le
    · let m := n-q
      have hqn : q+m = n := by omega
      have hm : m < n := by omega
      have hsum : (∑ i ∈ Finset.range (q+m), f i) = ∑ i ∈ Finset.range m, f i := by
        rw [Finset.sum_range_add, hz, zero_add]
        apply Finset.sum_congr rfl
        intro i _
        simpa only [add_comm] using hp i
      rw [← hqn, hsum]
      exact ih m hm

theorem weighted_prefix_identity (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i+1:ℕ):ℝ)*f i) =
      (n:ℝ)*(∑ i ∈ Finset.range n, f i) -
        ∑ j ∈ Finset.range n, (∑ i ∈ Finset.range j, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

theorem period_weighted_bound (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ)
    (hp : Function.Periodic f q) (hz : (∑ i ∈ Finset.range q, f i) = 0)
    (hf : ∀ i : ℕ, |f i| ≤ 1) (n : ℕ) :
    |∑ i ∈ Finset.range n, ((i+1:ℕ):ℝ)*f i| ≤ 2*(n:ℝ)*q := by
  let S (j : ℕ) := ∑ i ∈ Finset.range j, f i
  have hS (j : ℕ) : |S j| ≤ (q:ℝ) := period_prefix_bound q hq f hp hz hf j
  rw [weighted_prefix_identity]
  change |(n:ℝ)*S n - ∑ j ∈ Finset.range n, S j| ≤ 2*(n:ℝ)*q
  calc
    _ ≤ |(n:ℝ)*S n| + |∑ j ∈ Finset.range n, S j| := abs_sub _ _
    _ = (n:ℝ)*|S n| + |∑ j ∈ Finset.range n, S j| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
    _ ≤ (n:ℝ)*q + ∑ j ∈ Finset.range n, |S j| :=
      add_le_add (mul_le_mul_of_nonneg_left (hS n) (by positivity)) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      have h := Finset.sum_le_sum (s:=Finset.range n) (fun j _ => hS j)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      nlinarith


theorem absoluteSine_rat_mod (p q k : ℕ) (hq : 0 < q) :
    absoluteSine (((k:ℝ)*p)/q) = absoluteSine ((↑((k*p)%q):ℝ)/q) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  let r := (k*p)%q
  let w := (k*p)/q
  have hcast : (r:ℝ)+(q:ℝ)*(w:ℝ) = (k:ℝ)*(p:ℝ) := by exact_mod_cast Nat.mod_add_div (k*p) q
  have hbase : ((k:ℝ)*p)/q = (r:ℝ)/q + (w:ℝ) := by
    apply (div_eq_iff hqr.ne').2
    rw [← hcast]
    field_simp
  rw [hbase]
  simpa using (absoluteSine_periodic.nat_mul (w:ℕ)) ((r:ℝ)/q)

theorem phase_mod_add_period (p q k : ℕ) :
    ((k+q)*p)%q = (k*p)%q := by
  rw [Nat.add_mul, Nat.add_mul_mod_self_left]

theorem phaseQuadratic_eq (p q k : ℕ) (hq : 0 < q) :
    phaseQuadratic p q k = (k:ℝ)*absoluteSine (((k:ℝ)*p)/q) := by
  unfold phaseQuadratic
  split_ifs with hz
  · rw [absoluteSine_rat_mod p q k hq,hz]
    simp [absoluteSine]
  · rfl

theorem phase_sum_shift (q : ℕ) (f : ℕ → ℝ) (hp : Function.Periodic f q) :
    (∑ i ∈ Finset.range q, f (i+1)) = ∑ i ∈ Finset.range q, f i := by
  have h1 := Finset.sum_range_succ f q
  have h2 := Finset.sum_range_succ' f q
  have h3 : f q = f 0 := by simpa using hp 0
  linarith

theorem phase_amplitude_weighted (p q n : ℕ) (hq : 0 < q) (hp : p.Coprime q) :
    |(∑ i ∈ Finset.range n, phaseQuadratic p q (i+1)) -
         gridSine q 0 * ((n:ℝ)*((n:ℝ)+1)/2)| ≤ 2*(n:ℝ)*q := by
  let amp (k : ℕ) := absoluteSine (((k:ℝ)*p)/q)
  let A := gridSine q 0
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hampPeriod : Function.Periodic amp q := by
    intro k
    dsimp [amp]
    rw [absoluteSine_rat_mod p q (k+q) hq, phase_mod_add_period,
      ← absoluteSine_rat_mod p q k hq]
  have hamp (k : ℕ) : 0 ≤ amp k ∧ amp k ≤ 1 :=
    ⟨abs_nonneg _,Real.abs_sin_le_one _⟩
  have hmean : (∑ k ∈ Finset.range q, amp k) = (q:ℝ)*A := by
    simp_rw [amp, absoluteSine_rat_mod p q _ hq]
    rw [sum_mod_mul_perm p q hq hp (fun j : ℕ => absoluteSine ((j:ℝ)/q))]
    dsimp [A, gridSine, absoluteSine]
    simp only [zero_add]
    rw [show (q:ℝ)*((∑ j ∈ Finset.range q, |Real.sin (Real.pi*(j:ℝ)/q)|)/(q:ℝ)) =
      (∑ j ∈ Finset.range q, |Real.sin (Real.pi*(j:ℝ)/q)|) by field_simp]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    ring
  have hA0 : 0 ≤ A := by
    have h := Finset.sum_nonneg (s:=Finset.range q) (fun i _ => (hamp i).1)
    rw [hmean] at h
    exact nonneg_of_mul_nonneg_right h hqR
  have hA1 : A ≤ 1 := by
    have h := Finset.sum_le_sum (s:=Finset.range q) (fun i _ => (hamp i).2)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    rw [hmean] at h
    nlinarith
  let f (k : ℕ) := amp (k+1) - A
  have hfperiod : Function.Periodic f q := by
    intro k
    dsimp [f]
    rw [add_right_comm, hampPeriod]
  have hfmean : (∑ k ∈ Finset.range q, f k) = 0 := by
    dsimp [f]
    rw [Finset.sum_sub_distrib, phase_sum_shift _ _ hampPeriod, hmean]
    simp [nsmul_eq_mul]
  have hf (k : ℕ) : |f k| ≤ 1 := by
    have h := hamp (k+1)
    apply abs_le.mpr
    dsimp [f]
    constructor <;> linarith
  have hs : (∑ i ∈ Finset.range n, ((i+1:ℕ):ℝ)) = (n:ℝ)*((n:ℝ)+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hw := period_weighted_bound q hq f hfperiod hfmean hf n
  have heq : (∑ i ∈ Finset.range n, phaseQuadratic p q (i+1)) -
        A*((n:ℝ)*((n:ℝ)+1)/2) = ∑ i ∈ Finset.range n, ((i+1:ℕ):ℝ)*f i := by
    rw [← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [phaseQuadratic_eq p q _ hq]
    dsimp [amp, f]
    ring
  change |(∑ i ∈ Finset.range n, phaseQuadratic p q (i+1)) -
    A*((n:ℝ)*((n:ℝ)+1)/2)| ≤ _
  rwa [heq]


theorem cos_grid_sum (q : ℕ) (hq : 0 < q) :
    (∑ j ∈ Finset.range q, Real.cos (Real.pi*(j:ℝ)/q)) = 1 := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have ha : 0 < Real.pi/q/2 := by positivity
  have ha' : Real.pi/q/2 < Real.pi := by
    apply (div_lt_iff₀ (by norm_num)).2
    apply (div_lt_iff₀ hqr).2
    nlinarith [Real.pi_pos]
  have hs := (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
  have ht := sin_grid_telescope (Real.pi/2) (Real.pi/q) q
  rw [show Real.pi/2+(q:ℝ)*(Real.pi/q)-Real.pi/q/2 =
      (Real.pi/2-Real.pi/q/2)+Real.pi by field_simp; ring,
    Real.cos_add_pi, Real.cos_pi_div_two_sub] at ht
  have hsum :
      (∑ j ∈ Finset.range q, Real.sin (Real.pi/2 + (j:ℝ)*(Real.pi/q))) =
        ∑ j ∈ Finset.range q, Real.cos (Real.pi*(j:ℝ)/q) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show Real.pi/2+(j:ℝ)*(Real.pi/q) = Real.pi*(j:ℝ)/q+Real.pi/2 by ring,
      Real.sin_add_pi_div_two]
  rw [hsum] at ht
  have h2 : 2*Real.sin (Real.pi/q/2) ≠ 0 := mul_ne_zero (by norm_num) hs
  apply mul_left_cancel₀ h2
  nlinarith

theorem phase_linear_unweighted (p q n : ℕ) (hq : 0 < q) (hp : p.Coprime q)
    (u : ℝ) (hu : |u| ≤ 1) :
    |(∑ i ∈ Finset.range n, phaseLinear p q (i+1) u) -
        (n:ℝ)*|u|/(q:ℝ)| ≤ 2*(q:ℝ) := by
  let ph (k : ℕ) := phaseLinear p q k u
  let m := |u|/(q:ℝ)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have hm : 0 ≤ m ∧ m ≤ 1 := ⟨by positivity,
    (div_le_iff₀ hqR).2 (by simpa using hu.trans hq1)⟩
  have hphPeriod : Function.Periodic ph q := by
    intro k
    dsimp [ph, phaseLinear, cosinePhase]
    rw [phase_mod_add_period]
  have hphMean : (∑ k ∈ Finset.range q, ph k) = |u| := by
    let f (j : ℕ) := if j=0 then |u| else Real.cos (Real.pi*(j:ℝ)/q)*u
    change (∑ k ∈ Finset.range q, f ((k*p)%q)) = |u|
    rw [sum_mod_mul_perm p q hq hp f]
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have h := cos_grid_sum (q'+1) hq
    rw [Finset.sum_range_succ'] at h ⊢
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at h
    simp only [f, Nat.add_one_ne_zero, if_false, if_pos rfl]
    rw [← Finset.sum_mul, show (∑ k ∈ Finset.range q',
      Real.cos (Real.pi*((k+1:ℕ):ℝ)/(↑(q'+1:ℕ):ℝ))) = 0 by linarith]
    ring
  have hph (k : ℕ) : |ph k| ≤ 1 := by
    dsimp [ph, phaseLinear]
    split_ifs
    · simpa [abs_abs] using hu
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hu
  let g (k : ℕ) := (ph (k+1)-m)/2
  have hgPeriod : Function.Periodic g q := by
    intro k
    dsimp [g]
    rw [add_right_comm,hphPeriod]
  have hgMean : (∑ k ∈ Finset.range q, g k) = 0 := by
    simp only [g, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      phase_sum_shift _ _ hphPeriod, hphMean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [m]
    field_simp
    ring
  have hg (k : ℕ) : |g k| ≤ 1 := by
    have hh := abs_le.mp (hph (k+1))
    apply abs_le.mpr
    dsimp [g]
    constructor <;> linarith [hm.1, hm.2]
  have h := period_prefix_bound q hq g hgPeriod hgMean hg n
  have he : (∑ k ∈ Finset.range n, ph (k+1)) - (n:ℝ)*m =
      2*(∑ k ∈ Finset.range n, g k) := by
    simp only [g, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  change |(∑ k ∈ Finset.range n, ph (k+1))-(n:ℝ)*|u|/q| ≤ _
  rw [show (n:ℝ)*|u|/(q:ℝ) = (n:ℝ)*m by dsimp [m]; ring,
    he, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)


noncomputable def nearCusp (p q n : ℕ) (u : ℝ) : ℝ :=
  (q:ℝ)^2 * (amusing n ((p:ℝ)/q+u/((n:ℝ)*q)) - amusing n ((p:ℝ)/q))

theorem nearCusp_quantitative (p q n : ℕ) (hq : 0 < q) (hn : 0 < n)
    (hp : p.Coprime q) (u : ℝ) (hu : |u| ≤ 1) :
    |nearCusp p q n u -
      (Real.pi*|u| - ((Real.pi*u)^2/4)*gridSine q 0*(1+1/(n:ℝ)))| ≤
      (Real.pi^3/(6*(q:ℝ)) + Real.pi^4/(24*(q:ℝ)^2)) +
        (2*Real.pi*(q:ℝ)^2/(n:ℝ) + (Real.pi*u)^2*(q:ℝ)/(n:ℝ)) := by
  let a := Real.pi*(q:ℝ)/(n:ℝ)
  let b := (Real.pi*u)^2/(2*(n:ℝ)^2)
  let S := ∑ i ∈ Finset.range n, phaseLinear p q (i+1) u
  let W := ∑ i ∈ Finset.range n, phaseQuadratic p q (i+1)
  let S0 := (n:ℝ)*|u|/(q:ℝ)
  let W0 := gridSine q 0*((n:ℝ)*((n:ℝ)+1)/2)
  let R := Real.pi^3/(6*(q:ℝ)) + Real.pi^4/(24*(q:ℝ)^2)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hS : |S-S0| ≤ 2*(q:ℝ) := phase_linear_unweighted p q n hq hp u hu
  have hW : |W-W0| ≤ 2*(n:ℝ)*q := phase_amplitude_weighted p q n hq hp
  have hr : |nearCusp p q n u - (a*S-b*W)| ≤ R := by
    have h := mul_le_mul_of_nonneg_left (amusing_taylor_near_rational p q n hq hn u hu)
      (show 0 ≤ (q:ℝ)^2 by positivity)
    have hL : (q:ℝ)^2 * (amusing n ((p:ℝ)/q+u/((n:ℝ)*q)) - amusing n ((p:ℝ)/q) -
        (Real.pi/((n:ℝ)*q) * S - (Real.pi*u)^2/(2*((n:ℝ)*q)^2) * W)) =
        nearCusp p q n u - (a*S-b*W) := by
      dsimp only [nearCusp,a,b]
      field_simp
    have hR' : (q:ℝ)^2 * ((Real.pi/q)^3/6 + (Real.pi/q)^4/24) = R := by
      dsimp only [R]
      field_simp
    rw [← hL, ← hR', abs_mul, abs_of_nonneg (show 0 ≤ (q:ℝ)^2 by positivity)]
    exact h
  have hcenter : a*S0-b*W0 = Real.pi*|u| - ((Real.pi*u)^2/4)*gridSine q 0*(1+1/(n:ℝ)) := by
    dsimp only [a,b,S0,W0]
    field_simp
    ring
  have hrhs : a*(2*(q:ℝ))+b*(2*(n:ℝ)*q) =
      2*Real.pi*(q:ℝ)^2/(n:ℝ)+(Real.pi*u)^2*(q:ℝ)/(n:ℝ) := by
    dsimp only [a,b]
    field_simp
  rw [← hcenter, ← hrhs]
  calc
    _ = |(nearCusp p q n u-(a*S-b*W)) + (a*(S-S0)-b*(W-W0))| := by congr 1; ring
    _ ≤ |nearCusp p q n u-(a*S-b*W)| + |a*(S-S0)-b*(W-W0)| := abs_add_le _ _
    _ ≤ R + (|a*(S-S0)| + |b*(W-W0)|) := add_le_add hr (abs_sub _ _)
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hS ha)
        (mul_le_mul_of_nonneg_left hW hb))


theorem gridSine_zero_limit : Tendsto (fun q : ℕ => gridSine q 0) atTop (𝓝 (2/Real.pi)) := by
  let a (q : ℕ) := Real.pi/(2*(q:ℝ))
  have hinv : Tendsto (fun q : ℕ => (q:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have ha : Tendsto a atTop (𝓝 0) := by
    have hA := hinv.const_mul (Real.pi*(2:ℝ)⁻¹)
    rw [mul_zero] at hA
    refine hA.congr' (Eventually.of_forall fun q => ?_)
    dsimp [a]
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  have hc : Tendsto (fun q => Real.cos (a q)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp ha
  have hs : Tendsto (fun q => Real.sinc (a q)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sinc.continuousAt.tendsto.comp ha
  have h := (hc.div hs one_ne_zero).const_mul (2/Real.pi)
  have h' : Tendsto (fun q => (2/Real.pi)*(Real.cos (a q)/Real.sinc (a q))) atTop
      (𝓝 (2/Real.pi)) := by simpa using h
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hqa : a q ≠ 0 := by
    have haPos : 0 < a q := by dsimp [a]; positivity
    exact haPos.ne'
  rw [gridSine_exact q hq 0, Int.fract_zero]
  rw [show Real.pi*(0-1/2)/(q:ℝ) = -(a q) by dsimp [a]; ring, Real.cos_neg,
    Real.sinc_of_ne_zero hqa]
  dsimp only [a]
  field_simp

theorem nearCusp_parabolic_limit (p q n : ℕ → ℕ)
    (hq : ∀ i, 0 < q i) (hn : ∀ i, 0 < n i) (hp : ∀ i, (p i).Coprime (q i))
    (hqTop : Tendsto q atTop atTop)
    (hscale : Tendsto (fun i => (q i:ℝ)^2/(n i:ℝ)) atTop (𝓝 0))
    (u : ℝ) (hu : |u| ≤ 1) :
    Tendsto (fun i => nearCusp (p i) (q i) (n i) u) atTop
      (𝓝 (Real.pi*|u|-Real.pi*u^2/2)) := by
  have hq1 (i : ℕ) : (1:ℝ) ≤ q i := by exact_mod_cast Nat.succ_le_of_lt (hq i)
  have hnR (i : ℕ) : (0:ℝ) < n i := by exact_mod_cast hn i
  have qi : Tendsto (fun i => (q i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hqTop
  have ni : Tendsto (fun i => 1/(n i:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun i => ?_) hscale
    exact div_le_div_of_nonneg_right (by nlinarith [hq1 i]) (hnR i).le
  have qn : Tendsto (fun i => (q i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun i => ?_) hscale
    exact div_le_div_of_nonneg_right (by nlinarith [hq1 i]) (hnR i).le
  let C (i : ℕ) := Real.pi*|u| - ((Real.pi*u)^2/4)*gridSine (q i) 0*(1+1/(n i:ℝ))
  have hC : Tendsto C atTop (𝓝 (Real.pi*|u|-Real.pi*u^2/2)) := by
    have h := (((gridSine_zero_limit.comp hqTop).const_mul ((Real.pi*u)^2/4)).mul
      (ni.const_add (1:ℝ))).const_sub (Real.pi*|u|)
    rw [add_zero, mul_one,
      show (Real.pi*u)^2/4*(2/Real.pi) = Real.pi*u^2/2 by field_simp; ring] at h
    exact h
  have herror : Tendsto (fun i => |nearCusp (p i) (q i) (n i) u - C i|) atTop (𝓝 0) := by
    refine squeeze_zero (g:=fun i =>
      (Real.pi^3/(6*(q i:ℝ)) + Real.pi^4/(24*(q i:ℝ)^2)) +
        (2*Real.pi*(q i:ℝ)^2/(n i:ℝ) + (Real.pi*u)^2*(q i:ℝ)/(n i:ℝ)))
      (fun _ => abs_nonneg _) (fun i => ?_) ?_
    · exact nearCusp_quantitative (p i) (q i) (n i) (hq i) (hn i) (hp i) u hu
    · have h₁ := qi.const_mul (Real.pi^3/6)
      have h₂ := (qi.pow 2).const_mul (Real.pi^4/24)
      have h₃ := hscale.const_mul (2*Real.pi)
      have h₄ := qn.const_mul ((Real.pi*u)^2)
      rw [mul_zero] at h₁
      rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at h₂
      rw [mul_zero] at h₃ h₄
      have hh := (h₁.add h₂).add (h₃.add h₄)
      simp only [add_zero] at hh
      refine hh.congr' (Eventually.of_forall fun i => ?_)
      ring
  have hh : Tendsto (fun i => nearCusp (p i) (q i) (n i) u - C i) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [sub_zero, Real.norm_eq_abs] using herror
  simpa only [sub_add_cancel, zero_add] using hh.add hC

#print axioms nearCusp_parabolic_limit
#print axioms nearCusp_quantitative
#print axioms phase_linear_unweighted
#print axioms phase_amplitude_weighted
#print axioms sum_mod_mul_perm
#print axioms period_weighted_bound
#print axioms amusing_taylor_near_rational
#print axioms gridSine_exact
#print axioms gridSine_rescaled_limit
#print axioms absoluteSine_rat_add
#print axioms absoluteSine_rat_taylor
end Stein61
