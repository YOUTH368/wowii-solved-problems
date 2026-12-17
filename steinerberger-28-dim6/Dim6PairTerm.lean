import Dim6SphereHeight
import Dim6RadialTerm
open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDSix
def pairPower (α β x y : ℝ) : ℝ := (max x y)^α*(min x y)^β

theorem pairPowerTerm_inner_continuousOn (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (pairPower α β x) (Ioi 0) := by
  intro y hy
  have hy₀ : 0 < y := hy
  have h₁ := Real.continuousAt_rpow_const (max x y) α (Or.inl (lt_max_of_lt_left hx).ne')
  have h₂ := Real.continuousAt_rpow_const (min x y) β (Or.inl (lt_min hx hy₀).ne')
  have hf₁ : ContinuousAt (fun t : ℝ => max x t) y := by fun_prop
  have hf₂ : ContinuousAt (fun t : ℝ => min x t) y := by fun_prop
  exact ((h₁.comp' hf₁).mul (h₂.comp' hf₂)).continuousWithinAt

theorem pairPowerTerm_inner_splits {a b x α β : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b)
    (hα : α ≠ -1) (hβ : -1 < β) :
    (∫ y : ℝ in a..b, pairPower α β x y) =
      (1/(β+1)-1/(α+1))*x^(α+β+1)-
        (a^(β+1)/(β+1))*x^α+(b^(α+1)/(α+1))*x^β := by
  have hx₀ := ha.trans_le hx.1
  have hc := pairPowerTerm_inner_continuousOn α β hx₀
  have h1 : IntervalIntegrable (pairPower α β x) volume a x :=
    (hc.mono (fun y hy => ha.trans_le hy.1)).intervalIntegrable_of_Icc hx.1
  have h2 : IntervalIntegrable (pairPower α β x) volume x b :=
    (hc.mono (fun y hy => hx₀.trans_le hy.1)).intervalIntegrable_of_Icc hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have e1 : (∫ y : ℝ in a..x, pairPower α β x y) =
      x^α*(∫ y : ℝ in a..x, y^β) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp [pairPower,max_eq_left hy.2,min_eq_right hy.2]
  have e2 : (∫ y : ℝ in x..b, pairPower α β x y) =
      x^β*(∫ y : ℝ in x..b, y^α) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp [pairPower,max_eq_right hy.1,min_eq_left hy.1,mul_comm]
  have hz : (0:ℝ) ∉ uIcc x b := by rw [uIcc_of_le hx.2]; exact fun h => (not_le_of_gt hx₀) h.1
  rw [e1,e2,integral_rpow (Or.inl hβ),integral_rpow (Or.inr ⟨hα,hz⟩)]
  have hαp : α+1 ≠ 0 := by intro h; apply hα; linarith
  have hβp : β+1 ≠ 0 := by linarith
  have hA : x^α*x^(β+1)=x^(α+β+1) := by
    rw [← Real.rpow_add hx₀]; congr 1; ring
  have hB : x^β*x^(α+1)=x^(α+β+1) := by
    rw [← Real.rpow_add hx₀]; congr 1; ring
  linear_combination (β+1)⁻¹*hA - (α+1)⁻¹*hB

theorem pairPowerTerm_double_integral {a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hα : α ≠ -1) (hβ : -1 < β) (hγ : -1 < α+β+1) :
    (∫ x : ℝ in a..b, ∫ y : ℝ in a..b, pairPower α β x y) =
      2/(β+1)*((b^(α+β+2)-a^(α+β+2))/(α+β+2) -
        a^(β+1)*(b^(α+1)-a^(α+1))/(α+1)) := by
  have hz : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (not_le_of_gt ha) h.1
  have hiγ : IntervalIntegrable (fun x : ℝ => x^(α+β+1)) volume a b := intervalIntegrable_rpow' hγ
  have hiα : IntervalIntegrable (fun x : ℝ => x^α) volume a b := intervalIntegrable_rpow (Or.inr hz)
  have hiβ : IntervalIntegrable (fun x : ℝ => x^β) volume a b := intervalIntegrable_rpow' hβ
  let f (x : ℝ) := (1/(β+1)-1/(α+1))*x^(α+β+1)-
        (a^(β+1)/(β+1))*x^α+(b^(α+1)/(α+1))*x^β
  have he : (∫ x : ℝ in a..b, ∫ y : ℝ in a..b, pairPower α β x y)=∫ x : ℝ in a..b, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact pairPowerTerm_inner_splits ha hx hα hβ
  rw [he]
  unfold f
  rw [intervalIntegral.integral_add ((hiγ.const_mul _).sub (hiα.const_mul _)) (hiβ.const_mul _),
    intervalIntegral.integral_sub (hiγ.const_mul _) (hiα.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hγ),integral_rpow (Or.inr ⟨hα,hz⟩),integral_rpow (Or.inl hβ)]
  rw [show α+β+1+1 = α+β+2 by ring]
  have ea : a^(α+1)*a^(β+1)=a^(α+β+2) := by rw [← Real.rpow_add ha]; congr 1; ring
  have eb : b^(α+1)*b^(β+1)=b^(α+β+2) := by rw [← Real.rpow_add (ha.trans_le hab)]; congr 1; ring
  have hαp : α+1 ≠ 0 := by intro h; apply hα; linarith
  have hβp : β+1 ≠ 0 := by linarith
  have hγp : α+β+2 ≠ 0 := by linarith
  rw [← ea,← eb]
  field_simp [hαp,hβp,hγp]
  ring


theorem pairPower_volume_exact {u : ℝ} (hu : 0 < u) (j : ℕ) :
    let R := (u+1)^((6:ℝ)⁻¹)
    let a := u^((6:ℝ)⁻¹)
    (∫ x in u..u+1, ∫ y in u..u+1,
      pairPower ((1-2*(j:ℝ))/6) (2*(j:ℝ)/6) x y) =
        R^13 * radialWTerm j (a/R) := by
  intro R a
  have hα : (1-2*(j:ℝ))/6 ≠ -1 := by
    intro h
    apply odd_denom_ne j
    linarith
  have hβ : -1 < 2*(j:ℝ)/6 := by linarith [show 0 ≤ 2*(j:ℝ)/6 by positivity]
  have hγ : -1 < (1-2*(j:ℝ))/6+2*(j:ℝ)/6+1 := by linarith
  rw [pairPowerTerm_double_integral hu (by linarith) hα hβ hγ]
  have hpower (x : ℝ) (hx : 0 < x) (k l : ℕ) :
      x^(((k:ℝ)-l)/6) = (x^((6:ℝ)⁻¹))^k/(x^((6:ℝ)⁻¹))^l := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
    congr 1
    ring
  have h1 : (1-2*(j:ℝ))/6+2*(j:ℝ)/6+2=(13:ℝ)/6 := by ring
  have h2 : 2*(j:ℝ)/6+1=((6+2*j:ℕ):ℝ)/6 := by push_cast; ring
  have h3 : (1-2*(j:ℝ))/6+1=(7-(2*j:ℕ):ℝ)/6 := by push_cast; ring
  have h13 (x : ℝ) (hx : 0 < x) : x^((13:ℝ)/6)=(x^((6:ℝ)⁻¹))^13 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,sub_zero,pow_zero,div_one] using hpower x hx 13 0
  have hN : 0 < u+1 := by positivity
  have hU : u^(((6+2*j:ℕ):ℝ)/6)=a^(6+2*j) := by
    simpa only [Nat.cast_zero,sub_zero,pow_zero,div_one,a] using hpower u hu (6+2*j) 0
  rw [h1,h2,h3,h13 _ hN,h13 _ hu,hU]
  rw [show (7:ℝ)=(7:ℕ) from rfl,hpower _ hN 7 (2*j),hpower _ hu 7 (2*j)]
  change 2/(((6+2*j:ℕ):ℝ)/6)*((R^13-a^13)/(13/6)-
    a^(6+2*j)*(R^7/R^(2*j)-a^7/a^(2*j))/((7-(2*j:ℕ):ℝ)/6)) =
      R^13*radialWTerm j (a/R)
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hj : 0 < 6+2*(j:ℝ) := by positivity
  unfold radialWTerm
  simp_rw [div_pow]
  rw [pow_add R 6 (2*j),pow_add a 6 (2*j)]
  push_cast
  field_simp [hR.ne',ha.ne',hj.ne',odd_denom_ne j]
  ring


theorem pairPower_six_bound {u x y : ℝ} (hu : 0 < u)
    (hx : x ∈ Icc u (u+1)) (hy : y ∈ Icc u (u+1)) (j : ℕ) :
    |pairPower ((1-2*(j:ℝ))/6) (2*(j:ℝ)/6) x y| ≤ (u+1)^((6:ℝ)⁻¹) := by
  have hx₀ := hu.trans_le hx.1
  have hy₀ := hu.trans_le hy.1
  have hm : 0 < max x y := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hn : 0 < min x y := lt_min hx₀ hy₀
  have hq : min x y / max x y ≤ 1 := (div_le_one hm).mpr (min_le_max)
  have hp : 0 ≤ 2*(j:ℝ)/6 := by positivity
  have he : pairPower ((1-2*(j:ℝ))/6) (2*(j:ℝ)/6) x y =
      (max x y)^((6:ℝ)⁻¹)*(min x y/max x y)^(2*(j:ℝ)/6) := by
    unfold pairPower
    rw [Real.div_rpow hn.le hm.le]
    have H : (max x y)^((1-2*(j:ℝ))/6)=
        (max x y)^((6:ℝ)⁻¹)*((max x y)^(2*(j:ℝ)/6))⁻¹ := by
      rw [← Real.rpow_neg hm.le,← Real.rpow_add hm]
      congr 1
      ring
    rw [H]
    ring
  rw [he,abs_of_nonneg (by positivity)]
  have hpow := Real.rpow_le_rpow (div_nonneg hn.le hm.le) hq hp
  rw [Real.one_rpow] at hpow
  exact (mul_le_of_le_one_right (Real.rpow_nonneg hm.le _) hpow).trans
    (Real.rpow_le_rpow hm.le (max_le hx.2 hy.2) (by norm_num))

#print axioms pairPower_volume_exact
#print axioms pairPower_six_bound
#print axioms pairPowerTerm_double_integral
end VarianceDSix

