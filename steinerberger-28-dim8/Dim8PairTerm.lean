import Dim6PairTerm
import Dim8RadialTerm
open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDEight
open VarianceDSix (pairPower pairPowerTerm_double_integral)
theorem pairPower_volume_exact {u : ℝ} (hu : 0 < u) (j : ℕ) :
    let R := (u+1)^((8:ℝ)⁻¹)
    let a := u^((8:ℝ)⁻¹)
    (∫ x in u..u+1, ∫ y in u..u+1,
      pairPower ((1-2*(j:ℝ))/8) (2*(j:ℝ)/8) x y) =
        R^17 * radialWTerm j (a/R) := by
  intro R a
  have hα : (1-2*(j:ℝ))/8 ≠ -1 := by
    intro h
    apply odd_denom_ne j
    linarith
  have hβ : -1 < 2*(j:ℝ)/8 := by linarith [show 0 ≤ 2*(j:ℝ)/8 by positivity]
  have hγ : -1 < (1-2*(j:ℝ))/8+2*(j:ℝ)/8+1 := by linarith
  rw [pairPowerTerm_double_integral hu (by linarith) hα hβ hγ]
  have hpower (x : ℝ) (hx : 0 < x) (k l : ℕ) :
      x^(((k:ℝ)-l)/8) = (x^((8:ℝ)⁻¹))^k/(x^((8:ℝ)⁻¹))^l := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
    congr 1
    ring
  have h1 : (1-2*(j:ℝ))/8+2*(j:ℝ)/8+2=(17:ℝ)/8 := by ring
  have h2 : 2*(j:ℝ)/8+1=((8+2*j:ℕ):ℝ)/8 := by push_cast; ring
  have h3 : (1-2*(j:ℝ))/8+1=(9-(2*j:ℕ):ℝ)/8 := by push_cast; ring
  have h13 (x : ℝ) (hx : 0 < x) : x^((17:ℝ)/8)=(x^((8:ℝ)⁻¹))^17 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,sub_zero,pow_zero,div_one] using hpower x hx 17 0
  have hN : 0 < u+1 := by positivity
  have hU : u^(((8+2*j:ℕ):ℝ)/8)=a^(8+2*j) := by
    simpa only [Nat.cast_zero,sub_zero,pow_zero,div_one,a] using hpower u hu (8+2*j) 0
  rw [h1,h2,h3,h13 _ hN,h13 _ hu,hU]
  rw [show (9:ℝ)=(9:ℕ) from rfl,hpower _ hN 9 (2*j),hpower _ hu 9 (2*j)]
  change 2/(((8+2*j:ℕ):ℝ)/8)*((R^17-a^17)/(17/8)-
    a^(8+2*j)*(R^9/R^(2*j)-a^9/a^(2*j))/((9-(2*j:ℕ):ℝ)/8)) =
      R^17*radialWTerm j (a/R)
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hj : 0 < 8+2*(j:ℝ) := by positivity
  unfold radialWTerm
  simp_rw [div_pow]
  rw [pow_add R 8 (2*j),pow_add a 8 (2*j)]
  push_cast
  field_simp [hR.ne',ha.ne',hj.ne',odd_denom_ne j]
  ring


theorem pairPower_eight_bound {u x y : ℝ} (hu : 0 < u)
    (hx : x ∈ Icc u (u+1)) (hy : y ∈ Icc u (u+1)) (j : ℕ) :
    |pairPower ((1-2*(j:ℝ))/8) (2*(j:ℝ)/8) x y| ≤ (u+1)^((8:ℝ)⁻¹) := by
  have hx₀ := hu.trans_le hx.1
  have hy₀ := hu.trans_le hy.1
  have hm : 0 < max x y := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hn : 0 < min x y := lt_min hx₀ hy₀
  have hq : min x y / max x y ≤ 1 := (div_le_one hm).mpr (min_le_max)
  have hp : 0 ≤ 2*(j:ℝ)/8 := by positivity
  have he : pairPower ((1-2*(j:ℝ))/8) (2*(j:ℝ)/8) x y =
      (max x y)^((8:ℝ)⁻¹)*(min x y/max x y)^(2*(j:ℝ)/8) := by
    unfold pairPower
    rw [Real.div_rpow hn.le hm.le]
    have H : (max x y)^((1-2*(j:ℝ))/8)=
        (max x y)^((8:ℝ)⁻¹)*((max x y)^(2*(j:ℝ)/8))⁻¹ := by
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
#print axioms pairPower_eight_bound
end VarianceDEight

