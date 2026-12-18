import Dim6PairTerm
import Dim10RadialTerm
open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDTen
open VarianceDSix (pairPower pairPowerTerm_double_integral)
theorem pairPower_volume_exact {u : ℝ} (hu : 0 < u) (j : ℕ) :
    let R := (u+1)^((10:ℝ)⁻¹)
    let a := u^((10:ℝ)⁻¹)
    (∫ x in u..u+1, ∫ y in u..u+1,
      pairPower ((1-2*(j:ℝ))/10) (2*(j:ℝ)/10) x y) =
        R^21 * radialWTerm j (a/R) := by
  intro R a
  have hα : (1-2*(j:ℝ))/10 ≠ -1 := by
    intro h
    apply odd_denom_ne j
    linarith
  have hβ : -1 < 2*(j:ℝ)/10 := by linarith [show 0 ≤ 2*(j:ℝ)/10 by positivity]
  have hγ : -1 < (1-2*(j:ℝ))/10+2*(j:ℝ)/10+1 := by linarith
  rw [pairPowerTerm_double_integral hu (by linarith) hα hβ hγ]
  have hpower (x : ℝ) (hx : 0 < x) (k l : ℕ) :
      x^(((k:ℝ)-l)/10) = (x^((10:ℝ)⁻¹))^k/(x^((10:ℝ)⁻¹))^l := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
    congr 1
    ring
  have h1 : (1-2*(j:ℝ))/10+2*(j:ℝ)/10+2=(21:ℝ)/10 := by ring
  have h2 : 2*(j:ℝ)/10+1=((10+2*j:ℕ):ℝ)/10 := by push_cast; ring
  have h3 : (1-2*(j:ℝ))/10+1=(11-(2*j:ℕ):ℝ)/10 := by push_cast; ring
  have h13 (x : ℝ) (hx : 0 < x) : x^((21:ℝ)/10)=(x^((10:ℝ)⁻¹))^21 := by
    simpa only [Nat.cast_ofNat,Nat.cast_zero,sub_zero,pow_zero,div_one] using hpower x hx 21 0
  have hN : 0 < u+1 := by positivity
  have hU : u^(((10+2*j:ℕ):ℝ)/10)=a^(10+2*j) := by
    simpa only [Nat.cast_zero,sub_zero,pow_zero,div_one,a] using hpower u hu (10+2*j) 0
  rw [h1,h2,h3,h13 _ hN,h13 _ hu,hU]
  rw [show (11:ℝ)=(11:ℕ) from rfl,hpower _ hN 11 (2*j),hpower _ hu 11 (2*j)]
  change 2/(((10+2*j:ℕ):ℝ)/10)*((R^21-a^21)/(21/10)-
    a^(10+2*j)*(R^11/R^(2*j)-a^11/a^(2*j))/((11-(2*j:ℕ):ℝ)/10)) =
      R^21*radialWTerm j (a/R)
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hj : 0 < 10+2*(j:ℝ) := by positivity
  unfold radialWTerm
  simp_rw [div_pow]
  rw [pow_add R 10 (2*j),pow_add a 10 (2*j)]
  push_cast
  field_simp [hR.ne',ha.ne',hj.ne',odd_denom_ne j]
  ring


theorem pairPower_ten_bound {u x y : ℝ} (hu : 0 < u)
    (hx : x ∈ Icc u (u+1)) (hy : y ∈ Icc u (u+1)) (j : ℕ) :
    |pairPower ((1-2*(j:ℝ))/10) (2*(j:ℝ)/10) x y| ≤ (u+1)^((10:ℝ)⁻¹) := by
  have hx₀ := hu.trans_le hx.1
  have hy₀ := hu.trans_le hy.1
  have hm : 0 < max x y := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hn : 0 < min x y := lt_min hx₀ hy₀
  have hq : min x y / max x y ≤ 1 := (div_le_one hm).mpr (min_le_max)
  have hp : 0 ≤ 2*(j:ℝ)/10 := by positivity
  have he : pairPower ((1-2*(j:ℝ))/10) (2*(j:ℝ)/10) x y =
      (max x y)^((10:ℝ)⁻¹)*(min x y/max x y)^(2*(j:ℝ)/10) := by
    unfold pairPower
    rw [Real.div_rpow hn.le hm.le]
    have H : (max x y)^((1-2*(j:ℝ))/10)=
        (max x y)^((10:ℝ)⁻¹)*((max x y)^(2*(j:ℝ)/10))⁻¹ := by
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
#print axioms pairPower_ten_bound
end VarianceDTen

