import Dim6HornerAssembly

open Set
noncomputable section
namespace VarianceDSix
open Stein28Even
set_option maxHeartbeats 1200000

theorem six_station_approx_real_sharp (W J WT JT : ℝ → ℝ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hWT : |WT t| ≤ 2) (hJT : |JT t| ≤ 144)
    (hWTail : |W t-WT t| ≤ 1/100000000)
    (hJTail : |J t-JT t| ≤ 1/1000000) :
    |stationF W J t-stationF WT JT t| ≤ 1/100000 := by
  have hc : 0 ≤ 1-t^6 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht₀ ht₁ 6)
  have hc' : 1-t^6 ≤ 1 := by linarith [pow_nonneg ht₀ 6]
  have hM := abs_mul_sub_bound hW hJT hWTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hS := abs_mul_sub_bound hW hWT hWTail hWTail (by norm_num) (by norm_num) (by norm_num)
  have he : stationF W J t-stationF WT JT t =
      -(2*(1-t^6))*(W t*J t-WT t*JT t)-26*(W t*W t-WT t*WT t) := by
    unfold stationF
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) hc),
    abs_of_nonneg (by norm_num : (0:ℝ)≤26)]
  have h2 := mul_le_mul_of_nonneg_left hS (show (0:ℝ)≤26 by norm_num)
  have h3 : (2*(1-t^6))*|W t*J t-WT t*JT t| ≤ 2*(2*(1/1000000:ℝ)+(1/100000000)*144) := by
    apply mul_le_mul _ hM (abs_nonneg _) (by norm_num)
    linarith
  linarith only [h3,h2]


theorem six_series_horner_approx_sharp {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/4)) :
    |stationF seriesW seriesJ t-hornerEval sixF t|≤1/100000 := by
  have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
  obtain ⟨hW,hWT,_,hJT,_,hWTail,hJTail,_⟩ := series_trunc_envelopes ht.1 ht₁
  rw [horner_station_eq]
  exact six_station_approx_real_sharp _ _ _ _ ht.1 ht₁ hW hWT hJT hWTail hJTail

def hornerRat (p : List ℚ) (q : ℚ) := p.foldr (fun c a => c+q*a) 0

theorem hornerRat_cast (p : List ℚ) (q : ℚ) : (hornerRat p q : ℝ) = hornerEval p (q:ℝ) := by
  induction p with
  | nil => simp [hornerRat,hornerEval]
  | cons a p ih =>
    change ((a+q*hornerRat p q:ℚ):ℝ) = (a:ℝ)+(q:ℝ)*hornerEval p (q:ℝ)
    rw [Rat.cast_add,Rat.cast_mul,ih]

theorem six_ratio_bracket_rational :
    hornerRat sixF (44872/100000) < -(1/100000:ℚ) ∧
    (1/100000:ℚ) < hornerRat sixF (44874/100000) := by decide +kernel

theorem six_ratio_bracket_sign :
    stationF seriesW seriesJ (44872/100000) < 0 ∧
      0 < stationF seriesW seriesJ (44874/100000) := by
  have h := six_ratio_bracket_rational
  have hL := (Rat.cast_lt (K:=ℝ)).2 h.1
  have hR := (Rat.cast_lt (K:=ℝ)).2 h.2
  rw [hornerRat_cast] at hL hR
  push_cast at hL hR
  have hAbsL := abs_le.mp (six_series_horner_approx_sharp (t:=44872/100000) (by norm_num))
  have hAbsR := abs_le.mp (six_series_horner_approx_sharp (t:=44874/100000) (by norm_num))
  exact ⟨by linarith only [hL,hAbsL.2],by linarith only [hR,hAbsR.1]⟩

theorem six_station_root :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (3/4) ∧ stationF seriesW seriesJ t = 0 := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (44872/100000:ℝ) (44874/100000)) :=
    six_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (44872/100000:ℝ) ≤ 44874/100000) hc
    six_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (3/4) :=
    ⟨(by norm_num : (0:ℝ) ≤ 44872/100000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  refine ⟨t,⟨htr,he⟩,?_⟩
  intro y hy
  exact six_unique_stationarity_window _ six_series_continuous_station
    (fun _ hx => six_series_horner_approx hx) (fun _ hx => six_series_horner_deriv_approx hx)
    hy.1 htr hy.2 he

def optimalRatioSix : ℝ := Classical.choose six_station_root

theorem optimalRatioSix_spec :
    optimalRatioSix ∈ Icc (0:ℝ) (3/4) ∧ stationF seriesW seriesJ optimalRatioSix = 0 :=
  (Classical.choose_spec six_station_root).1

theorem optimalRatioSix_bracket : optimalRatioSix ∈ Ioo (44872/100000:ℝ) (44874/100000) := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (44872/100000:ℝ) (44874/100000)) :=
    six_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (44872/100000:ℝ) ≤ 44874/100000) hc
    six_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (3/4) :=
    ⟨(by norm_num : (0:ℝ) ≤ 44872/100000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  unfold optimalRatioSix
  rw [← (Classical.choose_spec six_station_root).2 t ⟨htr,he⟩]
  exact ht

#print axioms six_station_root
#print axioms optimalRatioSix_bracket
end VarianceDSix
