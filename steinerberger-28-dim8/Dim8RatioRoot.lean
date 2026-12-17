import Dim8HornerAssembly

open Set
noncomputable section
namespace VarianceDEight
open Stein28Even

theorem eight_unique_stationarity_window (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (61/100) (65/100)))
    (hF : ∀ t ∈ Set.Icc 0 (17/20), |F t - hornerEval eightF t| ≤ 1/100000)
    (hF' : ∀ t ∈ Set.Ioo (61/100) (65/100),
      |deriv F t - hornerEval (derivCoeffs eightF) t| ≤ 1/1000)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 (17/20)) (hy : y ∈ Set.Icc 0 (17/20))
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have hL (t : ℝ) (ht : t ∈ Set.Icc 0 (61/100)) : F t < 0 := by
    have hh := meshCert_sound 7 _ 0 (61/100) (1/100) (by norm_num) (by norm_num)
      eight_horner_left t (by simpa using ht)
    rw [hornerEval_neg] at hh
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨ht.1,ht.2.trans (by norm_num)⟩)).2
    linarith
  have hR (t : ℝ) (ht : t ∈ Set.Icc (65/100) (17/20)) : 0 < F t := by
    have hh := meshCert_sound 7 _ (65/100) (17/20) (1/100) (by norm_num) (by norm_num)
      eight_horner_right t (by simpa using ht)
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨(by norm_num : (0:ℝ) ≤ 65/100).trans ht.1,ht.2⟩)).1
    linarith
  have hM : StrictMonoOn F (Set.Icc (61/100) (65/100)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro t ht
    have hh := meshCert_sound 0 _ (61/100) (65/100) (1/2) (by norm_num) (by norm_num)
      eight_horner_mid t (by simpa using (Set.Ioo_subset_Icc_self ht))
    push_cast at hh
    have h := (abs_le.mp (hF' t ht)).1
    linarith
  have locate (t : ℝ) (ht : t ∈ Set.Icc 0 (17/20)) (hFt : F t = 0) :
      t ∈ Set.Icc (61/100) (65/100) := by
    constructor
    · by_contra hh
      linarith [hL t ⟨ht.1,(lt_of_not_ge hh).le⟩]
    · by_contra hh
      linarith [hR t ⟨(lt_of_not_ge hh).le,ht.2⟩]
  exact hM.injOn (locate x hx hFx) (locate y hy hFy) (hFx.trans hFy.symm)

theorem eight_ratio_bracket_sign :
    stationF seriesW seriesJ (6264/10000) < 0 ∧
      0 < stationF seriesW seriesJ (6265/10000) := by
  have hL := meshCert_sound 0 _ (6264/10000) (6264/10000) (1/100000)
    (by norm_num) (by norm_num) eight_horner_bracket.1 (6264/10000) (by norm_num)
  have hR := meshCert_sound 0 _ (6265/10000) (6265/10000) (1/100000)
    (by norm_num) (by norm_num) eight_horner_bracket.2 (6265/10000) (by norm_num)
  rw [hornerEval_neg] at hL
  push_cast at hL hR
  have hAbsL := abs_le.mp (eight_series_horner_approx (t:=6264/10000) (by norm_num))
  have hAbsR := abs_le.mp (eight_series_horner_approx (t:=6265/10000) (by norm_num))
  exact ⟨by linarith only [hL,hAbsL.2],by linarith only [hR,hAbsR.1]⟩

theorem eight_station_root :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (17/20) ∧ stationF seriesW seriesJ t = 0 := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (6264/10000:ℝ) (6265/10000)) :=
    eight_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (6264/10000:ℝ) ≤ 6265/10000) hc
    eight_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (17/20) :=
    ⟨(by norm_num : (0:ℝ) ≤ 6264/10000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  refine ⟨t,⟨htr,he⟩,?_⟩
  intro y hy
  exact eight_unique_stationarity_window _ eight_series_continuous_station
    (fun _ hx => eight_series_horner_approx hx) (fun _ hx => eight_series_horner_deriv_approx hx)
    hy.1 htr hy.2 he

def optimalRatioEight : ℝ := Classical.choose eight_station_root

theorem optimalRatioEight_spec :
    optimalRatioEight ∈ Icc (0:ℝ) (17/20) ∧ stationF seriesW seriesJ optimalRatioEight = 0 :=
  (Classical.choose_spec eight_station_root).1

theorem optimalRatioEight_bracket : optimalRatioEight ∈ Ioo (6264/10000:ℝ) (6265/10000) := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (6264/10000:ℝ) (6265/10000)) :=
    eight_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (6264/10000:ℝ) ≤ 6265/10000) hc
    eight_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (17/20) :=
    ⟨(by norm_num : (0:ℝ) ≤ 6264/10000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  unfold optimalRatioEight
  rw [← (Classical.choose_spec eight_station_root).2 t ⟨htr,he⟩]
  exact ht

#print axioms eight_station_root
#print axioms optimalRatioEight_bracket
end VarianceDEight
