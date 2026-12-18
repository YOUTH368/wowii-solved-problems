import Dim10HornerAssembly

open Set
noncomputable section
namespace VarianceDTen
open Stein28Even

set_option maxHeartbeats 1500000 in
theorem ten_unique_stationarity_window (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (700/1000) (728/1000)))
    (hF : ∀ t ∈ Set.Icc 0 (43/50), |F t - hornerEval tenF t| ≤ 3/1000000000)
    (hF' : ∀ t ∈ Set.Ioo (700/1000) (728/1000),
      |deriv F t - hornerEval (derivCoeffs tenF) t| ≤ 1/1000000)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 (43/50)) (hy : y ∈ Set.Icc 0 (43/50))
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have hL (t : ℝ) (ht : t ∈ Set.Icc 0 (700/1000)) : F t < 0 := by
    have hh := meshCert_sound 8 _ 0 (700/1000) (1/100) (by norm_num) (by norm_num)
      ten_horner_left t (by simpa using ht)
    rw [hornerEval_neg] at hh
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨ht.1,ht.2.trans (by norm_num)⟩)).2
    linarith
  have hR (t : ℝ) (ht : t ∈ Set.Icc (728/1000) (43/50)) : 0 < F t := by
    have ht' : t ∈ Set.Icc ((728/1000 : ℚ):ℝ) ((860/1000 : ℚ):ℝ) := by
      push_cast
      simpa only [show (860/1000:ℝ)=43/50 by norm_num] using ht
    have hh := meshCert_sound 7 tenF (728/1000) (860/1000) (1/100) (by norm_num) (by norm_num)
      ten_horner_right t ht'
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨(by norm_num : (0:ℝ) ≤ 728/1000).trans ht.1,ht.2⟩)).1
    linarith
  have hM : StrictMonoOn F (Set.Icc (700/1000) (728/1000)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro t ht
    have hh := meshCert_sound 1 _ (700/1000) (728/1000) (1/2) (by norm_num) (by norm_num)
      ten_horner_mid t (by simpa using (Set.Ioo_subset_Icc_self ht))
    push_cast at hh
    have h := (abs_le.mp (hF' t ht)).1
    linarith
  have locate (t : ℝ) (ht : t ∈ Set.Icc 0 (43/50)) (hFt : F t = 0) :
      t ∈ Set.Icc (700/1000) (728/1000) := by
    constructor
    · by_contra hh
      linarith [hL t ⟨ht.1,(lt_of_not_ge hh).le⟩]
    · by_contra hh
      linarith [hR t ⟨(lt_of_not_ge hh).le,ht.2⟩]
  exact hM.injOn (locate x hx hFx) (locate y hy hFy) (hFx.trans hFy.symm)

theorem ten_ratio_bracket_sign :
    stationF seriesW seriesJ (71361551/100000000) < 0 ∧
      0 < stationF seriesW seriesJ (71361552/100000000) := by
  have hL := meshCert_sound 0 _ (71361551/100000000) (71361551/100000000) (3/1000000000)
    (by norm_num) (by norm_num) ten_horner_bracket.1 (71361551/100000000) (by norm_num)
  have hR := meshCert_sound 0 _ (71361552/100000000) (71361552/100000000) (3/1000000000)
    (by norm_num) (by norm_num) ten_horner_bracket.2 (71361552/100000000) (by norm_num)
  rw [hornerEval_neg] at hL
  push_cast at hL hR
  have hAbsL := abs_le.mp (ten_series_horner_approx (t:=71361551/100000000) (by norm_num))
  have hAbsR := abs_le.mp (ten_series_horner_approx (t:=71361552/100000000) (by norm_num))
  exact ⟨by linarith only [hL,hAbsL.2],by linarith only [hR,hAbsR.1]⟩

theorem ten_station_root :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (43/50) ∧ stationF seriesW seriesJ t = 0 := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (71361551/100000000:ℝ) (71361552/100000000)) :=
    ten_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (71361551/100000000:ℝ) ≤ 71361552/100000000) hc
    ten_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (43/50) :=
    ⟨(by norm_num : (0:ℝ) ≤ 71361551/100000000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  refine ⟨t,⟨htr,he⟩,?_⟩
  intro y hy
  exact ten_unique_stationarity_window _ ten_series_continuous_station
    (fun _ hx => ten_series_horner_approx hx) (fun _ hx => ten_series_horner_deriv_approx hx)
    hy.1 htr hy.2 he

def optimalRatioTen : ℝ := Classical.choose ten_station_root

theorem optimalRatioTen_spec :
    optimalRatioTen ∈ Icc (0:ℝ) (43/50) ∧ stationF seriesW seriesJ optimalRatioTen = 0 :=
  (Classical.choose_spec ten_station_root).1

theorem optimalRatioTen_bracket : optimalRatioTen ∈ Ioo (71361551/100000000:ℝ) (71361552/100000000) := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (71361551/100000000:ℝ) (71361552/100000000)) :=
    ten_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (71361551/100000000:ℝ) ≤ 71361552/100000000) hc
    ten_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (43/50) :=
    ⟨(by norm_num : (0:ℝ) ≤ 71361551/100000000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  unfold optimalRatioTen
  rw [← (Classical.choose_spec ten_station_root).2 t ⟨htr,he⟩]
  exact ht

#print axioms ten_station_root
#print axioms optimalRatioTen_bracket
end VarianceDTen
