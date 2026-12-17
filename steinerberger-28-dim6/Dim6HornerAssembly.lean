import Dim6Uniform
import Dim6FApprox
import Dim6HornerBridge

open Set
noncomputable section
namespace VarianceDSix
open Stein28Even

theorem coeff6_eq_angular (j : ℕ) : coeff6 j = angularCoeffSix j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [coeff6,angularCoeffSix,ih]

theorem horner_w_eq_trunc (t : ℝ) : hornerEval wTrunc6 t = truncW t := by
  rw [hornerEval_wTrunc6]
  simp only [coeff6_eq_angular,truncW,sixC,radialWTerm]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem horner_station_eq_nonzero {t : ℝ} (ht : t ≠ 0) :
    hornerEval sixF t = stationF truncW truncJ t := by
  have hN : hornerEval nTrunc6 = varianceNumeratorUser truncW := by
    funext x
    rw [hornerEval_nTrunc6,horner_w_eq_trunc,varianceNumeratorUser]
  have hder := varianceNumeratorUser_deriv truncW truncJ (truncW_deriv t)
  rw [← hN] at hder
  rw [hornerEval_sixF_of_numerator_deriv ht hder,hN]
  unfold varianceNumeratorUser stationF stationBase
  ring

theorem differentiable_station_base : Differentiable ℝ stationBase := by
  unfold stationBase
  fun_prop

theorem horner_station_eq : hornerEval sixF = stationF truncW truncJ := by
  have h₁ : Continuous (hornerEval sixF) :=
    continuous_iff_continuousAt.mpr fun t => (hornerEval_deriv sixF t).continuousAt
  have h₂ : Continuous (stationF truncW truncJ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (stationF_deriv truncW truncJ (truncW_deriv t) (truncJ_deriv t)
        (differentiable_station_base t).hasDerivAt).continuousAt
  have he : EqOn (hornerEval sixF) (stationF truncW truncJ) ({0}ᶜ : Set ℝ) :=
    fun _ h => horner_station_eq_nonzero (by simpa using h)
  have h := he.closure h₁ h₂
  rw [closure_compl_singleton] at h
  exact funext fun t => h (mem_univ t)

theorem six_series_horner_approx {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/4)) :
    |stationF seriesW seriesJ t-hornerEval sixF t|≤1/1000 := by
  have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
  obtain ⟨hW,hWT,_,hJT,_,hWTail,hJTail,_⟩ := series_trunc_envelopes ht.1 ht₁
  rw [horner_station_eq]
  exact six_station_approx_real _ _ _ _ ht.1 ht₁ hW hWT hJT hWTail hJTail

theorem six_series_horner_deriv_approx {t : ℝ} (ht : t ∈ Ioo (43/100:ℝ) (47/100)) :
    |deriv (stationF seriesW seriesJ) t-hornerEval (derivCoeffs sixF) t|≤1/1000 := by
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hW,_,hJ,hJT,hjt,hWTail,hJTail,hJDTail⟩ :=
    series_trunc_envelopes hto.1.le hto.2.le
  rw [← (hornerEval_deriv sixF t).deriv,horner_station_eq]
  exact six_station_deriv_approx_real _ _ _ _ hto.1.le hto.2.le hW hJ hJT hjt hWTail
    hJTail hJDTail (seriesW_deriv hto) (seriesJ_deriv hto) (truncW_deriv t)
    (truncJ_deriv t) (differentiable_station_base t).hasDerivAt

theorem six_series_continuous_station :
    ContinuousOn (stationF seriesW seriesJ) (Icc (43/100:ℝ) (47/100)) := by
  intro t ht
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (stationF_deriv seriesW seriesJ (seriesW_deriv hto) (seriesJ_deriv hto)
    (differentiable_station_base t).hasDerivAt).continuousAt.continuousWithinAt

#print axioms six_series_horner_approx
#print axioms six_series_horner_deriv_approx
#print axioms six_series_continuous_station
end VarianceDSix
