import Dim10Uniform
import Dim10FApprox
import Dim6HornerBridge

open Set
open scoped BigOperators
noncomputable section
namespace VarianceDTen
open Stein28Even

theorem hornerEval_fTrunc_tenF (t : ℝ) : hornerEval fTrunc10 t=hornerEval tenF t := by
  rw [← List.take_append_drop 117 fTrunc10,hornerEval_append,ten_polynomial_arithmetic.1,
    hornerEval_zero_list ten_polynomial_arithmetic.2.1]
  ring

theorem hornerEval_nTrunc_deriv_drop (t : ℝ) :
    hornerEval (derivCoeffs nTrunc10) t = t^9*hornerEval ((derivCoeffs nTrunc10).drop 9) t := by
  calc
    _ = hornerEval ((derivCoeffs nTrunc10).take 9 ++ (derivCoeffs nTrunc10).drop 9) t := by
      rw [List.take_append_drop]
    _ = _ := by
      rw [hornerEval_append,hornerEval_zero_list ten_polynomial_arithmetic.2.2,zero_add]
      have h : 9 ≤ (derivCoeffs nTrunc10).length := by decide +kernel
      rw [List.length_take,min_eq_left h]

theorem hornerEval_wTerm10 (j : ℕ) (t : ℝ) :
    hornerEval (wTerm10 j) t =
      (angularCoef 10 j : ℝ)*(200/(10+2*(j:ℝ)))*
        ((1-t^21)/21-(t^(10+2*j)-t^21)/(11-2*(j:ℝ))) := by
  simp only [wTerm10,hornerEval_pAdd,hornerEval_mono6,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,pow_zero,mul_one]
  ring

theorem hornerEval_wTrunc10 (t : ℝ) :
    hornerEval wTrunc10 t =
      ∑ j ∈ Finset.range 25, (angularCoef 10 j : ℝ)*(200/(10+2*(j:ℝ)))*
        ((1-t^21)/21-(t^(10+2*j)-t^21)/(11-2*(j:ℝ))) := by
  have h (n : ℕ) : hornerEval ((List.range n).foldl (fun acc j => pAdd acc (wTerm10 j)) [0]) t =
      ∑ j ∈ Finset.range n, hornerEval (wTerm10 j) t := by
    induction n with
    | zero => simp [hornerEval]
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hornerEval_pAdd,ih,
        Finset.sum_range_succ]
  rw [wTrunc10,h]
  exact Finset.sum_congr rfl fun j _ => hornerEval_wTerm10 j t

theorem hornerEval_nTrunc10 (t : ℝ) :
    hornerEval nTrunc10 t = (5/3)*(1-t^12)*(1-t^10)^3-(hornerEval wTrunc10 t)^2 := by
  simp only [nTrunc10,hornerEval_pAdd,hornerEval_pScale,hornerEval_pMul,hornerEval_mono6,
    hornerEval,Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,mul_zero,add_zero]
  ring

theorem hornerEval_tenF_of_numerator_deriv {t a : ℝ} (ht : t ≠ 0)
    (hN : HasDerivAt (hornerEval nTrunc10) (t^9*a) t) :
    hornerEval tenF t = (1-t^10)*a+42*hornerEval nTrunc10 t := by
  have hD := (hornerEval_deriv nTrunc10 t).deriv.symm.trans hN.deriv
  rw [hornerEval_nTrunc_deriv_drop] at hD
  have hcoeff := mul_left_cancel₀ (pow_ne_zero 9 ht) hD
  rw [← hornerEval_fTrunc_tenF,fTrunc10,hornerEval_pAdd,hornerEval_pMul,hornerEval_pScale,hcoeff]
  simp only [hornerEval_pAdd,hornerEval,hornerEval_mono6,Rat.cast_one,add_zero,mul_zero,
    Rat.cast_neg,Rat.cast_ofNat]
  ring

theorem horner_w_eq_trunc (t : ℝ) : hornerEval wTrunc10 t = truncW t := by
  rw [hornerEval_wTrunc10]
  simp only [← angularCoeffTen_eq_even,truncW,tenC,radialWTerm]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem horner_station_eq_nonzero {t : ℝ} (ht : t ≠ 0) :
    hornerEval tenF t = stationF truncW truncJ t := by
  have hN : hornerEval nTrunc10 = varianceNumeratorUser truncW := by
    funext x
    rw [hornerEval_nTrunc10,horner_w_eq_trunc,varianceNumeratorUser]
  have hder := varianceNumeratorUser_deriv truncW truncJ (truncW_deriv t)
  rw [← hN] at hder
  rw [hornerEval_tenF_of_numerator_deriv ht hder,hN]
  unfold varianceNumeratorUser stationF stationBase
  ring

theorem differentiable_station_base : Differentiable ℝ stationBase := by
  unfold stationBase
  fun_prop

theorem horner_station_eq : hornerEval tenF = stationF truncW truncJ := by
  have h₁ : Continuous (hornerEval tenF) :=
    continuous_iff_continuousAt.mpr fun t => (hornerEval_deriv tenF t).continuousAt
  have h₂ : Continuous (stationF truncW truncJ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (stationF_deriv truncW truncJ (truncW_deriv t) (truncJ_deriv t)
        (differentiable_station_base t).hasDerivAt).continuousAt
  have he : EqOn (hornerEval tenF) (stationF truncW truncJ) ({0}ᶜ : Set ℝ) :=
    fun _ h => horner_station_eq_nonzero (by simpa using h)
  have h := he.closure h₁ h₂
  rw [closure_compl_singleton] at h
  exact funext fun t => h (mem_univ t)

theorem ten_series_horner_approx {t : ℝ} (ht : t ∈ Icc (0:ℝ) (43/50)) :
    |stationF seriesW seriesJ t-hornerEval tenF t|≤3/1000000000 := by
  have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
  obtain ⟨hW,hWT,_,hJT,_,hWTail,hJTail,_⟩ := series_trunc_envelopes ht.1 ht₁
  rw [horner_station_eq]
  exact ten_station_approx_real _ _ _ _ ht.1 ht₁ hW hWT hJT hWTail hJTail

theorem ten_series_horner_deriv_approx {t : ℝ} (ht : t ∈ Ioo (700/1000:ℝ) (728/1000)) :
    |deriv (stationF seriesW seriesJ) t-hornerEval (derivCoeffs tenF) t|≤1/1000000 := by
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hW,_,hJ,hJT,hjt,hWTail,hJTail,hJDTail⟩ :=
    series_trunc_envelopes hto.1.le hto.2.le
  rw [← (hornerEval_deriv tenF t).deriv,horner_station_eq]
  exact ten_station_deriv_approx_real _ _ _ _ hto.1.le hto.2.le hW hJ hJT hjt hWTail
    hJTail hJDTail (seriesW_deriv hto) (seriesJ_deriv hto) (truncW_deriv t)
    (truncJ_deriv t) (differentiable_station_base t).hasDerivAt

theorem ten_series_continuous_station :
    ContinuousOn (stationF seriesW seriesJ) (Icc (700/1000:ℝ) (728/1000)) := by
  intro t ht
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (stationF_deriv seriesW seriesJ (seriesW_deriv hto) (seriesJ_deriv hto)
    (differentiable_station_base t).hasDerivAt).continuousAt.continuousWithinAt


#print axioms hornerEval_wTrunc10
#print axioms hornerEval_tenF_of_numerator_deriv
#print axioms ten_series_horner_approx
#print axioms ten_series_horner_deriv_approx
#print axioms ten_series_continuous_station
end VarianceDTen
