import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace VarianceDSix

def varianceNumeratorUser (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  (3/2)*(1-t^8)*(1-t^6)^3-(W t)^2

def stationBase (t : ℝ) : ℝ :=
  (1-t^6)*((3/2)*(-8*t^2*(1-t^6)^3-18*(1-t^8)*(1-t^6)^2)) +
    26*((3/2)*(1-t^8)*(1-t^6)^3)

def stationF (W J : ℝ → ℝ) (t : ℝ) : ℝ :=
  stationBase t - 2*(1-t^6)*W t*J t - 26*(W t)^2

theorem varianceNumeratorUser_deriv (W J : ℝ → ℝ) {t : ℝ}
    (hW : HasDerivAt W (t^5*J t) t) :
    HasDerivAt (varianceNumeratorUser W)
      (t^5*((3/2)*(-8*t^2*(1-t^6)^3-18*(1-t^8)*(1-t^6)^2)-2*W t*J t)) t := by
  have z := hasDerivAt_id t
  have a := HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 8)
  have b := HasDerivAt.pow (HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 6)) 3
  have h := (HasDerivAt.const_mul (3/2:ℝ) (HasDerivAt.mul a b)).sub (hW.pow 2)
  convert h using 1 <;> try rfl
  · funext x
    simp only [varianceNumeratorUser,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,id_eq]
    ring
  · norm_num [Pi.pow_apply,Pi.sub_apply]
    ring

theorem stationF_deriv (W J : ℝ → ℝ) {t j f₀ : ℝ}
    (hW : HasDerivAt W (t^5*J t) t) (hJ : HasDerivAt J j t)
    (hF₀ : HasDerivAt stationBase f₀ t) :
    HasDerivAt (stationF W J) (f₀-40*t^5*W t*J t-
      2*(1-t^6)*(t^5*(J t)^2+W t*j)) t := by
  have z := hasDerivAt_id t
  have a := HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 6)
  have h := (hF₀.sub (HasDerivAt.mul (HasDerivAt.mul (HasDerivAt.const_mul 2 a) hW) hJ)).sub (HasDerivAt.const_mul 26 (hW.pow 2))
  convert h using 1 <;> try rfl
  norm_num [Pi.pow_apply,Pi.sub_apply]
  ring

theorem abs_mul_sub_bound {a b c d A D ε δ : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ D) (hab : |a-c| ≤ ε) (hbd : |b-d| ≤ δ)
    (_hA : 0 ≤ A) (_hδ : 0 ≤ δ) (_hε : 0 ≤ ε) :
    |a*b-c*d| ≤ A*δ+ε*D := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  gcongr

theorem six_station_approx_real (W J WT JT : ℝ → ℝ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hWT : |WT t| ≤ 2) (hJT : |JT t| ≤ 144)
    (hWTail : |W t-WT t| ≤ 1/100000000)
    (hJTail : |J t-JT t| ≤ 1/1000000) :
    |stationF W J t-stationF WT JT t| ≤ 1/1000 := by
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

theorem six_station_deriv_approx_real (W J WT JT : ℝ → ℝ) {t j jt f₀ : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hJ : |J t| ≤ 144) (hJT : |JT t| ≤ 144) (hjt : |jt| ≤ 2160)
    (hWTail : |W t-WT t| ≤ 1/100000000)
    (hJTail : |J t-JT t| ≤ 1/1000000)
    (hJDTail : |j-jt| ≤ 2/1000000)
    (hDW : HasDerivAt W (t^5*J t) t) (hDJ : HasDerivAt J j t)
    (hDWT : HasDerivAt WT (t^5*JT t) t) (hDJT : HasDerivAt JT jt t)
    (hF₀ : HasDerivAt stationBase f₀ t) :
    |deriv (stationF W J) t-deriv (stationF WT JT) t| ≤ 1/1000 := by
  rw [(stationF_deriv W J hDW hDJ hF₀).deriv,(stationF_deriv WT JT hDWT hDJT hF₀).deriv]
  have hc : 0 ≤ 1-t^6 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht₀ ht₁ 6)
  have hc' : 1-t^6 ≤ 1 := by linarith [pow_nonneg ht₀ 6]
  have ht : t^5 ≤ 1 := by simpa using pow_le_pow_left₀ ht₀ ht₁ 5
  have hM := abs_mul_sub_bound hW hJT hWTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hS := abs_mul_sub_bound hJ hJT hJTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hN := abs_mul_sub_bound hW hjt hWTail hJDTail (by norm_num) (by norm_num) (by norm_num)
  have he : (f₀-40*t^5*W t*J t-2*(1-t^6)*(t^5*(J t)^2+W t*j))-
      (f₀-40*t^5*WT t*JT t-2*(1-t^6)*(t^5*(JT t)^2+WT t*jt)) =
      -(40*t^5)*(W t*J t-WT t*JT t)-2*(1-t^6)*
        (t^5*(J t*J t-JT t*JT t)+(W t*j-WT t*jt)) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 40*t^5),
    abs_of_nonneg (mul_nonneg (by norm_num) hc)]
  have h1 : 40*t^5*|W t*J t-WT t*JT t| ≤ 40*(2*(1/1000000:ℝ)+(1/100000000)*144) :=
    mul_le_mul (by linarith) hM (abs_nonneg _) (by norm_num)
  have h2 : |t^5*(J t*J t-JT t*JT t)| ≤ 144*(1/1000000:ℝ)+(1/1000000)*144 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht₀ _)]
    have h := mul_le_mul ht hS (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have h3 := (abs_add_le _ _).trans (add_le_add h2 hN)
  have h4 : 2*(1-t^6)*|t^5*(J t*J t-JT t*JT t)+(W t*j-WT t*jt)| ≤
      2*((144*(1/1000000:ℝ)+(1/1000000)*144)+(2*(2/1000000)+(1/100000000)*2160)) :=
    mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)
  linarith only [h1,h4]

#print axioms varianceNumeratorUser_deriv
#print axioms stationF_deriv
#print axioms six_station_approx_real
#print axioms six_station_deriv_approx_real
end VarianceDSix

