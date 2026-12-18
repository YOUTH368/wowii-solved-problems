import BandBase
set_option maxHeartbeats 1000000
open Set
open scoped Topology
noncomputable section
namespace VarianceDSeven

noncomputable def meanNumeratorSeven (t : ℝ) : ℝ :=
  6272-9009*t^7-4004*t^9+546*t^11-84*t^13+6279*t^15

noncomputable def shellVarianceNumeratorSeven (t : ℝ) : ℝ :=
  14*5148^2*(1-t^9)*(1-t^7)^3-9*(meanNumeratorSeven t)^2

noncomputable def shellVarianceScalarSeven (t : ℝ) : ℝ :=
  shellVarianceNumeratorSeven t*(1-t^7)^(-30/7:ℝ)/(9*5148^2)

noncomputable def shellDerivativePolynomialSeven (t : ℝ) : ℝ :=
  -429776
   - 1719104*t^1
   - 2368976*t^2
   - 880384*t^3
   + 2451888*t^4
   + 7333056*t^5
   + 13794480*t^6
   + 30197413*t^7
   + 36773188*t^8
   + 37884674*t^9
   + 37894740*t^10
   + 35413235*t^11
   + 29050008*t^12
   + 19202764*t^13
   + 1852224*t^14
   + 3601883*t^15
   + 505308*t^16
   - 2598814*t^17
   - 2641564*t^18
   - 802995*t^19
   + 2417520*t^20
   - 1610112*t^21
   - 151368*t^22
   + 200928*t^23
   + 50232*t^24

noncomputable def shellMobiusPolynomialSeven (z : ℝ) : ℝ :=
  -429776
   - 12033728*z^1
   - 160526544*z^2
   - 1357797792*z^3
   - 8174602592*z^4
   - 37266597888*z^5
   - 133573249888*z^6
   - 385611693467*z^7
   - 910563690855*z^8
   - 1774196001942*z^9
   - 2859565612358*z^10
   - 3792848006311*z^11
   - 4067796923099*z^12
   - 3370776034808*z^13
   - 1872332793968*z^14
   - 190943790128*z^15
   + 999262023760*z^16
   + 1394254840160*z^17
   + 1162943701920*z^18
   + 700514680320*z^19
   + 315351193248*z^20
   + 104679089424*z^21
   + 24360790272*z^22
   + 3558596496*z^23
   + 245420448*z^24

theorem shell_mobius_polynomial_identity {z : ℝ} (hz : 0 < z) :
    (1+z)^24*shellDerivativePolynomialSeven (z/(1+z)) = shellMobiusPolynomialSeven z := by
  have hne : 1+z ≠ 0 := by positivity
  unfold shellDerivativePolynomialSeven shellMobiusPolynomialSeven
  field_simp [hne]
  ring

noncomputable def shellMobiusMonotoneSeven (z : ℝ) : ℝ :=
  (-429776:ℝ)/z^15 +
  (-12033728:ℝ)/z^14 +
  (-160526544:ℝ)/z^13 +
  (-1357797792:ℝ)/z^12 +
  (-8174602592:ℝ)/z^11 +
  (-37266597888:ℝ)/z^10 +
  (-133573249888:ℝ)/z^9 +
  (-385611693467:ℝ)/z^8 +
  (-910563690855:ℝ)/z^7 +
  (-1774196001942:ℝ)/z^6 +
  (-2859565612358:ℝ)/z^5 +
  (-3792848006311:ℝ)/z^4 +
  (-4067796923099:ℝ)/z^3 +
  (-3370776034808:ℝ)/z^2 +
  (-1872332793968:ℝ)/z^1 +
  (-190943790128:ℝ) +
  999262023760*z^1 +
  1394254840160*z^2 +
  1162943701920*z^3 +
  700514680320*z^4 +
  315351193248*z^5 +
  104679089424*z^6 +
  24360790272*z^7 +
  3558596496*z^8 +
  245420448*z^9

theorem shell_mobius_monotone_eq {z : ℝ} (hz : 0 < z) :
    shellMobiusMonotoneSeven z = shellMobiusPolynomialSeven z/z^15 := by
  unfold shellMobiusMonotoneSeven shellMobiusPolynomialSeven
  field_simp [hz.ne']
  ring

theorem shell_mobius_strictMono : StrictMonoOn shellMobiusMonotoneSeven (Ioi 0) := by
  intro x hx y hy hxy
  change (0:ℝ) < x at hx
  change (0:ℝ) < y at hy
  have hPow (k : ℕ) : x^k ≤ y^k := pow_le_pow_left₀ hx.le hxy.le k
  have hInv (k : ℕ) : (1:ℝ)/y^k ≤ 1/x^k :=
    one_div_le_one_div_of_le (pow_pos hx _) (hPow _)
  unfold shellMobiusMonotoneSeven
  have hI0 : (-429776:ℝ)/x^15 ≤ (-429776)/y^15 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 15) (by norm_num : (-429776:ℝ) ≤ 0)
  have hI1 : (-12033728:ℝ)/x^14 ≤ (-12033728)/y^14 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 14) (by norm_num : (-12033728:ℝ) ≤ 0)
  have hI2 : (-160526544:ℝ)/x^13 ≤ (-160526544)/y^13 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 13) (by norm_num : (-160526544:ℝ) ≤ 0)
  have hI3 : (-1357797792:ℝ)/x^12 ≤ (-1357797792)/y^12 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 12) (by norm_num : (-1357797792:ℝ) ≤ 0)
  have hI4 : (-8174602592:ℝ)/x^11 ≤ (-8174602592)/y^11 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 11) (by norm_num : (-8174602592:ℝ) ≤ 0)
  have hI5 : (-37266597888:ℝ)/x^10 ≤ (-37266597888)/y^10 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 10) (by norm_num : (-37266597888:ℝ) ≤ 0)
  have hI6 : (-133573249888:ℝ)/x^9 ≤ (-133573249888)/y^9 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 9) (by norm_num : (-133573249888:ℝ) ≤ 0)
  have hI7 : (-385611693467:ℝ)/x^8 ≤ (-385611693467)/y^8 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 8) (by norm_num : (-385611693467:ℝ) ≤ 0)
  have hI8 : (-910563690855:ℝ)/x^7 ≤ (-910563690855)/y^7 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 7) (by norm_num : (-910563690855:ℝ) ≤ 0)
  have hI9 : (-1774196001942:ℝ)/x^6 ≤ (-1774196001942)/y^6 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 6) (by norm_num : (-1774196001942:ℝ) ≤ 0)
  have hI10 : (-2859565612358:ℝ)/x^5 ≤ (-2859565612358)/y^5 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 5) (by norm_num : (-2859565612358:ℝ) ≤ 0)
  have hI11 : (-3792848006311:ℝ)/x^4 ≤ (-3792848006311)/y^4 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 4) (by norm_num : (-3792848006311:ℝ) ≤ 0)
  have hI12 : (-4067796923099:ℝ)/x^3 ≤ (-4067796923099)/y^3 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 3) (by norm_num : (-4067796923099:ℝ) ≤ 0)
  have hI13 : (-3370776034808:ℝ)/x^2 ≤ (-3370776034808)/y^2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 2) (by norm_num : (-3370776034808:ℝ) ≤ 0)
  have hI14 : (-1872332793968:ℝ)/x^1 ≤ (-1872332793968)/y^1 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 1) (by norm_num : (-1872332793968:ℝ) ≤ 0)
  linarith only [hxy,hI0,hI1,hI2,hI3,hI4,hI5,hI6,hI7,hI8,hI9,hI10,hI11,hI12,hI13,hI14,hPow 2,hPow 3,hPow 4,hPow 5,hPow 6,hPow 7,hPow 8,hPow 9]

theorem shell_derivative_polynomial_at_most_one_root
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hT : shellDerivativePolynomialSeven t = 0) (hU : shellDerivativePolynomialSeven u = 0) :
    t=u := by
  let z (t : ℝ) := t/(1-t)
  have hz (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < z s := div_pos hs.1 (sub_pos.mpr hs.2)
  have hback (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : z s/(1+z s) = s := by
    have hd : 1-s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hp : 1+z s ≠ 0 := by linarith [hz s hs]
    unfold z at hp ⊢
    field_simp [hd,hp]
    ring
  have hzero (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (hh : shellDerivativePolynomialSeven s=0) :
      shellMobiusMonotoneSeven (z s) = 0 := by
    have hi := shell_mobius_polynomial_identity (hz s hs)
    rw [hback s hs,hh,mul_zero] at hi
    rw [shell_mobius_monotone_eq (hz s hs),← hi,zero_div]
  have hzt : z t ∈ Ioi (0:ℝ) := hz t ht
  have hzu : z u ∈ Ioi (0:ℝ) := hz u hu
  have he := shell_mobius_strictMono.injOn hzt hzu ((hzero t ht hT).trans (hzero u hu hU).symm)
  rw [← hback t ht,← hback u hu,he]


theorem shell_derivative_polynomial_sign_certificate :
    shellDerivativePolynomialSeven (556684400/1000000000) < 0 ∧
      0 < shellDerivativePolynomialSeven (556684401/1000000000) := by
  norm_num [shellDerivativePolynomialSeven]

theorem shell_derivative_polynomial_unique_root_bracket :
    ∃ t : ℝ, t ∈ Ioo (556684400/1000000000:ℝ) (556684401/1000000000) ∧
      shellDerivativePolynomialSeven t = 0 ∧
      ∀ u : ℝ, u ∈ Ioo (0:ℝ) 1 → shellDerivativePolynomialSeven u = 0 → u = t := by
  let L : ℝ := 556684400/1000000000
  let U : ℝ := 556684401/1000000000
  have hLU : L ≤ U := by norm_num [L,U]
  have hsgn₁ : shellDerivativePolynomialSeven L < 0 := shell_derivative_polynomial_sign_certificate.1
  have hsgn₂ : 0 < shellDerivativePolynomialSeven U := shell_derivative_polynomial_sign_certificate.2
  have hc : Continuous shellDerivativePolynomialSeven := by unfold shellDerivativePolynomialSeven; fun_prop
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc hLU hc.continuousOn
    (show (0:ℝ) ∈ Icc (shellDerivativePolynomialSeven L) (shellDerivativePolynomialSeven U)
      from ⟨hsgn₁.le,hsgn₂.le⟩)
  have hL : L < t := by
    apply lt_of_le_of_ne ht.1
    intro e
    rw [e,hzero] at hsgn₁
    exact (lt_irrefl _ hsgn₁)
  have hU : t < U := by
    apply lt_of_le_of_ne ht.2
    intro e
    rw [← e,hzero] at hsgn₂
    exact (lt_irrefl _ hsgn₂)
  have ht01 : t ∈ Ioo (0:ℝ) 1 :=
    ⟨(show 0<L by norm_num [L]).trans hL,hU.trans (by norm_num [U])⟩
  exact ⟨t,⟨hL,hU⟩,hzero,fun u hu h => shell_derivative_polynomial_at_most_one_root hu ht01 h hzero⟩

end VarianceDSeven
#print axioms VarianceDSeven.shell_derivative_polynomial_unique_root_bracket

namespace VarianceDSeven
noncomputable def meanNumeratorSevenDeriv (t : ℝ) : ℝ :=
  -63063*t^6-36036*t^8+6006*t^10-1092*t^12+94185*t^14

theorem meanNumeratorSeven_hasDerivAt (t : ℝ) :
    HasDerivAt meanNumeratorSeven (meanNumeratorSevenDeriv t) t := by
  have h := hasDerivAt_id t
  have hd := ((((((hasDerivAt_const t (6272:ℝ)).sub ((h.pow 7).const_mul 9009)).sub
    ((h.pow 9).const_mul 4004)).add ((h.pow 11).const_mul 546)).sub ((h.pow 13).const_mul 84)).add ((h.pow 15).const_mul 6279))
  convert hd using 1 <;> try rfl
  unfold meanNumeratorSevenDeriv
  norm_num
  ring

noncomputable def shellVarianceNumeratorSevenDeriv (t : ℝ) : ℝ :=
  14*5148^2*(-9*t^8*(1-t^7)^3 - 21*t^6*(1-t^9)*(1-t^7)^2)
     -18*meanNumeratorSeven t*meanNumeratorSevenDeriv t

theorem shellVarianceNumeratorSeven_hasDerivAt (t : ℝ) :
    HasDerivAt shellVarianceNumeratorSeven (shellVarianceNumeratorSevenDeriv t) t := by
  have h := hasDerivAt_id t
  have h₁ := (hasDerivAt_const t (1:ℝ)).sub (h.pow 9)
  have h₂ := (hasDerivAt_const t (1:ℝ)).sub (h.pow 7)
  have hW := meanNumeratorSeven_hasDerivAt t
  have H := (((h₁.mul (h₂.pow 3)).const_mul (14*5148^2)).sub ((hW.pow 2).const_mul 9))
  convert H using 1 <;> try rfl
  · funext x
    simp [shellVarianceNumeratorSeven,Pi.pow_apply,Pi.sub_apply]
    ring
  · unfold shellVarianceNumeratorSevenDeriv
    simp only [Pi.pow_apply,Pi.sub_apply]
    norm_num
    ring

theorem shell_derivative_factorisation (t : ℝ) :
    (1-t^7)*shellVarianceNumeratorSevenDeriv t+30*t^6*shellVarianceNumeratorSeven t =
      378*t^6*(1-t)^4*shellDerivativePolynomialSeven t := by
  unfold shellVarianceNumeratorSevenDeriv shellVarianceNumeratorSeven meanNumeratorSevenDeriv
    meanNumeratorSeven shellDerivativePolynomialSeven
  ring

theorem shellVarianceScalarSeven_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt shellVarianceScalarSeven
      ((1-t^7)^(-37/7:ℝ)*(378*t^6*(1-t)^4*shellDerivativePolynomialSeven t)/(9*5148^2)) t := by
  have ha : 0 < 1-t^7 := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (7:ℕ) ≠ 0)
    rw [one_pow] at hh
    linarith
  have hD : HasDerivAt (fun x : ℝ => 1-x^7) (-7*t^6) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 7) using 1 <;> try rfl
    norm_num
  have hPow := (Real.hasDerivAt_rpow_const (x:=1-t^7) (p:=(-30/7))
    (Or.inl ha.ne')).comp t hD
  have hfac : (1-t^7)^(-30/7:ℝ) = (1-t^7)^(-37/7:ℝ)*(1-t^7) := by
    rw [show (-30/7:ℝ)=(-37/7)+1 by norm_num,Real.rpow_add ha,Real.rpow_one]
  have hh := ((shellVarianceNumeratorSeven_hasDerivAt t).mul hPow).div_const (9*5148^2)
  have he : (1-t^7)^(-37/7:ℝ)*(378*t^6*(1-t)^4*shellDerivativePolynomialSeven t)/(9*5148^2) =
      (shellVarianceNumeratorSevenDeriv t*(1-t^7)^(-30/7:ℝ)+
        shellVarianceNumeratorSeven t*((-30/7)*(1-t^7)^((-30/7:ℝ)-1)*(-7*t^6)))/(9*5148^2) := by
    rw [hfac,show (-30/7:ℝ)-1=-37/7 by norm_num,← shell_derivative_factorisation]
    ring
  rw [he]
  exact hh

theorem shellVarianceScalarSeven_deriv_eq_zero_iff {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv shellVarianceScalarSeven t = 0 ↔ shellDerivativePolynomialSeven t = 0 := by
  have ha : 0 < 1-t^7 := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (7:ℕ) ≠ 0)
    rw [one_pow] at hh
    linarith
  rw [(shellVarianceScalarSeven_hasDerivAt ht).deriv]
  have h₁ : 0 < (1-t^7)^(-37/7:ℝ) := Real.rpow_pos_of_pos ha _
  have h₂ : 0 < t^6 := pow_pos ht.1 _
  have h₃ : 0 < (1-t)^4 := pow_pos (sub_pos.mpr ht.2) _
  simp only [div_eq_zero_iff, mul_eq_zero, h₁.ne', h₂.ne',h₃.ne',false_or,
    show (378:ℝ) ≠ 0 by norm_num,
    show (9*(5148:ℝ)^2) ≠ 0 by norm_num,or_false]


#print axioms shellVarianceScalarSeven_deriv_eq_zero_iff
end VarianceDSeven
