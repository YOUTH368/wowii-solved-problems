import BandBase
set_option maxHeartbeats 1500000
open Set
open scoped Topology
noncomputable section
namespace VarianceDNine

def meanNumeratorNine (t : ℝ) : ℝ :=
  290304/230945-9*t^9/5-9*t^11/11+18*t^13/143-18*t^15/715+9*t^17/2431+17073*t^19/13585

def shellVarianceNumeratorNine (t : ℝ) : ℝ :=
  (18/11)*(1-t^11)*(1-t^9)^3-(meanNumeratorNine t)^2

def shellVarianceScalarNine (t : ℝ) : ℝ :=
  shellVarianceNumeratorNine t*(1-t^9)^(-38/9:ℝ)

def shellDerivativePolynomialNine (t : ℝ) : ℝ :=
  (-205348133:ℝ) +
  (-821392532:ℝ)*t^1 +
  (-1331972685:ℝ)*t^2 +
  (-1220928080:ℝ)*t^3 +
  (-613670045:ℝ)*t^4 +
  (364390092:ℝ)*t^5 +
  (1735896043:ℝ)*t^6 +
  (3523491520:ℝ)*t^7 +
  (5725144395:ℝ)*t^8 +
  (11288432632:ℝ)*t^9 +
  (13798920499:ℝ)*t^10 +
  (14737809429:ℝ)*t^11 +
  (15586300855:ℝ)*t^12 +
  (15849777925:ℝ)*t^13 +
  (15033623787:ℝ)*t^14 +
  (13301963701:ℝ)*t^15 +
  (10818922927:ℝ)*t^16 +
  (7540905015:ℝ)*t^17 +
  (1740031630:ℝ)*t^18 +
  (2136663469:ℝ)*t^19 +
  (761458914:ℝ)*t^20 +
  (-740760143:ℝ)*t^21 +
  (-1264827290:ℝ)*t^22 +
  (-1283556915:ℝ)*t^23 +
  (-1017924182:ℝ)*t^24 +
  (-353458334:ℝ)*t^25 +
  (742508406:ℝ)*t^26 +
  (-556736040:ℝ)*t^27 +
  (-2813490:ℝ)*t^28 +
  (99808704:ℝ)*t^29 +
  (10440126:ℝ)*t^30 +
  (-11609640:ℝ)*t^31 +
  (-2902410:ℝ)*t^32

def shellMobiusPolynomialNine (z : ℝ) : ℝ :=
  (-205348133:ℝ) +
  (-7392532788:ℝ)*z^1 +
  (-128647815145:ℝ)*z^2 +
  (-1441654375690:ℝ)*z^3 +
  (-11691906996360:ℝ)*z^4 +
  (-73117625923136:ℝ)*z^5 +
  (-366832837329416:ℝ)*z^6 +
  (-1516594148033520:ℝ)*z^7 +
  (-5266551004349980:ℝ)*z^8 +
  (-15579301140418788:ℝ)*z^9 +
  (-39674207036827080:ℝ)*z^10 +
  (-87667831922197527:ℝ)*z^11 +
  (-169074648795086775:ℝ)*z^12 +
  (-285760866740760585:ℝ)*z^13 +
  (-424336065363112095:ℝ)*z^14 +
  (-554142873307752783:ℝ)*z^15 +
  (-635946207424799283:ℝ)*z^16 +
  (-639559988341867665:ℝ)*z^17 +
  (-560434651450617330:ℝ)*z^18 +
  (-423537594474184488:ℝ)*z^19 +
  (-270949561993876248:ℝ)*z^20 +
  (-141353442676692540:ℝ)*z^21 +
  (-54756927071447040:ℝ)*z^22 +
  (-10302690524702040:ℝ)*z^23 +
  (5244033911877540:ℝ)*z^24 +
  (6706347774175665:ℝ)*z^25 +
  (4089143329905285:ℝ)*z^26 +
  (1754168844066975:ℝ)*z^27 +
  (563056949753865:ℝ)*z^28 +
  (134423632284525:ℝ)*z^29 +
  (22749163169175:ℝ)*z^30 +
  (2444687507925:ℝ)*z^31 +
  (125368590150:ℝ)*z^32

theorem shell_mobius_polynomial_identity {z : ℝ} (hz : 0 < z) :
    (1+z)^32*shellDerivativePolynomialNine (z/(1+z)) = shellMobiusPolynomialNine z := by
  have hne : 1+z ≠ 0 := by positivity
  unfold shellDerivativePolynomialNine shellMobiusPolynomialNine
  field_simp [hne]
  ring

def shellMobiusMonotoneNine (z : ℝ) : ℝ :=
  (-205348133:ℝ)/z^23 +
  (-7392532788:ℝ)/z^22 +
  (-128647815145:ℝ)/z^21 +
  (-1441654375690:ℝ)/z^20 +
  (-11691906996360:ℝ)/z^19 +
  (-73117625923136:ℝ)/z^18 +
  (-366832837329416:ℝ)/z^17 +
  (-1516594148033520:ℝ)/z^16 +
  (-5266551004349980:ℝ)/z^15 +
  (-15579301140418788:ℝ)/z^14 +
  (-39674207036827080:ℝ)/z^13 +
  (-87667831922197527:ℝ)/z^12 +
  (-169074648795086775:ℝ)/z^11 +
  (-285760866740760585:ℝ)/z^10 +
  (-424336065363112095:ℝ)/z^9 +
  (-554142873307752783:ℝ)/z^8 +
  (-635946207424799283:ℝ)/z^7 +
  (-639559988341867665:ℝ)/z^6 +
  (-560434651450617330:ℝ)/z^5 +
  (-423537594474184488:ℝ)/z^4 +
  (-270949561993876248:ℝ)/z^3 +
  (-141353442676692540:ℝ)/z^2 +
  (-54756927071447040:ℝ)/z^1 +
  (-10302690524702040:ℝ) +
  (5244033911877540:ℝ)*z^1 +
  (6706347774175665:ℝ)*z^2 +
  (4089143329905285:ℝ)*z^3 +
  (1754168844066975:ℝ)*z^4 +
  (563056949753865:ℝ)*z^5 +
  (134423632284525:ℝ)*z^6 +
  (22749163169175:ℝ)*z^7 +
  (2444687507925:ℝ)*z^8 +
  (125368590150:ℝ)*z^9

theorem shell_mobius_monotone_eq {z : ℝ} (hz : 0 < z) :
    shellMobiusMonotoneNine z = shellMobiusPolynomialNine z/z^23 := by
  unfold shellMobiusMonotoneNine shellMobiusPolynomialNine
  field_simp [hz.ne']

theorem shell_mobius_strictMono : StrictMonoOn shellMobiusMonotoneNine (Ioi 0) := by
  intro x hx y hy hxy
  change (0:ℝ) < x at hx
  change (0:ℝ) < y at hy
  have hPow (k : ℕ) : x^k ≤ y^k := pow_le_pow_left₀ hx.le hxy.le k
  have hInv (k : ℕ) : (1:ℝ)/y^k ≤ 1/x^k :=
    one_div_le_one_div_of_le (pow_pos hx _) (hPow _)
  unfold shellMobiusMonotoneNine
  have hI0 : (-205348133:ℝ)/x^23 ≤ (-205348133:ℝ)/y^23 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 23) (by norm_num : (-205348133:ℝ) ≤ 0)
  have hI1 : (-7392532788:ℝ)/x^22 ≤ (-7392532788:ℝ)/y^22 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 22) (by norm_num : (-7392532788:ℝ) ≤ 0)
  have hI2 : (-128647815145:ℝ)/x^21 ≤ (-128647815145:ℝ)/y^21 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 21) (by norm_num : (-128647815145:ℝ) ≤ 0)
  have hI3 : (-1441654375690:ℝ)/x^20 ≤ (-1441654375690:ℝ)/y^20 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 20) (by norm_num : (-1441654375690:ℝ) ≤ 0)
  have hI4 : (-11691906996360:ℝ)/x^19 ≤ (-11691906996360:ℝ)/y^19 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 19) (by norm_num : (-11691906996360:ℝ) ≤ 0)
  have hI5 : (-73117625923136:ℝ)/x^18 ≤ (-73117625923136:ℝ)/y^18 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 18) (by norm_num : (-73117625923136:ℝ) ≤ 0)
  have hI6 : (-366832837329416:ℝ)/x^17 ≤ (-366832837329416:ℝ)/y^17 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 17) (by norm_num : (-366832837329416:ℝ) ≤ 0)
  have hI7 : (-1516594148033520:ℝ)/x^16 ≤ (-1516594148033520:ℝ)/y^16 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 16) (by norm_num : (-1516594148033520:ℝ) ≤ 0)
  have hI8 : (-5266551004349980:ℝ)/x^15 ≤ (-5266551004349980:ℝ)/y^15 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 15) (by norm_num : (-5266551004349980:ℝ) ≤ 0)
  have hI9 : (-15579301140418788:ℝ)/x^14 ≤ (-15579301140418788:ℝ)/y^14 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 14) (by norm_num : (-15579301140418788:ℝ) ≤ 0)
  have hI10 : (-39674207036827080:ℝ)/x^13 ≤ (-39674207036827080:ℝ)/y^13 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 13) (by norm_num : (-39674207036827080:ℝ) ≤ 0)
  have hI11 : (-87667831922197527:ℝ)/x^12 ≤ (-87667831922197527:ℝ)/y^12 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 12) (by norm_num : (-87667831922197527:ℝ) ≤ 0)
  have hI12 : (-169074648795086775:ℝ)/x^11 ≤ (-169074648795086775:ℝ)/y^11 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 11) (by norm_num : (-169074648795086775:ℝ) ≤ 0)
  have hI13 : (-285760866740760585:ℝ)/x^10 ≤ (-285760866740760585:ℝ)/y^10 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 10) (by norm_num : (-285760866740760585:ℝ) ≤ 0)
  have hI14 : (-424336065363112095:ℝ)/x^9 ≤ (-424336065363112095:ℝ)/y^9 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 9) (by norm_num : (-424336065363112095:ℝ) ≤ 0)
  have hI15 : (-554142873307752783:ℝ)/x^8 ≤ (-554142873307752783:ℝ)/y^8 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 8) (by norm_num : (-554142873307752783:ℝ) ≤ 0)
  have hI16 : (-635946207424799283:ℝ)/x^7 ≤ (-635946207424799283:ℝ)/y^7 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 7) (by norm_num : (-635946207424799283:ℝ) ≤ 0)
  have hI17 : (-639559988341867665:ℝ)/x^6 ≤ (-639559988341867665:ℝ)/y^6 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 6) (by norm_num : (-639559988341867665:ℝ) ≤ 0)
  have hI18 : (-560434651450617330:ℝ)/x^5 ≤ (-560434651450617330:ℝ)/y^5 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 5) (by norm_num : (-560434651450617330:ℝ) ≤ 0)
  have hI19 : (-423537594474184488:ℝ)/x^4 ≤ (-423537594474184488:ℝ)/y^4 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 4) (by norm_num : (-423537594474184488:ℝ) ≤ 0)
  have hI20 : (-270949561993876248:ℝ)/x^3 ≤ (-270949561993876248:ℝ)/y^3 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 3) (by norm_num : (-270949561993876248:ℝ) ≤ 0)
  have hI21 : (-141353442676692540:ℝ)/x^2 ≤ (-141353442676692540:ℝ)/y^2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 2) (by norm_num : (-141353442676692540:ℝ) ≤ 0)
  have hI22 : (-54756927071447040:ℝ)/x^1 ≤ (-54756927071447040:ℝ)/y^1 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 1) (by norm_num : (-54756927071447040:ℝ) ≤ 0)
  linarith only [hxy,hI0,hI1,hI2,hI3,hI4,hI5,hI6,hI7,hI8,hI9,hI10,hI11,hI12,hI13,hI14,hI15,hI16,hI17,hI18,hI19,hI20,hI21,hI22,hPow 2,hPow 3,hPow 4,hPow 5,hPow 6,hPow 7,hPow 8,hPow 9]

theorem shell_derivative_polynomial_at_most_one_root
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hT : shellDerivativePolynomialNine t = 0) (hU : shellDerivativePolynomialNine u = 0) :
    t=u := by
  let z (t : ℝ) := t/(1-t)
  have hz (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < z s := div_pos hs.1 (sub_pos.mpr hs.2)
  have hback (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : z s/(1+z s) = s := by
    have hd : 1-s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hp : 1+z s ≠ 0 := by linarith [hz s hs]
    unfold z at hp ⊢
    field_simp [hd,hp]
    ring
  have hzero (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (hh : shellDerivativePolynomialNine s=0) :
      shellMobiusMonotoneNine (z s) = 0 := by
    have hi := shell_mobius_polynomial_identity (hz s hs)
    rw [hback s hs,hh,mul_zero] at hi
    rw [shell_mobius_monotone_eq (hz s hs),← hi,zero_div]
  have hzt : z t ∈ Ioi (0:ℝ) := hz t ht
  have hzu : z u ∈ Ioi (0:ℝ) := hz u hu
  have he := shell_mobius_strictMono.injOn hzt hzu ((hzero t ht hT).trans (hzero u hu hU).symm)
  rw [← hback t ht,← hback u hu,he]


theorem shell_derivative_polynomial_sign_certificate :
    shellDerivativePolynomialNine (67609820/100000000) < 0 ∧
      0 < shellDerivativePolynomialNine (67609821/100000000) := by
  norm_num [shellDerivativePolynomialNine]

theorem shell_derivative_polynomial_unique_root_bracket :
    ∃ t : ℝ, t ∈ Ioo (67609820/100000000:ℝ) (67609821/100000000) ∧
      shellDerivativePolynomialNine t = 0 ∧
      ∀ u : ℝ, u ∈ Ioo (0:ℝ) 1 → shellDerivativePolynomialNine u = 0 → u = t := by
  let L : ℝ := 67609820/100000000
  let U : ℝ := 67609821/100000000
  have hLU : L ≤ U := by norm_num [L,U]
  have hsgn₁ : shellDerivativePolynomialNine L < 0 := shell_derivative_polynomial_sign_certificate.1
  have hsgn₂ : 0 < shellDerivativePolynomialNine U := shell_derivative_polynomial_sign_certificate.2
  have hc : Continuous shellDerivativePolynomialNine := by unfold shellDerivativePolynomialNine; fun_prop
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc hLU hc.continuousOn
    (show (0:ℝ) ∈ Icc (shellDerivativePolynomialNine L) (shellDerivativePolynomialNine U)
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


def meanNumeratorNineDeriv (t : ℝ) : ℝ :=
  -81*t^8/5-9*t^10+234*t^12/143-270*t^14/715+153*t^16/2431+324387*t^18/13585

theorem meanNumeratorNine_hasDerivAt (t : ℝ) :
    HasDerivAt meanNumeratorNine (meanNumeratorNineDeriv t) t := by
  have h := hasDerivAt_id t
  have hd := (((((((hasDerivAt_const t (290304/230945:ℝ)).sub ((h.pow 9).const_mul (9/5))).sub
    ((h.pow 11).const_mul (9/11))).add ((h.pow 13).const_mul (18/143))).sub
    ((h.pow 15).const_mul (18/715))).add ((h.pow 17).const_mul (9/2431))).add
    ((h.pow 19).const_mul (17073/13585)))
  convert hd using 1 <;> try rfl
  · unfold meanNumeratorNine
    funext s
    norm_num [Pi.sub_apply,Pi.add_apply,id_eq]
    ring
  · unfold meanNumeratorNineDeriv
    norm_num
    ring

def shellVarianceNumeratorNineDeriv (t : ℝ) : ℝ :=
  (18/11)*(-11*t^10*(1-t^9)^3 - 27*t^8*(1-t^11)*(1-t^9)^2)
     -2*meanNumeratorNine t*meanNumeratorNineDeriv t

theorem shellVarianceNumeratorNine_hasDerivAt (t : ℝ) :
    HasDerivAt shellVarianceNumeratorNine (shellVarianceNumeratorNineDeriv t) t := by
  have h := hasDerivAt_id t
  have h₁ := (hasDerivAt_const t (1:ℝ)).sub (h.pow 11)
  have h₂ := (hasDerivAt_const t (1:ℝ)).sub (h.pow 9)
  have hW := meanNumeratorNine_hasDerivAt t
  have H := (((h₁.mul (h₂.pow 3)).const_mul (18/11)).sub (hW.pow 2))
  convert H using 1 <;> try rfl
  · funext x
    simp [shellVarianceNumeratorNine,Pi.pow_apply,Pi.sub_apply]
    ring
  · unfold shellVarianceNumeratorNineDeriv
    simp only [Pi.pow_apply,Pi.sub_apply]
    norm_num
    ring

theorem shell_derivative_factorisation (t : ℝ) :
    (1-t^9)*shellVarianceNumeratorNineDeriv t+38*t^8*shellVarianceNumeratorNine t =
      (18/2807136475)*t^8*(1-t)^4*shellDerivativePolynomialNine t := by
  unfold shellVarianceNumeratorNineDeriv shellVarianceNumeratorNine meanNumeratorNineDeriv
    meanNumeratorNine shellDerivativePolynomialNine
  ring

theorem shellVarianceScalarNine_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt shellVarianceScalarNine
      ((1-t^9)^(-47/9:ℝ)*((18/2807136475)*t^8*(1-t)^4*shellDerivativePolynomialNine t)) t := by
  have ha : 0 < 1-t^9 := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (9:ℕ) ≠ 0)
    rw [one_pow] at hh
    linarith
  have hD : HasDerivAt (fun x : ℝ => 1-x^9) (-9*t^8) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 9) using 1 <;> try rfl
    norm_num
  have hPow := (Real.hasDerivAt_rpow_const (x:=1-t^9) (p:=(-38/9))
    (Or.inl ha.ne')).comp t hD
  have hfac : (1-t^9)^(-38/9:ℝ) = (1-t^9)^(-47/9:ℝ)*(1-t^9) := by
    rw [show (-38/9:ℝ)=(-47/9)+1 by norm_num,Real.rpow_add ha,Real.rpow_one]
  have hh := (shellVarianceNumeratorNine_hasDerivAt t).mul hPow
  have he : (1-t^9)^(-47/9:ℝ)*((18/2807136475)*t^8*(1-t)^4*shellDerivativePolynomialNine t) =
      shellVarianceNumeratorNineDeriv t*(1-t^9)^(-38/9:ℝ)+
        shellVarianceNumeratorNine t*((-38/9)*(1-t^9)^((-38/9:ℝ)-1)*(-9*t^8)) := by
    rw [hfac,show (-38/9:ℝ)-1=-47/9 by norm_num,← shell_derivative_factorisation]
    ring
  rw [he]
  exact hh

theorem shellVarianceScalarNine_deriv_eq_zero_iff {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv shellVarianceScalarNine t = 0 ↔ shellDerivativePolynomialNine t = 0 := by
  have ha : 0 < 1-t^9 := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (9:ℕ) ≠ 0)
    rw [one_pow] at hh
    linarith
  rw [(shellVarianceScalarNine_hasDerivAt ht).deriv]
  have h₁ : 0 < (1-t^9)^(-47/9:ℝ) := Real.rpow_pos_of_pos ha _
  have h₂ : 0 < t^8 := pow_pos ht.1 _
  have h₃ : 0 < (1-t)^4 := pow_pos (sub_pos.mpr ht.2) _
  simp only [mul_eq_zero, h₁.ne', h₂.ne',h₃.ne',false_or,
    show (18/2807136475:ℝ) ≠ 0 by norm_num]

#print axioms shell_derivative_polynomial_unique_root_bracket
#print axioms shellVarianceScalarNine_deriv_eq_zero_iff
end VarianceDNine
