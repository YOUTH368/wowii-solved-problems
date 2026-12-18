import BandBase
set_option maxHeartbeats 4000000
open Set
open scoped Topology
noncomputable section
namespace VarianceDEleven

def meanNumeratorEleven (t : ℝ) : ℝ :=
  ((123904:ℝ)/96577) +
  ((-11:ℝ)/6)*t^11 +
  ((-11:ℝ)/13)*t^13 +
  ((11:ℝ)/78)*t^15 +
  ((-22:ℝ)/663)*t^17 +
  ((55:ℝ)/8398)*t^19 +
  ((-11:ℝ)/12597)*t^21 +
  ((19063:ℝ)/14858)*t^23

def shellVarianceNumeratorEleven (t : ℝ) : ℝ :=
  (22/13)*(1-t^13)*(1-t^11)^3-(meanNumeratorEleven t)^2

def shellVarianceScalarEleven (t : ℝ) : ℝ :=
  shellVarianceNumeratorEleven t*(1-t^11)^(-46/11:ℝ)

def shellDerivativePolynomialEleven (t : ℝ) : ℝ :=
  (-14372499372:ℝ) +
  (-57489997488:ℝ)*t^1 +
  (-98285548812:ℝ)*t^2 +
  (-105692207808:ℝ)*t^3 +
  (-88263811020:ℝ)*t^4 +
  (-54554194992:ℝ)*t^5 +
  (-2551654380:ℝ)*t^6 +
  (69755516160:ℝ)*t^7 +
  (162048387732:ℝ)*t^8 +
  (274008031440:ℝ)*t^9 +
  (405658980276:ℝ)*t^10 +
  (737334089855:ℝ)*t^11 +
  (896662439024:ℝ)*t^12 +
  (972502575506:ℝ)*t^13 +
  (1053713047024:ℝ)*t^14 +
  (1109524262759:ℝ)*t^15 +
  (1109166631892:ℝ)*t^16 +
  (1063805114460:ℝ)*t^17 +
  (984604670500:ℝ)*t^18 +
  (868024634554:ℝ)*t^19 +
  (710524341164:ℝ)*t^20 +
  (512999120392:ℝ)*t^21 +
  (169285221028:ℝ)*t^22 +
  (186960850978:ℝ)*t^23 +
  (93601858812:ℝ)*t^24 +
  (-12472383396:ℝ)*t^25 +
  (-61977264272:ℝ)*t^26 +
  (-86033247773:ℝ)*t^27 +
  (-100389453956:ℝ)*t^28 +
  (-95930461198:ℝ)*t^29 +
  (-69617472716:ℝ)*t^30 +
  (-23564082509:ℝ)*t^31 +
  (41877977064:ℝ)*t^32 +
  (-33511981888:ℝ)*t^33 +
  (1732083056:ℝ)*t^34 +
  (6936525376:ℝ)*t^35 +
  (-32433808:ℝ)*t^36 +
  (-1308573376:ℝ)*t^37 +
  (-163582804:ℝ)*t^38 +
  (130848432:ℝ)*t^39 +
  (32712108:ℝ)*t^40

def shellMobiusPolynomialEleven (z : ℝ) : ℝ :=
  (-14372499372:ℝ) +
  (-632389972368:ℝ)*z^1 +
  (-13550944961004:ℝ)*z^2 +
  (-188440924996632:ℝ)*z^3 +
  (-1911997420964664:ℝ)*z^4 +
  (-15088589301726336:ℝ)*z^5 +
  (-96401077012843416:ℝ)*z^6 +
  (-512499509630043408:ℝ)*z^7 +
  (-2312523734338230732:ℝ)*z^8 +
  (-8989204776722049264:ℝ)*z^9 +
  (-30449936584789072428:ℝ)*z^10 +
  (-90699881110373126713:ℝ)*z^11 +
  (-239282258073924644865:ℝ)*z^12 +
  (-562350859251863225412:ℝ)*z^13 +
  (-1182799673665532694332:ℝ)*z^14 +
  (-2234735171049664388666:ℝ)*z^15 +
  (-3803699710815986396338:ℝ)*z^16 +
  (-5845165840542043950352:ℝ)*z^17 +
  (-8121929560625270042928:ℝ)*z^18 +
  (-10213683066491176472673:ℝ)*z^19 +
  (-11627354397821835135705:ℝ)*z^20 +
  (-11977807617829362953600:ℝ)*z^21 +
  (-11152297118505905585872:ℝ)*z^22 +
  (-9365650760792258960148:ℝ)*z^23 +
  (-7071061039396937415932:ℝ)*z^24 +
  (-4776250753325184209428:ℝ)*z^25 +
  (-2865342461686001792792:ℝ)*z^26 +
  (-1509569747458617225524:ℝ)*z^27 +
  (-685488453451814811700:ℝ)*z^28 +
  (-259064533080021826124:ℝ)*z^29 +
  (-75054637198430927004:ℝ)*z^30 +
  (-12075628126803528540:ℝ)*z^31 +
  (2604997669658112608:ℝ)*z^32 +
  (3098269038293497904:ℝ)*z^33 +
  (1482420096362540236:ℝ)*z^34 +
  (492470008655535108:ℝ)*z^35 +
  (122626447587064212:ℝ)*z^36 +
  (22835189789657388:ℝ)*z^37 +
  (3034547301147912:ℝ)*z^38 +
  (257854637166588:ℝ)*z^39 +
  (10524679068024:ℝ)*z^40

theorem shell_mobius_polynomial_identity {z : ℝ} (hz : 0 < z) :
    (1+z)^40*shellDerivativePolynomialEleven (z/(1+z)) = shellMobiusPolynomialEleven z := by
  have hne : 1+z ≠ 0 := by positivity
  unfold shellDerivativePolynomialEleven shellMobiusPolynomialEleven
  field_simp [hne]
  ring

def shellMobiusMonotoneEleven (z : ℝ) : ℝ :=
  (-14372499372:ℝ)/z^31 +
  (-632389972368:ℝ)/z^30 +
  (-13550944961004:ℝ)/z^29 +
  (-188440924996632:ℝ)/z^28 +
  (-1911997420964664:ℝ)/z^27 +
  (-15088589301726336:ℝ)/z^26 +
  (-96401077012843416:ℝ)/z^25 +
  (-512499509630043408:ℝ)/z^24 +
  (-2312523734338230732:ℝ)/z^23 +
  (-8989204776722049264:ℝ)/z^22 +
  (-30449936584789072428:ℝ)/z^21 +
  (-90699881110373126713:ℝ)/z^20 +
  (-239282258073924644865:ℝ)/z^19 +
  (-562350859251863225412:ℝ)/z^18 +
  (-1182799673665532694332:ℝ)/z^17 +
  (-2234735171049664388666:ℝ)/z^16 +
  (-3803699710815986396338:ℝ)/z^15 +
  (-5845165840542043950352:ℝ)/z^14 +
  (-8121929560625270042928:ℝ)/z^13 +
  (-10213683066491176472673:ℝ)/z^12 +
  (-11627354397821835135705:ℝ)/z^11 +
  (-11977807617829362953600:ℝ)/z^10 +
  (-11152297118505905585872:ℝ)/z^9 +
  (-9365650760792258960148:ℝ)/z^8 +
  (-7071061039396937415932:ℝ)/z^7 +
  (-4776250753325184209428:ℝ)/z^6 +
  (-2865342461686001792792:ℝ)/z^5 +
  (-1509569747458617225524:ℝ)/z^4 +
  (-685488453451814811700:ℝ)/z^3 +
  (-259064533080021826124:ℝ)/z^2 +
  (-75054637198430927004:ℝ)/z^1 +
  (-12075628126803528540:ℝ) +
  (2604997669658112608:ℝ)*z^1 +
  (3098269038293497904:ℝ)*z^2 +
  (1482420096362540236:ℝ)*z^3 +
  (492470008655535108:ℝ)*z^4 +
  (122626447587064212:ℝ)*z^5 +
  (22835189789657388:ℝ)*z^6 +
  (3034547301147912:ℝ)*z^7 +
  (257854637166588:ℝ)*z^8 +
  (10524679068024:ℝ)*z^9

theorem shell_mobius_monotone_eq {z : ℝ} (hz : 0 < z) :
    shellMobiusMonotoneEleven z = shellMobiusPolynomialEleven z/z^31 := by
  unfold shellMobiusMonotoneEleven shellMobiusPolynomialEleven
  field_simp [hz.ne']

theorem shell_mobius_strictMono : StrictMonoOn shellMobiusMonotoneEleven (Ioi 0) := by
  intro x hx y hy hxy
  change (0:ℝ) < x at hx
  change (0:ℝ) < y at hy
  have hPow (k : ℕ) : x^k ≤ y^k := pow_le_pow_left₀ hx.le hxy.le k
  have hInv (k : ℕ) : (1:ℝ)/y^k ≤ 1/x^k :=
    one_div_le_one_div_of_le (pow_pos hx _) (hPow _)
  unfold shellMobiusMonotoneEleven
  have hI0 : (-14372499372:ℝ)/x^31 ≤ (-14372499372:ℝ)/y^31 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 31) (by norm_num : (-14372499372:ℝ) ≤ 0)
  have hI1 : (-632389972368:ℝ)/x^30 ≤ (-632389972368:ℝ)/y^30 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 30) (by norm_num : (-632389972368:ℝ) ≤ 0)
  have hI2 : (-13550944961004:ℝ)/x^29 ≤ (-13550944961004:ℝ)/y^29 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 29) (by norm_num : (-13550944961004:ℝ) ≤ 0)
  have hI3 : (-188440924996632:ℝ)/x^28 ≤ (-188440924996632:ℝ)/y^28 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 28) (by norm_num : (-188440924996632:ℝ) ≤ 0)
  have hI4 : (-1911997420964664:ℝ)/x^27 ≤ (-1911997420964664:ℝ)/y^27 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 27) (by norm_num : (-1911997420964664:ℝ) ≤ 0)
  have hI5 : (-15088589301726336:ℝ)/x^26 ≤ (-15088589301726336:ℝ)/y^26 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 26) (by norm_num : (-15088589301726336:ℝ) ≤ 0)
  have hI6 : (-96401077012843416:ℝ)/x^25 ≤ (-96401077012843416:ℝ)/y^25 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 25) (by norm_num : (-96401077012843416:ℝ) ≤ 0)
  have hI7 : (-512499509630043408:ℝ)/x^24 ≤ (-512499509630043408:ℝ)/y^24 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 24) (by norm_num : (-512499509630043408:ℝ) ≤ 0)
  have hI8 : (-2312523734338230732:ℝ)/x^23 ≤ (-2312523734338230732:ℝ)/y^23 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 23) (by norm_num : (-2312523734338230732:ℝ) ≤ 0)
  have hI9 : (-8989204776722049264:ℝ)/x^22 ≤ (-8989204776722049264:ℝ)/y^22 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 22) (by norm_num : (-8989204776722049264:ℝ) ≤ 0)
  have hI10 : (-30449936584789072428:ℝ)/x^21 ≤ (-30449936584789072428:ℝ)/y^21 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 21) (by norm_num : (-30449936584789072428:ℝ) ≤ 0)
  have hI11 : (-90699881110373126713:ℝ)/x^20 ≤ (-90699881110373126713:ℝ)/y^20 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 20) (by norm_num : (-90699881110373126713:ℝ) ≤ 0)
  have hI12 : (-239282258073924644865:ℝ)/x^19 ≤ (-239282258073924644865:ℝ)/y^19 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 19) (by norm_num : (-239282258073924644865:ℝ) ≤ 0)
  have hI13 : (-562350859251863225412:ℝ)/x^18 ≤ (-562350859251863225412:ℝ)/y^18 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 18) (by norm_num : (-562350859251863225412:ℝ) ≤ 0)
  have hI14 : (-1182799673665532694332:ℝ)/x^17 ≤ (-1182799673665532694332:ℝ)/y^17 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 17) (by norm_num : (-1182799673665532694332:ℝ) ≤ 0)
  have hI15 : (-2234735171049664388666:ℝ)/x^16 ≤ (-2234735171049664388666:ℝ)/y^16 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 16) (by norm_num : (-2234735171049664388666:ℝ) ≤ 0)
  have hI16 : (-3803699710815986396338:ℝ)/x^15 ≤ (-3803699710815986396338:ℝ)/y^15 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 15) (by norm_num : (-3803699710815986396338:ℝ) ≤ 0)
  have hI17 : (-5845165840542043950352:ℝ)/x^14 ≤ (-5845165840542043950352:ℝ)/y^14 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 14) (by norm_num : (-5845165840542043950352:ℝ) ≤ 0)
  have hI18 : (-8121929560625270042928:ℝ)/x^13 ≤ (-8121929560625270042928:ℝ)/y^13 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 13) (by norm_num : (-8121929560625270042928:ℝ) ≤ 0)
  have hI19 : (-10213683066491176472673:ℝ)/x^12 ≤ (-10213683066491176472673:ℝ)/y^12 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 12) (by norm_num : (-10213683066491176472673:ℝ) ≤ 0)
  have hI20 : (-11627354397821835135705:ℝ)/x^11 ≤ (-11627354397821835135705:ℝ)/y^11 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 11) (by norm_num : (-11627354397821835135705:ℝ) ≤ 0)
  have hI21 : (-11977807617829362953600:ℝ)/x^10 ≤ (-11977807617829362953600:ℝ)/y^10 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 10) (by norm_num : (-11977807617829362953600:ℝ) ≤ 0)
  have hI22 : (-11152297118505905585872:ℝ)/x^9 ≤ (-11152297118505905585872:ℝ)/y^9 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 9) (by norm_num : (-11152297118505905585872:ℝ) ≤ 0)
  have hI23 : (-9365650760792258960148:ℝ)/x^8 ≤ (-9365650760792258960148:ℝ)/y^8 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 8) (by norm_num : (-9365650760792258960148:ℝ) ≤ 0)
  have hI24 : (-7071061039396937415932:ℝ)/x^7 ≤ (-7071061039396937415932:ℝ)/y^7 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 7) (by norm_num : (-7071061039396937415932:ℝ) ≤ 0)
  have hI25 : (-4776250753325184209428:ℝ)/x^6 ≤ (-4776250753325184209428:ℝ)/y^6 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 6) (by norm_num : (-4776250753325184209428:ℝ) ≤ 0)
  have hI26 : (-2865342461686001792792:ℝ)/x^5 ≤ (-2865342461686001792792:ℝ)/y^5 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 5) (by norm_num : (-2865342461686001792792:ℝ) ≤ 0)
  have hI27 : (-1509569747458617225524:ℝ)/x^4 ≤ (-1509569747458617225524:ℝ)/y^4 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 4) (by norm_num : (-1509569747458617225524:ℝ) ≤ 0)
  have hI28 : (-685488453451814811700:ℝ)/x^3 ≤ (-685488453451814811700:ℝ)/y^3 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 3) (by norm_num : (-685488453451814811700:ℝ) ≤ 0)
  have hI29 : (-259064533080021826124:ℝ)/x^2 ≤ (-259064533080021826124:ℝ)/y^2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 2) (by norm_num : (-259064533080021826124:ℝ) ≤ 0)
  have hI30 : (-75054637198430927004:ℝ)/x^1 ≤ (-75054637198430927004:ℝ)/y^1 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonpos_left (hInv 1) (by norm_num : (-75054637198430927004:ℝ) ≤ 0)
  linarith only [hxy,hI0,hI1,hI2,hI3,hI4,hI5,hI6,hI7,hI8,hI9,hI10,hI11,hI12,hI13,hI14,hI15,hI16,hI17,hI18,hI19,hI20,hI21,hI22,hI23,hI24,hI25,hI26,hI27,hI28,hI29,hI30,hPow 2,hPow 3,hPow 4,hPow 5,hPow 6,hPow 7,hPow 8,hPow 9]

theorem shell_derivative_polynomial_at_most_one_root
    {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hT : shellDerivativePolynomialEleven t = 0) (hU : shellDerivativePolynomialEleven u = 0) :
    t=u := by
  let z (t : ℝ) := t/(1-t)
  have hz (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < z s := div_pos hs.1 (sub_pos.mpr hs.2)
  have hback (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : z s/(1+z s) = s := by
    have hd : 1-s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hp : 1+z s ≠ 0 := by linarith [hz s hs]
    unfold z at hp ⊢
    field_simp [hd,hp]
    ring
  have hzero (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (hh : shellDerivativePolynomialEleven s=0) :
      shellMobiusMonotoneEleven (z s) = 0 := by
    have hi := shell_mobius_polynomial_identity (hz s hs)
    rw [hback s hs,hh,mul_zero] at hi
    rw [shell_mobius_monotone_eq (hz s hs),← hi,zero_div]
  have hzt : z t ∈ Ioi (0:ℝ) := hz t ht
  have hzu : z u ∈ Ioi (0:ℝ) := hz u hu
  have he := shell_mobius_strictMono.injOn hzt hzu ((hzero t ht hT).trans (hzero u hu hU).symm)
  rw [← hback t ht,← hback u hu,he]


theorem shell_derivative_polynomial_sign_certificate :
    shellDerivativePolynomialEleven (74308223/100000000) < 0 ∧
      0 < shellDerivativePolynomialEleven (74308224/100000000) := by
  norm_num [shellDerivativePolynomialEleven]

theorem shell_derivative_polynomial_unique_root_bracket :
    ∃ t : ℝ, t ∈ Ioo (74308223/100000000:ℝ) (74308224/100000000) ∧
      shellDerivativePolynomialEleven t = 0 ∧
      ∀ u : ℝ, u ∈ Ioo (0:ℝ) 1 → shellDerivativePolynomialEleven u = 0 → u = t := by
  let L : ℝ := 74308223/100000000
  let U : ℝ := 74308224/100000000
  have hLU : L ≤ U := by norm_num [L,U]
  have hsgn₁ : shellDerivativePolynomialEleven L < 0 := shell_derivative_polynomial_sign_certificate.1
  have hsgn₂ : 0 < shellDerivativePolynomialEleven U := shell_derivative_polynomial_sign_certificate.2
  have hc : Continuous shellDerivativePolynomialEleven := by unfold shellDerivativePolynomialEleven; fun_prop
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc hLU hc.continuousOn
    (show (0:ℝ) ∈ Icc (shellDerivativePolynomialEleven L) (shellDerivativePolynomialEleven U)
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


def meanNumeratorElevenDeriv (t : ℝ) : ℝ :=
  ((-121:ℝ)/6)*t^10 +
  (-11:ℝ)*t^12 +
  ((55:ℝ)/26)*t^14 +
  ((-22:ℝ)/39)*t^16 +
  ((55:ℝ)/442)*t^18 +
  ((-77:ℝ)/4199)*t^20 +
  ((19063:ℝ)/646)*t^22

theorem meanNumeratorEleven_hasDerivAt (t : ℝ) :
    HasDerivAt meanNumeratorEleven (meanNumeratorElevenDeriv t) t := by
  have h := hasDerivAt_id t
  have hd := ((((((((hasDerivAt_const t ((123904:ℝ)/96577)).add ((h.pow 11).const_mul ((-11:ℝ)/6))).add ((h.pow 13).const_mul ((-11:ℝ)/13))).add ((h.pow 15).const_mul ((11:ℝ)/78))).add ((h.pow 17).const_mul ((-22:ℝ)/663))).add ((h.pow 19).const_mul ((55:ℝ)/8398))).add ((h.pow 21).const_mul ((-11:ℝ)/12597))).add ((h.pow 23).const_mul ((19063:ℝ)/14858)))
  convert hd using 1 <;> try rfl
  unfold meanNumeratorElevenDeriv
  norm_num
  ring

def shellVarianceNumeratorElevenDeriv (t : ℝ) : ℝ :=
  (22/13)*(-13*t^12*(1-t^11)^3 - 33*t^10*(1-t^13)*(1-t^11)^2)
     -2*meanNumeratorEleven t*meanNumeratorElevenDeriv t

theorem shellVarianceNumeratorEleven_hasDerivAt (t : ℝ) :
    HasDerivAt shellVarianceNumeratorEleven (shellVarianceNumeratorElevenDeriv t) t := by
  have h := hasDerivAt_id t
  have h₁ := (hasDerivAt_const t (1:ℝ)).sub (h.pow 13)
  have h₂ := (hasDerivAt_const t (1:ℝ)).sub (h.pow 11)
  have hW := meanNumeratorEleven_hasDerivAt t
  have H := (((h₁.mul (h₂.pow 3)).const_mul (22/13)).sub (hW.pow 2))
  convert H using 1 <;> try rfl
  · funext x
    simp [shellVarianceNumeratorEleven,Pi.pow_apply,Pi.sub_apply]
    ring
  · unfold shellVarianceNumeratorElevenDeriv
    simp only [Pi.pow_apply,Pi.sub_apply]
    norm_num
    ring

theorem shell_derivative_factorisation (t : ℝ) :
    (1-t^11)*shellVarianceNumeratorElevenDeriv t+46*t^10*shellVarianceNumeratorEleven t =
      (1/7299482814)*t^10*(1-t)^4*shellDerivativePolynomialEleven t := by
  unfold shellVarianceNumeratorElevenDeriv shellVarianceNumeratorEleven meanNumeratorElevenDeriv
    meanNumeratorEleven shellDerivativePolynomialEleven
  ring

theorem shellVarianceScalarEleven_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt shellVarianceScalarEleven
      ((1-t^11)^(-57/11:ℝ)*((1/7299482814)*t^10*(1-t)^4*shellDerivativePolynomialEleven t)) t := by
  have ha : 0 < 1-t^11 := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (11:ℕ) ≠ 0)
    rw [one_pow] at hh
    linarith
  have hD : HasDerivAt (fun x : ℝ => 1-x^11) (-11*t^10) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 11) using 1 <;> try rfl
    norm_num
  have hPow := (Real.hasDerivAt_rpow_const (x:=1-t^11) (p:=(-46/11))
    (Or.inl ha.ne')).comp t hD
  have hfac : (1-t^11)^(-46/11:ℝ) = (1-t^11)^(-57/11:ℝ)*(1-t^11) := by
    rw [show (-46/11:ℝ)=(-57/11)+1 by norm_num,Real.rpow_add ha,Real.rpow_one]
  have hh := (shellVarianceNumeratorEleven_hasDerivAt t).mul hPow
  have he : (1-t^11)^(-57/11:ℝ)*((1/7299482814)*t^10*(1-t)^4*shellDerivativePolynomialEleven t) =
      shellVarianceNumeratorElevenDeriv t*(1-t^11)^(-46/11:ℝ)+
        shellVarianceNumeratorEleven t*((-46/11)*(1-t^11)^((-46/11:ℝ)-1)*(-11*t^10)) := by
    rw [hfac,show (-46/11:ℝ)-1=-57/11 by norm_num,← shell_derivative_factorisation]
    ring
  rw [he]
  exact hh

theorem shellVarianceScalarEleven_deriv_eq_zero_iff {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    deriv shellVarianceScalarEleven t = 0 ↔ shellDerivativePolynomialEleven t = 0 := by
  have ha : 0 < 1-t^11 := by
    have hh := pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (11:ℕ) ≠ 0)
    rw [one_pow] at hh
    linarith
  rw [(shellVarianceScalarEleven_hasDerivAt ht).deriv]
  have h₁ : 0 < (1-t^11)^(-57/11:ℝ) := Real.rpow_pos_of_pos ha _
  have h₂ : 0 < t^10 := pow_pos ht.1 _
  have h₃ : 0 < (1-t)^4 := pow_pos (sub_pos.mpr ht.2) _
  simp only [mul_eq_zero, h₁.ne', h₂.ne',h₃.ne',false_or,
    show (1/7299482814:ℝ) ≠ 0 by norm_num]

#print axioms shell_derivative_polynomial_unique_root_bracket
#print axioms shellVarianceScalarEleven_deriv_eq_zero_iff
end VarianceDEleven
