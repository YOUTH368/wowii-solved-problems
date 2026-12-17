import Dim8RadialMean
import Dim8HornerAssembly
import Dim8HighCutoff
import Dim8FApprox
import Dim7Normalized
import Dim8RatioRoot

open Set Filter Metric MeasureTheory intervalIntegral
open scoped Interval ENNReal Topology
noncomputable section
namespace VarianceDEight
open VarianceCut VarianceDGeFive DistanceVariancePolar DistanceVarianceSet

def ratioEight (u : ℝ) : ℝ := u^((8:ℝ)⁻¹)/(u+1)^((8:ℝ)⁻¹)
def shellParameterEight (t : ℝ) : ℝ := t^8/(1-t^8)
def geometricVarianceEight (t : ℝ) : ℝ :=
  pairDistanceVariance (volumeShellMeasure Space (shellParameterEight t) (shellParameterEight t+1))

theorem ratioEight_pow {u : ℝ} (hu : 0 ≤ u) : (ratioEight u)^8=u/(u+1) := by
  have h1 : (u^((8:ℝ)⁻¹))^8=u := Real.rpow_inv_natCast_pow hu (by decide)
  have h2 : ((u+1)^((8:ℝ)⁻¹))^8=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  rw [ratioEight,div_pow,h1,h2]

theorem ratioEight_range {u : ℝ} (hu : 0 ≤ u) : ratioEight u ∈ Ico (0:ℝ) 1 := by
  unfold ratioEight
  have hr := Real.rpow_pos_of_pos (show 0 < u+1 by positivity) ((8:ℝ)⁻¹)
  exact ⟨div_nonneg (Real.rpow_nonneg hu _) hr.le,
    (div_lt_one hr).mpr (Real.rpow_lt_rpow hu (by linarith) (by norm_num))⟩

theorem ratioEight_strict {u : ℝ} (hu : 0 < u) : ratioEight u ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos (by positivity) _),
    (ratioEight_range hu.le).2⟩

theorem shellParameterEight_inverse {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ shellParameterEight t ∧ ratioEight (shellParameterEight t)=t := by
  have hq : 0 < 1-t^8 := by
    have h : t^8 < (1:ℝ)^8 := pow_lt_pow_left₀ ht.2 ht.1 (by decide)
    simpa only [one_pow,sub_pos] using h
  have hu : 0 ≤ shellParameterEight t := div_nonneg (pow_nonneg ht.1 _) hq.le
  refine ⟨hu,?_⟩
  apply (pow_left_inj₀ (ratioEight_range hu).1 ht.1 (by decide : (8:ℕ)≠0)).mp
  rw [ratioEight_pow hu]
  unfold shellParameterEight
  field_simp [hq.ne']
  ring

theorem shellParameterEight_inverse_left {u : ℝ} (hu : 0 ≤ u) :
    shellParameterEight (ratioEight u) = u := by
  unfold shellParameterEight
  rw [ratioEight_pow hu]
  have h₀ : 0 < u+1 := by positivity
  have h : 1-u/(u+1)=1/(u+1) := by field_simp [h₀.ne']; ring
  rw [h]
  field_simp [h₀.ne']

theorem varianceEight_analytic {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure Space u (u+1)) =
      varianceNumeratorUser seriesW (ratioEight u) * (1-(ratioEight u)^8)^(-17/4:ℝ) := by
  let μ := volumeShellMeasure Space u (u+1)
  let R := (u+1)^((8:ℝ)⁻¹)
  let a := u^((8:ℝ)⁻¹)
  let t := ratioEight u
  let Q := 1-t^8
  have ht : t ∈ Ioo (0:ℝ) 1 := ratioEight_strict hu
  have htR : t=a/R := rfl
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hQ : 0 < Q := by
    unfold Q
    apply sub_pos.mpr
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (8:ℕ) ≠ 0)
  have hR6 : R^8=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hQinv : Q*(u+1)=1 := by
    unfold Q t
    rw [ratioEight_pow hu.le]
    field_simp
    ring
  have hRQ : R^8=Q⁻¹ := by
    rw [hR6,← one_div]
    exact (eq_div_iff hQ.ne').mpr (by linarith only [hQinv])
  have heMean : innerSpaceMean μ μ=R*seriesW t/(Q^2) := by
    have h := shell_mean_eight_series hu
    change innerSpaceMean μ μ=R^17*seriesW t at h
    rw [h,show R^17=R*(R^8)^2 by ring,hRQ,inv_pow]
    ring
  have hQ₂ : R^10-a^10=R^2*(1-t^10)/Q := by
    have H : R^10-a^10=R^2*R^8*(1-t^10) := by
      rw [htR]
      field_simp [hR.ne']
    rw [H,hRQ]
    ring
  have hRq : R^2=Q^(-(1/4):ℝ) := by
    have H : u+1=Q⁻¹ := hR6.symm.trans hRQ
    unfold R
    rw [H,← Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le),Real.inv_rpow hQ.le,← Real.rpow_neg hQ.le]
    congr 1
    norm_num
  have hfour : Q^(-4:ℝ)=(Q^(4:ℕ))⁻¹ := by
    rw [Real.rpow_neg hQ.le,show Q^(4:ℝ)=Q^(4:ℕ) from Real.rpow_natCast Q 4]
  have hpow : Q^(-17/4:ℝ)=Q^(-(1/4):ℝ)/(Q^4) := by
    rw [show (-17/4:ℝ)=-(1/4)+(-4) by norm_num,Real.rpow_add hQ,hfour]
    exact (div_eq_mul_inv _ _).symm
  have h8 (x : ℝ) (hx : 0 ≤ x) : x^(5/4:ℝ)=(x^((8:ℝ)⁻¹))^10 := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    norm_num
  have hSecond := eightSecond_formula hu.le
  rw [h8 _ (by positivity),h8 _ hu.le] at hSecond
  change (∫ x : Space, ‖x‖^2 ∂μ)=4/5*(R^10-a^10) at hSecond
  have hLaw := volumeShellMeasure_one_centered Space hu.le
  rw [← hLaw.objective_eq]
  change 2*(∫ x : Space, ‖x‖^2 ∂μ)-(innerSpaceMean μ μ)^2 =
    varianceNumeratorUser seriesW t * Q^(-17/4:ℝ)
  rw [hSecond,hQ₂,heMean,div_pow,mul_pow,hRq,hpow]
  unfold varianceNumeratorUser
  change _ = ((8/5)*(1-t^10)*Q^3-(seriesW t)^2)*(Q^(-(1/4):ℝ)/Q^4)
  field_simp [hQ.ne']
  ring

theorem geometricVarianceEight_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    geometricVarianceEight t = varianceNumeratorUser seriesW t*(1-t^8)^(-17/4:ℝ) := by
  have h := shellParameterEight_inverse ⟨ht.1.le,ht.2⟩
  have hu : 0 < shellParameterEight t := by
    apply lt_of_le_of_ne h.1
    intro h0
    have ht' : t=0 := by simpa [← h0,ratioEight,Real.zero_rpow] using h.2.symm
    linarith [ht.1]
  exact (varianceEight_analytic hu).trans (by rw [h.2])

theorem geometricVarianceEight_station {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hmin : ∀ s ∈ Ico (0:ℝ) 1, geometricVarianceEight t ≤ geometricVarianceEight s) :
    stationF seriesW seriesJ t = 0 := by
  have hLocal : IsLocalMin geometricVarianceEight t :=
    (show IsMinOn geometricVarianceEight (Ioo (0:ℝ) 1) t from fun s hs => hmin s ⟨hs.1.le,hs.2⟩).isLocalMin
      (isOpen_Ioo.mem_nhds ht)
  have hz := hLocal.deriv_eq_zero
  let Q := 1-t^8
  have hQ : 0 < Q := by
    unfold Q
    apply sub_pos.mpr
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (8:ℕ) ≠ 0)
  have he : HasDerivAt (fun x : ℝ => 1-x^8) (-8*t^7) t := by
    convert HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) ((hasDerivAt_id t).pow 8) using 1 <;> first | rfl | norm_num
  have hp := (Real.hasDerivAt_rpow_const (x:=Q) (p:=(-17/4:ℝ)) (Or.inl hQ.ne')).comp t he
  have hh := (varianceNumeratorUser_deriv seriesW seriesJ (seriesW_deriv ht)).mul hp
  have hD : HasDerivAt (fun x : ℝ => varianceNumeratorUser seriesW x*(1-x^8)^(-17/4:ℝ))
      (t^7*Q^(-21/4:ℝ)*stationF seriesW seriesJ t) t := by
    convert hh using 1 <;> try rfl
    simp only [Function.comp_apply]
    change _ =
      (t^7*((8/5)*(-10*t^2*(1-t^8)^3-24*(1-t^10)*(1-t^8)^2)-2*seriesW t*seriesJ t))*Q^(-17/4:ℝ)+
        varianceNumeratorUser seriesW t*((-17/4:ℝ)*Q^((-17/4:ℝ)-1)*(-8*t^7))
    have hpow' : Q^(-17/4:ℝ)=Q^(-21/4:ℝ)*Q := by
      calc
        Q^(-17/4:ℝ)=Q^((-21/4:ℝ)+1) := by congr 1; norm_num
        _ = _ := by rw [Real.rpow_add hQ,Real.rpow_one]
    rw [show (-17/4:ℝ)-1=(-21/4) by norm_num,hpow']
    unfold stationF stationBase varianceNumeratorUser Q
    ring
  have heq : geometricVarianceEight =ᶠ[𝓝 t]
      (fun x : ℝ => varianceNumeratorUser seriesW x*(1-x^8)^(-17/4:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using geometricVarianceEight_eq hx
  rw [heq.deriv_eq,hD.deriv] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_pos ht.1 _).ne' (Real.rpow_pos_of_pos hQ _).ne')

theorem geometricVarianceEight_nonneg {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ geometricVarianceEight t := by
  let u := shellParameterEight t
  let μ := volumeShellMeasure Space u (u+1)
  have hμ := volumeShellMeasure_one_centered Space (shellParameterEight_inverse ht).1
  let _ := hμ.probability
  exact pairVariance_nonneg μ ((second_iff_pair_second μ).mp hμ.h₂)

theorem geometricVarianceEight_zero :
    geometricVarianceEight 0 = 8/5-(134217728/(34459425*Real.pi))^2 := by
  unfold geometricVarianceEight
  rw [show shellParameterEight 0=0 by norm_num [shellParameterEight],zero_add]
  exact eightShell_pairVariance_zero

open Stein28Even

theorem geometricVarianceEight_ball_lt : geometricVarianceEight 0 < 63/1000 := by
  have hp : Real.pi < (314160/100000:ℝ) := by
    have h := Real.pi_lt_d6
    linarith
  have hm : (134217728:ℝ)/(34459425*(314160/100000)) ≤ 134217728/(34459425*Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hp.le (by norm_num))
  have hm2 := pow_le_pow_left₀ (by norm_num :
    0 ≤ (134217728:ℝ)/(34459425*(314160/100000))) hm 2
  have hb : (8/5:ℝ)-(134217728/(34459425*(314160/100000)))^2 < 63/1000 := by norm_num
  rw [geometricVarianceEight_zero]
  linarith only [hm2,hb]

theorem geometricVarianceEight_high_lt {t : ℝ} (ht : t ∈ Ico (17/20:ℝ) 1) :
    (66/1000:ℝ) < geometricVarianceEight t := by
  let s : ℝ := 17/20
  let A : ℝ := 2-(65536/(15015*(314159/100000)))^2
  let C : ℝ := 65536/(15015*Real.pi)
  let B : ℝ := 2-C^2
  let L : ℝ := (4/5)*(1-s^10)
  let D : ℝ := (1-s^8)^5
  have hp : (314159/100000:ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d6
    linarith
  have hC : C ≤ 65536/(15015*(314159/100000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hB : A ≤ B := sub_le_sub_left (pow_le_pow_left₀ (by dsimp [C]; positivity) hC 2) _
  have hA : 0 ≤ A := by norm_num [A]
  have hL : 0 ≤ L := by norm_num [L,s]
  have hD : 0 ≤ D := by norm_num [D,s]
  have hR : (66/1000:ℝ)^4*D < (A*L)^4 := by
    have hh := (Rat.cast_lt (K:=ℝ)).2 eight_cutoff_rational.2.2
    push_cast at hh
    simpa only [D,A,L,s,mul_assoc] using hh
  obtain ⟨hu,eh⟩ := shellParameterEight_inverse ⟨(by norm_num : (0:ℝ)≤17/20).trans ht.1,ht.2⟩
  have hr : s ≤ ratioEight (shellParameterEight t) := by rw [eh]; exact ht.1
  have hgeom := eight_shell_high_ratio_cutoff hu (by simpa only [ratioEight,one_div,s] using hr)
  change ((1-C^2/2)*(8/5)*(1-s^10))^4 ≤ (geometricVarianceEight t)^4*D at hgeom
  have hh : (1-C^2/2)*(8/5)*(1-s^10) = B*L := by unfold B L; ring
  rw [hh] at hgeom
  have hAl : 0 ≤ A*L := mul_nonneg hA hL
  have hb := pow_le_pow_left₀ hAl (mul_le_mul_of_nonneg_right hB hL) 4
  by_contra hn
  have hn' := pow_le_pow_left₀
    (geometricVarianceEight_nonneg ⟨(by norm_num : (0:ℝ)≤17/20).trans ht.1,ht.2⟩)
    (le_of_not_gt hn) 4
  exact (lt_irrefl _) (hR.trans_le (hb.trans (hgeom.trans (mul_le_mul_of_nonneg_right hn' hD))))

def shellVarianceScalarEight (t : ℝ) : ℝ :=
  varianceNumeratorUser seriesW t * (1-t^8)^(-17/4:ℝ)

theorem eight_centered_minimizer_optimal_ratio {μ : Measure Space}
    (hμ : CenteredCappedLaw (unitCap Space) μ)
    (hmin : ∀ ξ : Measure Space, CenteredCappedLaw (unitCap Space) ξ →
      pairDistanceVariance μ ≤ pairDistanceVariance ξ) :
    ∃ u > 0, μ = volumeShellMeasure Space u (u+1) ∧ ratioEight u = optimalRatioEight ∧
      pairDistanceVariance μ = shellVarianceScalarEight optimalRatioEight := by
  have hd : 5 ≤ Module.finrank ℝ Space := by rw [finrank_space]; decide
  obtain ⟨u,hu,hShell⟩ := VarianceDSeven.centered_normalized_shell_exists Space hμ hmin hd
  let t := ratioEight u
  have ht : t ∈ Ioo (0:ℝ) 1 := ratioEight_strict hu
  have hmin' : ∀ s ∈ Ico (0:ℝ) 1, geometricVarianceEight t ≤ geometricVarianceEight s := by
    intro s hs
    unfold geometricVarianceEight t
    rw [shellParameterEight_inverse_left hu.le,← hShell]
    exact hmin _ (volumeShellMeasure_one_centered Space (shellParameterEight_inverse hs).1)
  have hlt : t < 17/20 := by
    by_contra hn
    have hl := geometricVarianceEight_high_lt ⟨le_of_not_gt hn,ht.2⟩
    have hu := (hmin' 0 (by norm_num)).trans_lt geometricVarianceEight_ball_lt
    linarith only [hl,hu]
  have hs := geometricVarianceEight_station ht hmin'
  have hr := (Classical.choose_spec eight_station_root).2 t ⟨⟨ht.1.le,hlt.le⟩,hs⟩
  change ratioEight u = optimalRatioEight at hr
  refine ⟨u,hu,hShell,hr,?_⟩
  rw [hShell,varianceEight_analytic hu,hr]
  rfl

theorem unique_centered_normalized_minimizer_eight :
    ∃! μ : Measure Space, CenteredCappedLaw (unitCap Space) μ ∧
      ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨μ,hμ,hmin⟩ := exists_centered_capped_minimizer
    (show 0 < Module.finrank ℝ Space by rw [finrank_space]; decide)
    (unitCap_lt_top (Space:=Space)) (unitCap_ne_zero (Space:=Space))
  refine ⟨μ,⟨hμ,hmin⟩,?_⟩
  intro ν hν
  obtain ⟨u,hu,hU,ur,_⟩ := eight_centered_minimizer_optimal_ratio hμ hmin
  obtain ⟨v,hv,hV,vr,_⟩ := eight_centered_minimizer_optimal_ratio hν.1 hν.2
  have he : u=v := by
    rw [← shellParameterEight_inverse_left hu.le,← shellParameterEight_inverse_left hv.le,ur,vr]
  rw [hU,hV,he]

#print axioms varianceEight_analytic
#print axioms geometricVarianceEight_station
#print axioms geometricVarianceEight_high_lt
#print axioms eight_centered_minimizer_optimal_ratio
#print axioms unique_centered_normalized_minimizer_eight
end VarianceDEight
