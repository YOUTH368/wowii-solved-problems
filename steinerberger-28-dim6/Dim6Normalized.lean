import Dim6RadialMean
import Dim6HornerAssembly
import Dim6HighCutoff
import Dim6FApprox
import Dim7Normalized
import D6HornerCutoff

open Set Filter Metric MeasureTheory intervalIntegral
open scoped Interval ENNReal Topology
noncomputable section
namespace VarianceDSix
open VarianceCut VarianceDGeFive DistanceVariancePolar DistanceVarianceSet

def ratioSix (u : ℝ) : ℝ := u^((6:ℝ)⁻¹)/(u+1)^((6:ℝ)⁻¹)
def shellParameterSix (t : ℝ) : ℝ := t^6/(1-t^6)
def geometricVarianceSix (t : ℝ) : ℝ :=
  pairDistanceVariance (volumeShellMeasure Space (shellParameterSix t) (shellParameterSix t+1))

theorem ratioSix_pow {u : ℝ} (hu : 0 ≤ u) : (ratioSix u)^6=u/(u+1) := by
  have h1 : (u^((6:ℝ)⁻¹))^6=u := Real.rpow_inv_natCast_pow hu (by decide)
  have h2 : ((u+1)^((6:ℝ)⁻¹))^6=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  rw [ratioSix,div_pow,h1,h2]

theorem ratioSix_range {u : ℝ} (hu : 0 ≤ u) : ratioSix u ∈ Ico (0:ℝ) 1 := by
  unfold ratioSix
  have hr := Real.rpow_pos_of_pos (show 0 < u+1 by positivity) ((6:ℝ)⁻¹)
  exact ⟨div_nonneg (Real.rpow_nonneg hu _) hr.le,
    (div_lt_one hr).mpr (Real.rpow_lt_rpow hu (by linarith) (by norm_num))⟩

theorem ratioSix_strict {u : ℝ} (hu : 0 < u) : ratioSix u ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos (by positivity) _),
    (ratioSix_range hu.le).2⟩

theorem shellParameterSix_inverse {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ shellParameterSix t ∧ ratioSix (shellParameterSix t)=t := by
  have hq : 0 < 1-t^6 := by
    have h : t^6 < (1:ℝ)^6 := pow_lt_pow_left₀ ht.2 ht.1 (by decide)
    simpa only [one_pow,sub_pos] using h
  have hu : 0 ≤ shellParameterSix t := div_nonneg (pow_nonneg ht.1 _) hq.le
  refine ⟨hu,?_⟩
  apply (pow_left_inj₀ (ratioSix_range hu).1 ht.1 (by decide : (6:ℕ)≠0)).mp
  rw [ratioSix_pow hu]
  unfold shellParameterSix
  field_simp [hq.ne']
  ring

theorem shellParameterSix_inverse_left {u : ℝ} (hu : 0 ≤ u) :
    shellParameterSix (ratioSix u) = u := by
  unfold shellParameterSix
  rw [ratioSix_pow hu]
  have h₀ : 0 < u+1 := by positivity
  have h : 1-u/(u+1)=1/(u+1) := by field_simp [h₀.ne']; ring
  rw [h]
  field_simp [h₀.ne']

theorem varianceSix_analytic {u : ℝ} (hu : 0 < u) :
    pairDistanceVariance (volumeShellMeasure Space u (u+1)) =
      varianceNumeratorUser seriesW (ratioSix u) * (1-(ratioSix u)^6)^(-13/3:ℝ) := by
  let μ := volumeShellMeasure Space u (u+1)
  let R := (u+1)^((6:ℝ)⁻¹)
  let a := u^((6:ℝ)⁻¹)
  let t := ratioSix u
  let Q := 1-t^6
  have ht : t ∈ Ioo (0:ℝ) 1 := ratioSix_strict hu
  have htR : t=a/R := rfl
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hQ : 0 < Q := by
    unfold Q
    apply sub_pos.mpr
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (6:ℕ) ≠ 0)
  have hR6 : R^6=u+1 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hQinv : Q*(u+1)=1 := by
    unfold Q t
    rw [ratioSix_pow hu.le]
    field_simp
    ring
  have hRQ : R^6=Q⁻¹ := by
    rw [hR6,← one_div]
    exact (eq_div_iff hQ.ne').mpr (by linarith only [hQinv])
  have heMean : innerSpaceMean μ μ=R*seriesW t/(Q^2) := by
    have h := shell_mean_six_series hu
    change innerSpaceMean μ μ=R^13*seriesW t at h
    rw [h,show R^13=R*(R^6)^2 by ring,hRQ,inv_pow]
    ring
  have hQ₂ : R^8-a^8=R^2*(1-t^8)/Q := by
    have H : R^8-a^8=R^2*R^6*(1-t^8) := by
      rw [htR]
      field_simp [hR.ne']
    rw [H,hRQ]
    ring
  have hRq : R^2=Q^(-(1/3):ℝ) := by
    have H : u+1=Q⁻¹ := hR6.symm.trans hRQ
    unfold R
    rw [H,← Real.rpow_mul_natCast (inv_nonneg.mpr hQ.le),Real.inv_rpow hQ.le,← Real.rpow_neg hQ.le]
    congr 1
    norm_num
  have hfour : Q^(-4:ℝ)=(Q^(4:ℕ))⁻¹ := by
    rw [Real.rpow_neg hQ.le,show Q^(4:ℝ)=Q^(4:ℕ) from Real.rpow_natCast Q 4]
  have hpow : Q^(-13/3:ℝ)=Q^(-(1/3):ℝ)/(Q^4) := by
    rw [show (-13/3:ℝ)=-(1/3)+(-4) by norm_num,Real.rpow_add hQ,hfour]
    exact (div_eq_mul_inv _ _).symm
  have h8 (x : ℝ) (hx : 0 ≤ x) : x^(4/3:ℝ)=(x^((6:ℝ)⁻¹))^8 := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    norm_num
  have hSecond := sixSecond_formula hu.le
  rw [h8 _ (by positivity),h8 _ hu.le] at hSecond
  change (∫ x : Space, ‖x‖^2 ∂μ)=3/4*(R^8-a^8) at hSecond
  have hLaw := volumeShellMeasure_one_centered Space hu.le
  rw [← hLaw.objective_eq]
  change 2*(∫ x : Space, ‖x‖^2 ∂μ)-(innerSpaceMean μ μ)^2 =
    varianceNumeratorUser seriesW t * Q^(-13/3:ℝ)
  rw [hSecond,hQ₂,heMean,div_pow,mul_pow,hRq,hpow]
  unfold varianceNumeratorUser
  change _ = ((3/2)*(1-t^8)*Q^3-(seriesW t)^2)*(Q^(-(1/3):ℝ)/Q^4)
  field_simp [hQ.ne']
  ring

theorem geometricVarianceSix_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    geometricVarianceSix t = varianceNumeratorUser seriesW t*(1-t^6)^(-13/3:ℝ) := by
  have h := shellParameterSix_inverse ⟨ht.1.le,ht.2⟩
  have hu : 0 < shellParameterSix t := by
    apply lt_of_le_of_ne h.1
    intro h0
    have ht' : t=0 := by simpa [← h0,ratioSix,Real.zero_rpow] using h.2.symm
    linarith [ht.1]
  exact (varianceSix_analytic hu).trans (by rw [h.2])

theorem geometricVarianceSix_station {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hmin : ∀ s ∈ Ico (0:ℝ) 1, geometricVarianceSix t ≤ geometricVarianceSix s) :
    stationF seriesW seriesJ t = 0 := by
  have hLocal : IsLocalMin geometricVarianceSix t :=
    (show IsMinOn geometricVarianceSix (Ioo (0:ℝ) 1) t from fun s hs => hmin s ⟨hs.1.le,hs.2⟩).isLocalMin
      (isOpen_Ioo.mem_nhds ht)
  have hz := hLocal.deriv_eq_zero
  let Q := 1-t^6
  have hQ : 0 < Q := by
    unfold Q
    apply sub_pos.mpr
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (6:ℕ) ≠ 0)
  have he : HasDerivAt (fun x : ℝ => 1-x^6) (-6*t^5) t := by
    convert HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) ((hasDerivAt_id t).pow 6) using 1 <;> first | rfl | norm_num
  have hp := (Real.hasDerivAt_rpow_const (x:=Q) (p:=(-13/3:ℝ)) (Or.inl hQ.ne')).comp t he
  have hh := (varianceNumeratorUser_deriv seriesW seriesJ (seriesW_deriv ht)).mul hp
  have hD : HasDerivAt (fun x : ℝ => varianceNumeratorUser seriesW x*(1-x^6)^(-13/3:ℝ))
      (t^5*Q^(-16/3:ℝ)*stationF seriesW seriesJ t) t := by
    convert hh using 1 <;> try rfl
    simp only [Function.comp_apply]
    change _ =
      (t^5*((3/2)*(-8*t^2*(1-t^6)^3-18*(1-t^8)*(1-t^6)^2)-2*seriesW t*seriesJ t))*Q^(-13/3:ℝ)+
        varianceNumeratorUser seriesW t*((-13/3:ℝ)*Q^((-13/3:ℝ)-1)*(-6*t^5))
    have hpow' : Q^(-13/3:ℝ)=Q^(-16/3:ℝ)*Q := by
      calc
        Q^(-13/3:ℝ)=Q^((-16/3:ℝ)+1) := by congr 1; norm_num
        _ = _ := by rw [Real.rpow_add hQ,Real.rpow_one]
    rw [show (-13/3:ℝ)-1=(-16/3) by norm_num,hpow']
    unfold stationF stationBase varianceNumeratorUser Q
    ring
  have heq : geometricVarianceSix =ᶠ[𝓝 t]
      (fun x : ℝ => varianceNumeratorUser seriesW x*(1-x^6)^(-13/3:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using geometricVarianceSix_eq hx
  rw [heq.deriv_eq,hD.deriv] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_pos ht.1 _).ne' (Real.rpow_pos_of_pos hQ _).ne')

theorem geometricVarianceSix_nonneg {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ geometricVarianceSix t := by
  let u := shellParameterSix t
  let μ := volumeShellMeasure Space u (u+1)
  have hμ := volumeShellMeasure_one_centered Space (shellParameterSix_inverse ht).1
  let _ := hμ.probability
  exact pairVariance_nonneg μ ((second_iff_pair_second μ).mp hμ.h₂)

theorem geometricVarianceSix_zero :
    geometricVarianceSix 0 = 3/2-(131072/(35035*Real.pi))^2 := by
  unfold geometricVarianceSix
  rw [show shellParameterSix 0=0 by norm_num [shellParameterSix],zero_add]
  exact sixShell_pairVariance_zero

theorem geometricVarianceSix_cut {t : ℝ} (ht : t ∈ Ico (3/4:ℝ) 1) :
    Stein28Even.sixCutNum^3 ≤ (geometricVarianceSix t)^3*Stein28Even.sixCutDen := by
  obtain ⟨hu,e⟩ := shellParameterSix_inverse ⟨(by norm_num : (0:ℝ)≤3/4).trans ht.1,ht.2⟩
  have hRat : (3/4:ℝ) ≤ ratioSix (shellParameterSix t) := by rw [e]; exact ht.1
  exact six_shell_high_ratio_cutoff hu (by simpa only [ratioSix,one_div] using hRat)

#print axioms geometricVarianceSix_eq
#print axioms geometricVarianceSix_station
#print axioms geometricVarianceSix_cut
end VarianceDSix

namespace VarianceDSix
open VarianceCut VarianceDGeFive DistanceVariancePolar
open scoped ENNReal

theorem centered_minimizers_six_same_ratio
    (hcont : ContinuousOn (stationF seriesW seriesJ) (Icc (43/100:ℝ) (47/100)))
    (hF : ∀ t ∈ Icc (0:ℝ) (3/4),
      |stationF seriesW seriesJ t-Stein28Even.hornerEval Stein28Even.sixF t|≤1/1000)
    (hF' : ∀ t ∈ Ioo (43/100:ℝ) (47/100),
      |deriv (stationF seriesW seriesJ) t-
        Stein28Even.hornerEval (Stein28Even.derivCoeffs Stein28Even.sixF) t|≤1/1000)
    {μ ν : Measure Space}
    (hμ : CenteredCappedLaw (unitCap Space) μ)
    (hν : CenteredCappedLaw (unitCap Space) ν)
    (hmin : ∀ ξ : Measure Space, CenteredCappedLaw (unitCap Space) ξ →
      pairDistanceVariance μ ≤ pairDistanceVariance ξ)
    (hmin' : ∀ ξ : Measure Space, CenteredCappedLaw (unitCap Space) ξ →
      pairDistanceVariance ν ≤ pairDistanceVariance ξ) :
    μ = ν := by
  have hd : 5 ≤ Module.finrank ℝ Space := by rw [finrank_space]; decide
  obtain ⟨u,hu,he⟩ := VarianceDSeven.centered_normalized_shell_exists Space hμ hmin hd
  obtain ⟨v,hv,hf⟩ := VarianceDSeven.centered_normalized_shell_exists Space hν hmin' hd
  have compare (μ : Measure Space) (m : ∀ ξ : Measure Space, CenteredCappedLaw (unitCap Space) ξ →
      pairDistanceVariance μ ≤ pairDistanceVariance ξ) {u : ℝ} (hu : 0 ≤ u)
      (he : μ=volumeShellMeasure Space u (u+1)) :
      ∀ s ∈ Ico (0:ℝ) 1, geometricVarianceSix (ratioSix u) ≤ geometricVarianceSix s := by
    intro s hs
    unfold geometricVarianceSix
    rw [shellParameterSix_inverse_left hu,← he]
    exact m _ (volumeShellMeasure_one_centered Space (shellParameterSix_inverse hs).1)
  have hr := Stein28Even.six_candidate_unique geometricVarianceSix (stationF seriesW seriesJ)
    geometricVarianceSix_zero.le (fun _ h => geometricVarianceSix_cut h) (fun _ h => geometricVarianceSix_nonneg h)
    (fun t ht hmin => geometricVarianceSix_station ⟨ht.1,ht.2.trans (by norm_num)⟩ hmin)
    hcont hF hF' (ratioSix_strict hu) (ratioSix_strict hv)
    (compare μ hmin hu.le he) (compare ν hmin' hv.le hf)
  have huv : u=v := by
    rw [← shellParameterSix_inverse_left hu.le,← shellParameterSix_inverse_left hv.le,hr]
  rw [he,hf,huv]

theorem unique_centered_normalized_minimizer_six
    (hcont : ContinuousOn (stationF seriesW seriesJ) (Icc (43/100:ℝ) (47/100)))
    (hF : ∀ t ∈ Icc (0:ℝ) (3/4),
      |stationF seriesW seriesJ t-Stein28Even.hornerEval Stein28Even.sixF t|≤1/1000)
    (hF' : ∀ t ∈ Ioo (43/100:ℝ) (47/100),
      |deriv (stationF seriesW seriesJ) t-
        Stein28Even.hornerEval (Stein28Even.derivCoeffs Stein28Even.sixF) t|≤1/1000) :
    ∃! μ : Measure Space, CenteredCappedLaw (unitCap Space) μ ∧
      ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨μ,hμ,hmin⟩ := exists_centered_capped_minimizer
    (show 0 < Module.finrank ℝ Space by rw [finrank_space]; decide)
    (unitCap_lt_top (Space:=Space)) (unitCap_ne_zero (Space:=Space))
  refine ⟨μ,⟨hμ,hmin⟩,?_⟩
  intro ν hν
  exact centered_minimizers_six_same_ratio hcont hF hF' hν.1 hμ hν.2 hmin

#print axioms unique_centered_normalized_minimizer_six
end VarianceDSix


namespace VarianceDSix
open VarianceCut VarianceDGeFive DistanceVariancePolar

theorem unique_centered_normalized_minimizer_six_exact :
    ∃! μ : Measure Space, CenteredCappedLaw (unitCap Space) μ ∧
      ∀ ν : Measure Space, CenteredCappedLaw (unitCap Space) ν →
        pairDistanceVariance μ ≤ pairDistanceVariance ν :=
  unique_centered_normalized_minimizer_six six_series_continuous_station
    (fun _ ht => six_series_horner_approx ht) (fun _ ht => six_series_horner_deriv_approx ht)

#print axioms unique_centered_normalized_minimizer_six_exact
end VarianceDSix
