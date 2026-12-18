import MiddleEvenRadial
import MiddleOddGeometric
import EvenMiddleWrappers

namespace VarianceShellSeries
open Set Filter Metric VarianceRadialSeries
noncomputable section

def shellQ (d : ℕ) (t : ℝ) : ℝ := 1-t^d
def shellBase (d : ℕ) (t : ℝ) : ℝ := 2*(d:ℝ)*(shellQ d t)^3*(1-t^2)
def shellN (d : ℕ) (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  2*(d:ℝ)/((d+2:ℕ):ℝ)*(1-t^(d+2))*(shellQ d t)^3-(W t)^2

def stationShell (d : ℕ) (W J : ℝ → ℝ) (t : ℝ) : ℝ :=
  shellBase d t + 2*shellQ d t*W t*J t - (4*(d:ℝ)+2)*(W t)^2

theorem shellQ_hasDerivAt (d : ℕ) (t : ℝ) :
    HasDerivAt (shellQ d) (-(d:ℝ)*t^(d-1)) t := by
  convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow d) using 1 <;> try rfl
  simp [id_eq,neg_mul]

theorem shellN_hasDerivAt {d : ℕ} (hd : 0 < d)
    (W J : ℝ → ℝ) {t : ℝ} (hW : HasDerivAt W (-(t^(d-1)*J t)) t) :
    HasDerivAt (shellN d W) (t^(d-1)*
      ((2*(d:ℝ)/((d+2:ℕ):ℝ))*
        (-((d+2:ℕ):ℝ)*t^2*shellQ d t^3-
          3*(d:ℝ)*(1-t^(d+2))*shellQ d t^2)+2*W t*J t)) t := by
  have hQ := shellQ_hasDerivAt d t
  have hB : HasDerivAt (fun x : ℝ => 1-x^(d+2)) (-((d+2:ℕ):ℝ)*t^(d-1)*t^2) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow (d+2)) using 1 <;> try rfl
    have hpow : d+2-1=(d-1)+2 := by omega
    simp only [id_eq,mul_one,zero_sub,hpow,pow_add t (d-1),neg_mul]
    ring
  have h := ((hB.const_mul (2*(d:ℝ)/((d+2:ℕ):ℝ))).mul (hQ.pow 3)).sub (hW.pow 2)
  convert h using 1 <;> try rfl
  norm_num
  ring

theorem shell_station_identity {d : ℕ} (hd : 0 < d) (W J : ℝ → ℝ) {t : ℝ}
    (hW : HasDerivAt W (-(t^(d-1)*J t)) t) :
    shellQ d t * deriv (shellN d W) t + (4*(d:ℝ)+2)*t^(d-1)*shellN d W t =
      t^(d-1)*stationShell d W J t := by
  rw [(shellN_hasDerivAt hd W J hW).deriv]
  let A := 2*(d:ℝ)/((d+2:ℕ):ℝ)
  let B := 1-t^(d+2)
  let Q := shellQ d t
  let P := t^(d-1)
  have hden : ((d+2:ℕ):ℝ) ≠ 0 := by positivity
  have hA : A*((d+2:ℕ):ℝ) = 2*(d:ℝ) := by dsimp [A]; field_simp
  have hQ : B-t^2*Q=1-t^2 := by dsimp [B,Q,shellQ]; rw [pow_add]; ring
  unfold stationShell shellBase shellN
  change Q*(P*(A*(-((d+2:ℕ):ℝ)*t^2*Q^3-3*(d:ℝ)*B*Q^2)+2*W t*J t))+
      (4*(d:ℝ)+2)*P*(A*B*Q^3-(W t)^2) =
      P*(2*(d:ℝ)*Q^3*(1-t^2)+2*Q*W t*J t-(4*(d:ℝ)+2)*(W t)^2)
  rw [← hQ, ← hA]
  push_cast
  ring

theorem shellVarianceScalar_hasDerivAt {d : ℕ} (hd : 0 < d)
    (c : ℕ → ℝ) (J : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hW : HasDerivAt (seriesW d c) (-(t^(d-1)*J t)) t) :
    HasDerivAt (shellVarianceScalar d c)
      (t^(d-1)*(shellQ d t)^(-5-2/(d:ℝ))*stationShell d (seriesW d c) J t) t := by
  let W := seriesW d c
  let k := -4-2/(d:ℝ)
  let Q := shellQ d t
  let P := t^(d-1)
  let N := shellN d W
  have hdR : (d:ℝ) ≠ 0 := by positivity
  have hpos : 0 < Q := by
    unfold Q shellQ
    exact sub_pos.mpr (by simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne')
  have hQ := shellQ_hasDerivAt d t
  have hN := (shellN_hasDerivAt hd W J hW).differentiableAt.hasDerivAt
  have hR := (Real.hasDerivAt_rpow_const (p:=k) (Or.inl hpos.ne')).comp t hQ
  have hpow : Q^k = Q^(k-1)*Q := by
    calc
      Q^k = Q^((k-1)+1) := by congr 1; ring
      _ = Q^(k-1)*Q := by rw [Real.rpow_add hpos,Real.rpow_one]
  have hk : k*(-(d:ℝ)) = 4*(d:ℝ)+2 := by
    unfold k
    field_simp [hdR]
    ring
  have hs := hN.mul hR
  have he : deriv N t*Q^k + N t*(k*Q^(k-1)*(-(d:ℝ)*P)) =
      Q^(k-1)*(Q*deriv N t+(4*(d:ℝ)+2)*P*N t) := by
    rw [hpow,← hk]
    ring
  change HasDerivAt (shellVarianceScalar d c)
    (deriv N t*Q^k + N t*(k*Q^(k-1)*(-(d:ℝ)*P))) t at hs
  rw [he] at hs
  have h : Q*deriv N t+(4*(d:ℝ)+2)*P*N t = P*stationShell d W J t :=
    shell_station_identity hd W J hW
  rw [h] at hs
  have hk' : k-1 = -5-2/(d:ℝ) := by dsimp [k]; ring
  rw [hk',mul_left_comm] at hs
  simpa only [mul_assoc] using hs

theorem shell_station_of_local_min {d : ℕ} (hd : 0 < d)
    (c : ℕ → ℝ) (J : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hW : HasDerivAt (seriesW d c) (-(t^(d-1)*J t)) t)
    (hm : IsLocalMin (shellVarianceScalar d c) t) :
    stationShell d (seriesW d c) J t = 0 := by
  have hs := shellVarianceScalar_hasDerivAt hd c J ht hW
  have hzero := hm.deriv_eq_zero
  rw [hs.deriv] at hzero
  have hQ : 0 < shellQ d t := by
    apply sub_pos.mpr
    simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne'
  have hN : 0 < t^(d-1)*(shellQ d t)^(-5-2/(d:ℝ)) :=
    mul_pos (pow_pos ht.1 _) (Real.rpow_pos_of_pos hQ _)
  exact (mul_eq_zero.mp hzero).resolve_left hN.ne'

theorem stationShell_hasDerivAt {d : ℕ} (W J : ℝ → ℝ) {t jp : ℝ}
    (hW : HasDerivAt W (-(t^(d-1)*J t)) t) (hJ : HasDerivAt J jp t) :
    HasDerivAt (stationShell d W J)
      (deriv (shellBase d) t + 2*(3*(d:ℝ)+2)*t^(d-1)*W t*J t
        - 2*shellQ d t*t^(d-1)*(J t)^2 + 2*shellQ d t*W t*jp) t := by
  have hQ := shellQ_hasDerivAt d t
  have hB : DifferentiableAt ℝ (shellBase d) t := by unfold shellBase shellQ; fun_prop
  have h := (hB.hasDerivAt.add (((hQ.const_mul 2).mul hW).mul hJ)).sub
    ((hW.pow 2).const_mul (4*(d:ℝ)+2))
  convert h using 1 <;> try rfl
  norm_num
  ring

#print axioms shell_station_identity
#print axioms shellVarianceScalar_hasDerivAt
#print axioms shell_station_of_local_min
#print axioms stationShell_hasDerivAt
end
end VarianceShellSeries


namespace VarianceShellSeries
open Set Filter Metric VarianceRadialSeries
noncomputable section

def evenC (d j : ℕ) : ℝ := (MiddleZ.coef d j : ℝ)
def truncW (d : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 25, c j*radialWTerm d j t
def truncJ (d : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 25, c j*radialJTerm d j t
def truncJD (d : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 25, c j*radialJDTerm d j t

theorem truncW_hasDerivAt {d : ℕ} (hd : 0 < d) (he : Even d) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (truncW d c) (-(t^(d-1)*truncJ d c t)) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.range 25)
    (fun j _ => (radialWTerm_hasDerivAt hd (nonresonance_of_even he j) t).const_mul (c j))
  unfold truncW truncJ
  convert h using 1 <;> try rfl
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem truncJ_hasDerivAt (d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (truncJ d c) (truncJD d c t) t :=
  HasDerivAt.fun_sum (u:=Finset.range 25)
    (fun j _ => (radialJTerm_hasDerivAt d j t).const_mul (c j))

theorem qev_wTrunc_eq (d : ℕ) (t : ℝ) :
    MiddleZ.qev (MiddleZ.wTrunc d) t = truncW d (evenC d) t := by
  rw [MiddleZ.wTrunc,qev_odd_foldl]
  simp only [MiddleZ.qev,Rat.cast_zero,mul_zero,zero_add]
  unfold truncW evenC
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]

theorem qev_nTrunc_eq (d : ℕ) (t : ℝ) :
    MiddleZ.qev (MiddleZ.nTrunc d) t = shellN d (truncW d (evenC d)) t := by
  unfold MiddleZ.nTrunc shellN shellQ
  simp only [MiddleZ.Odd.qev_add,MiddleZ.Odd.qev_sc,MiddleZ.Odd.qev_mul,MiddleZ.Odd.qev_mono,
    MiddleZ.qev,Rat.cast_one,Rat.cast_neg,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,
    Rat.cast_ofNat,neg_mul,one_mul,Nat.cast_add,Nat.cast_ofNat,qev_wTrunc_eq]
  ring

theorem qev_fTrunc_factor {d : ℕ} {p : List Int} {K : Int}
    (hp : MiddleZ.exactRow d p K) (t : ℝ) :
    t^(d-1)*MiddleZ.qev (MiddleZ.fTrunc d) t =
      shellQ d t * MiddleZ.qev (MiddleZ.ratDerv (MiddleZ.nTrunc d)) t +
        (4*(d:ℝ)+2)*t^(d-1)*MiddleZ.qev (MiddleZ.nTrunc d) t := by
  have hsplit := MiddleZ.Odd.qev_drop_factor (MiddleZ.ratDerv (MiddleZ.nTrunc d)) (d-1) t hp.2.2
  simp only [MiddleZ.fTrunc,shellQ,MiddleZ.Odd.qev_add,MiddleZ.Odd.qev_sc,MiddleZ.Odd.qev_mul,
    MiddleZ.Odd.qev_mono,Rat.cast_add,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_natCast,Rat.cast_neg,
    Rat.cast_one,MiddleZ.qev,mul_zero,add_zero,neg_one_mul]
  rw [hsplit]
  ring

theorem qev_fTrunc_eq_station {d : ℕ} (hd : 0 < d) (he : Even d) {p : List Int} {K : Int}
    (hp : MiddleZ.exactRow d p K) :
    MiddleZ.qev (MiddleZ.fTrunc d) = stationShell d (truncW d (evenC d)) (truncJ d (evenC d)) := by
  let W := truncW d (evenC d)
  let J := truncJ d (evenC d)
  have hN : MiddleZ.qev (MiddleZ.nTrunc d) = shellN d W := funext (qev_nTrunc_eq d)
  have hF : Continuous (MiddleZ.qev (MiddleZ.fTrunc d)) :=
    continuous_iff_continuousAt.mpr (fun t => (MiddleZ.Odd.qev_derv _ t).continuousAt)
  have hS : Continuous (stationShell d W J) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (stationShell_hasDerivAt W J (truncW_hasDerivAt hd he _ t) (truncJ_hasDerivAt d _ t)).continuousAt
  apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) hF hS
  intro t ht
  have hnz : t ≠ 0 := ht
  have heq := qev_fTrunc_factor hp t
  rw [← (MiddleZ.Odd.qev_derv (MiddleZ.nTrunc d) t).deriv,hN] at heq
  apply mul_left_cancel₀ (pow_ne_zero (d-1) hnz)
  exact heq.trans (shell_station_identity hd W J (truncW_hasDerivAt hd he _ t))

#print axioms qev_fTrunc_eq_station
end
end VarianceShellSeries
