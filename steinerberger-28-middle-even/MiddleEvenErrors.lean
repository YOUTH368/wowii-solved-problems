
import MiddleEvenStation
import EvenMiddleJet

namespace VarianceShellSeries
open Set Filter MeasureTheory Metric VarianceRadialSeries
noncomputable section
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def evenTailS (d : ℕ) : ℝ := 24*|evenC d 24|/8
def evenTailT (d : ℕ) : ℝ := 2*24^2*|evenC d 24|/7

theorem evenC_recurrence {d : ℕ} (hd : 0 < d) (j : ℕ) :
    evenC d (j+1) = evenC d j * VarianceEvenMiddle.ratio d j := by
  unfold evenC
  rw [MiddleZ.coef]
  push_cast
  unfold VarianceEvenMiddle.ratio
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hA : (0:ℝ)<(j:ℝ)+(d:ℝ)/2 := by positivity
  have hB : (0:ℝ)<(j:ℝ)+1 := by positivity
  rw [show 2*(j:ℝ)+(d:ℝ)=2*((j:ℝ)+(d:ℝ)/2) by ring]
  field_simp [hA.ne',hB.ne']
  ring

theorem even_coeff_rat_bounds {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) :
    let S : ℚ := 24*|MiddleZ.coef d 24|/8
    let T : ℚ := 2*24^2*|MiddleZ.coef d 24|/7
    (∑ j ∈ range 25, |MiddleZ.coef d j|)+S ≤ 2 ∧
    (∑ j ∈ range 25, 2*(j:ℚ)*|MiddleZ.coef d j|)+T ≤ 2 ∧
    64*(d:ℚ)^4*(4*(d:ℚ)+3)*S ≤ 1/1000 ∧
    32*(d:ℚ)^4*((8*(d:ℚ)+8)*S+T) ≤ 1/1000 := by
  obtain ⟨k,hk⟩ := he
  have hk' : d=2*k := by omega
  subst d
  have hl : 5 ≤ k := by omega
  have hh : k ≤ 16 := by omega
  interval_cases k <;> decide +kernel

theorem even_coeff_real_bounds {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) :
    (∑ j ∈ range 25, |evenC d j|)+evenTailS d ≤ 2 ∧
    (∑ j ∈ range 25, 2*(j:ℝ)*|evenC d j|)+evenTailT d ≤ 2 ∧
    64*(d:ℝ)^4*(4*(d:ℝ)+3)*evenTailS d ≤ 1/1000 ∧
    32*(d:ℝ)^4*((8*(d:ℝ)+8)*evenTailS d+evenTailT d) ≤ 1/1000 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := even_coeff_rat_bounds hlo hhi he
  unfold evenTailS evenTailT evenC
  have h₁' := (Rat.cast_le (K:=ℝ)).2 h₁
  have h₂' := (Rat.cast_le (K:=ℝ)).2 h₂
  have h₃' := (Rat.cast_le (K:=ℝ)).2 h₃
  have h₄' := (Rat.cast_le (K:=ℝ)).2 h₄
  push_cast at h₁' h₂' h₃' h₄'
  exact ⟨h₁',h₂',h₃',h₄'⟩

structure EvenCoeffEnvelope (d : ℕ) : Prop where
  abs_summable : Summable fun j => |evenC d j|
  mom_summable : Summable fun j : ℕ => 2*(j:ℝ)*|evenC d j|
  abs_total : (∑' j : ℕ, |evenC d j|) ≤ 2
  mom_total : (∑' j : ℕ, 2*(j:ℝ)*|evenC d j|) ≤ 2
  abs_shifted : Summable fun j => |evenC d (j+25)|
  mom_shifted : Summable fun j : ℕ => 2*((j+25:ℕ):ℝ)*|evenC d (j+25)|
  abs_tail : (∑' j : ℕ, |evenC d (j+25)|) ≤ evenTailS d
  mom_tail : (∑' j : ℕ, 2*((j+25:ℕ):ℝ)*|evenC d (j+25)|) ≤ evenTailT d

theorem evenCoeffEnvelope_of_dim {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) :
    EvenCoeffEnvelope d := by
  obtain ⟨⟨hSa,hTa⟩,⟨hSm,hTm⟩⟩ := VarianceEvenMiddle.coeff_tails
    (show (10:ℝ) ≤ d by exact_mod_cast hlo) (show (d:ℝ) ≤ 32 by exact_mod_cast hhi)
    (evenC_recurrence (show 0 < d by omega))
  have hSm' : Summable fun j : ℕ => 2*((j+25:ℕ):ℝ)*|evenC d (j+25)| := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hSm
  have hTm' : (∑' j : ℕ, 2*((j+25:ℕ):ℝ)*|evenC d (j+25)|) ≤ evenTailT d := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,evenTailT] using hTm
  have hSa' : Summable fun j => |evenC d j| := (summable_nat_add_iff 25).1 hSa
  have hSm'' : Summable fun j : ℕ => 2*(j:ℝ)*|evenC d j| := (summable_nat_add_iff 25).1 hSm'
  obtain ⟨ha,hm,_,_⟩ := even_coeff_real_bounds hlo hhi he
  refine ⟨hSa',hSm'',?_,?_,hSa,hSm',hTa,hTm'⟩
  · rw [← hSa'.sum_add_tsum_nat_add 25]
    exact (add_le_add le_rfl hTa).trans ha
  · rw [← hSm''.sum_add_tsum_nat_add 25]
    exact (add_le_add le_rfl hTm').trans hm

theorem midpoint_jet_envelope {d : ℕ} (hd : EvenCoeffEnvelope d) (r : ℕ → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ j : ℕ, |r j| ≤ A+B*(2*(j:ℝ))) :
    |∑' j, evenC d j*r j| ≤ 2*A+2*B ∧
    |∑ j ∈ range 25, evenC d j*r j| ≤ 2*A+2*B ∧
    |(∑' j, evenC d j*r j)-(∑ j ∈ range 25, evenC d j*r j)| ≤ A*evenTailS d+B*evenTailT d := by
  let g (j : ℕ) := A*|evenC d j|+B*(2*(j:ℝ)*|evenC d j|)
  have hg : Summable g := (hd.abs_summable.mul_left A).add (hd.mom_summable.mul_left B)
  have hdom (j : ℕ) : |evenC d j*r j| ≤ g j := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)).trans_eq (by dsimp [g]; ring)
  have hNg : Summable fun j => |evenC d j*r j| := hg.of_nonneg_of_le (fun _ => abs_nonneg _) hdom
  have ht : (∑' j, g j) ≤ 2*A+2*B := by
    unfold g
    rw [(hd.abs_summable.mul_left A).tsum_add (hd.mom_summable.mul_left B),
      tsum_mul_left,tsum_mul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left hd.abs_total hA)
      (mul_le_mul_of_nonneg_left hd.mom_total hB)).trans_eq (by ring)
  have h1 : |∑' j, evenC d j*r j| ≤ 2*A+2*B := by
    calc
      _ ≤ ∑' j, |evenC d j*r j| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (show Summable (fun j => ‖evenC d j*r j‖) by simpa only [Real.norm_eq_abs] using hNg)
      _ ≤ _ := (hNg.tsum_le_tsum hdom hg).trans ht
  have h2 : |∑ j ∈ range 25, evenC d j*r j| ≤ 2*A+2*B := by
    calc
      _ ≤ ∑ j ∈ range 25, |evenC d j*r j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range 25, g j := sum_le_sum (fun j _ => hdom j)
      _ ≤ _ := (hg.sum_le_tsum _ (fun j _ => (abs_nonneg _).trans (hdom j))).trans ht
  have hg' : Summable fun j => g (j+25) := (summable_nat_add_iff 25).2 hg
  have htail : (∑' j, g (j+25)) ≤ A*evenTailS d+B*evenTailT d := by
    unfold g
    rw [(hd.abs_shifted.mul_left A).tsum_add (hd.mom_shifted.mul_left B),tsum_mul_left,tsum_mul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left hd.abs_tail hA) (mul_le_mul_of_nonneg_left hd.mom_tail hB)
  exact ⟨h1,h2,(VarianceEvenMiddle.tsum_sub_trunc_bound hg' (fun j => hdom (j+25)) htail).2⟩

#print axioms even_coeff_rat_bounds
#print axioms evenCoeffEnvelope_of_dim
#print axioms midpoint_jet_envelope
end
end VarianceShellSeries

namespace VarianceShellSeries
open Set Filter Metric VarianceRadialSeries VarianceEvenMiddle
noncomputable section

theorem coarse_station_error {d q p w j jp w₀ j₀ jp₀ S T : ℝ}
    (hd : 0 ≤ d) (hq : q ∈ Icc 0 1) (hp : p ∈ Icc 0 1)
    (hw : |w| ≤ 8*d^2) (hw₀ : |w₀| ≤ 8*d^2)
    (hj : |j| ≤ 4*d^2) (hj₀ : |j₀| ≤ 4*d^2) (hjp : |jp| ≤ 4*d^2*(d+2))
    (hW : |w-w₀| ≤ 4*d^2*S) (hJ : |j-j₀| ≤ 2*d^2*S)
    (hK : |jp-jp₀| ≤ 2*d^2*(T+(d+1)*S)) :
    |distF d q w j-distF d q w₀ j₀| ≤ 64*d^4*(4*d+3)*S ∧
      |distDF d q p w j jp-distDF d q p w₀ j₀ jp₀| ≤ 32*d^4*((8*d+8)*S+T) := by
  have hwj : |w*j-w₀*j₀| ≤ 32*d^4*S := by
    convert abs_prod_diff hw hj₀ hW hJ using 1
    ring
  have hwk : |w*jp-w₀*jp₀| ≤ 16*d^4*(T+(2*d+3)*S) := by
    rw [abs_sub_comm]
    have hw' : |w₀-w| ≤ 4*d^2*S := by rw [abs_sub_comm]; exact hW
    have hK' : |jp₀-jp| ≤ 2*d^2*(T+(d+1)*S) := by rw [abs_sub_comm]; exact hK
    convert abs_prod_diff hw₀ hjp hw' hK' using 1
    ring
  have hww : |w^2-w₀^2| ≤ 64*d^4*S := by
    convert abs_sq_diff hw hw₀ hW using 1
    ring
  have hjj : |j^2-j₀^2| ≤ 16*d^4*S := by
    convert abs_sq_diff hj hj₀ hJ using 1
    ring
  have bound {a x M L : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ M) (hx : |x| ≤ L) :
      |a*x| ≤ M*L := by
    rw [abs_mul,abs_of_nonneg ha0]
    exact mul_le_mul ha hx (abs_nonneg _) (ha0.trans ha)
  have hq' : 2*q ≤ 2 := by linarith [hq.2]
  have hq₀ : 0 ≤ 2*q := by linarith [hq.1]
  constructor
  · have h1 := bound hq₀ hq' hwj
    have h2 := bound (show 0 ≤ 4*d+2 by positivity) le_rfl hww
    calc
      _ = |(2*q)*(w*j-w₀*j₀)-(4*d+2)*(w^2-w₀^2)| := by unfold distF; ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ 2*(32*d^4*S)+(4*d+2)*(64*d^4*S) := add_le_add h1 h2
      _ = _ := by ring
  · have hqp : q*p ≤ 1 := by
      calc
        _ ≤ 1*1 := mul_le_mul hq.2 hp.2 hp.1 (by norm_num)
        _ = _ := by norm_num
    have h1 := bound (show 0 ≤ 2*(3*d+2)*p by exact mul_nonneg (by positivity) hp.1)
      (show 2*(3*d+2)*p ≤ 2*(3*d+2) by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ 2*(3*d+2) by positivity)) hwj
    have h2 := bound (show 0 ≤ 2*q*p by exact mul_nonneg hq₀ hp.1)
      (show 2*q*p ≤ 2 by nlinarith only [hqp]) hjj
    have h3 := bound hq₀ hq' hwk
    calc
      _ = |(2*(3*d+2)*p*(w*j-w₀*j₀)-2*q*p*(j^2-j₀^2))+
          2*q*(w*jp-w₀*jp₀)| := by unfold distDF; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (|(2*(3*d+2)*p)*(w*j-w₀*j₀)|+|(2*q*p)*(j^2-j₀^2)|)+
          |2*q*(w*jp-w₀*jp₀)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

def actualEvenStation (d : ℕ) : ℝ → ℝ := stationShell d (seriesW d (evenC d)) (seriesJ d (evenC d))
def truncEvenStation (d : ℕ) : ℝ → ℝ := stationShell d (truncW d (evenC d)) (truncJ d (evenC d))

theorem even_station_series_bounds {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    |actualEvenStation d t-truncEvenStation d t| ≤ 1/1000 ∧
    (t ∈ Ioo 0 1 → |deriv (actualEvenStation d) t-deriv (truncEvenStation d) t| ≤ 1/1000) := by
  let W := seriesW d (evenC d)
  let J := seriesJ d (evenC d)
  let JD := seriesJD d (evenC d)
  let W₀ := truncW d (evenC d)
  let J₀ := truncJ d (evenC d)
  let JD₀ := truncJD d (evenC d)
  have hd : 0 < d := by omega
  have hC := evenCoeffEnvelope_of_dim hlo hhi he
  have hW₁ := midpoint_jet_envelope hC (fun j => radialWTerm d j t)
    (A:=4*(d:ℝ)^2) (B:=0) (by positivity) le_rfl
    (fun j => by simpa only [zero_mul,add_zero] using radialWTerm_bound (j:=j) hd ht)
  have hJ₁ := midpoint_jet_envelope hC (fun j => radialJTerm d j t)
    (A:=2*(d:ℝ)^2) (B:=0) (by positivity) le_rfl
    (fun j => by simpa only [zero_mul,add_zero] using radialJTerm_bound (d:=d) (j:=j) ht)
  have hK₁ := midpoint_jet_envelope hC (fun j => radialJDTerm d j t)
    (A:=2*(d:ℝ)^2*((d:ℝ)+1)) (B:=2*(d:ℝ)^2) (by positivity) (by positivity)
    (fun j => (radialJDTerm_bound (d:=d) (j:=j) ht).trans_eq (by ring))
  have hW : |W t| ≤ 8*(d:ℝ)^2 := hW₁.1.trans_eq (by ring)
  have hW₀ : |W₀ t| ≤ 8*(d:ℝ)^2 := hW₁.2.1.trans_eq (by ring)
  have hJ : |J t| ≤ 4*(d:ℝ)^2 := hJ₁.1.trans_eq (by ring)
  have hJ₀ : |J₀ t| ≤ 4*(d:ℝ)^2 := hJ₁.2.1.trans_eq (by ring)
  have hK : |JD t| ≤ 4*(d:ℝ)^2*((d:ℝ)+2) := hK₁.1.trans_eq (by ring)
  have hEW : |W t-W₀ t| ≤ 4*(d:ℝ)^2*evenTailS d := by simpa only [W,W₀,seriesW,truncW,zero_mul,add_zero] using hW₁.2.2
  have hEJ : |J t-J₀ t| ≤ 2*(d:ℝ)^2*evenTailS d := by simpa only [J,J₀,seriesJ,truncJ,zero_mul,add_zero] using hJ₁.2.2
  have hEK : |JD t-JD₀ t| ≤ 2*(d:ℝ)^2*(evenTailT d+((d:ℝ)+1)*evenTailS d) :=
    hK₁.2.2.trans_eq (by ring)
  have hq : shellQ d t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (nat_power_le_one ht _),sub_le_self _ (pow_nonneg ht.1 _)⟩
  have hp : t^(d-1) ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg ht.1 _,nat_power_le_one ht _⟩
  have e := coarse_station_error (Nat.cast_nonneg d) hq hp hW hW₀ hJ hJ₀ hK hEW hEJ hEK
  obtain ⟨_,_,hf,hd'⟩ := even_coeff_real_bounds hlo hhi he
  constructor
  · have hF : actualEvenStation d t-truncEvenStation d t =
      distF d (shellQ d t) (W t) (J t)-distF d (shellQ d t) (W₀ t) (J₀ t) := by
      unfold actualEvenStation truncEvenStation stationShell distF W W₀ J J₀
      ring
    rw [hF]
    exact e.1.trans hf
  · intro ht'
    have hDW := seriesW_hasDerivAt hd (evenC d) hC.abs_summable
      (fun j _ => nonresonance_of_even he j) ht'
    have hDJ := seriesJ_hasDerivAt d (evenC d) hC.abs_summable hC.mom_summable ht'
    have hFW := stationShell_hasDerivAt W J hDW hDJ
    have hFW₀ := stationShell_hasDerivAt W₀ J₀
      (truncW_hasDerivAt hd he (evenC d) t) (truncJ_hasDerivAt d (evenC d) t)
    have hF : deriv (actualEvenStation d) t-deriv (truncEvenStation d) t =
        distDF d (shellQ d t) (t^(d-1)) (W t) (J t) (JD t) -
        distDF d (shellQ d t) (t^(d-1)) (W₀ t) (J₀ t) (JD₀ t) := by
      change deriv (stationShell d W J) t-deriv (stationShell d W₀ J₀) t = _
      rw [hFW.deriv,hFW₀.deriv]
      unfold distDF JD JD₀
      ring
    rw [hF]
    exact e.2.trans hd'

theorem actualEvenStation_continuousOn {d : ℕ} (hlo : 10 ≤ d) (hhi : d ≤ 32) (he : Even d) :
    ContinuousOn (actualEvenStation d) (Icc 0 1) := by
  have hC := evenCoeffEnvelope_of_dim hlo hhi he
  have hW := seriesW_continuousOn (show 0 < d by omega) (evenC d) hC.abs_summable
    (fun j _ => nonresonance_of_even he j)
  have hJ := seriesJ_continuousOn d (evenC d) hC.abs_summable
  have hB : Continuous (shellBase d) := by unfold shellBase shellQ; fun_prop
  have hQ : Continuous (shellQ d) := by unfold shellQ; fun_prop
  unfold actualEvenStation stationShell
  exact (hB.continuousOn.add (((continuousOn_const.mul hQ.continuousOn).mul hW).mul hJ)).sub
    (continuousOn_const.mul (hW.pow 2))

#print axioms even_station_series_bounds
#print axioms actualEvenStation_continuousOn
end
end VarianceShellSeries
