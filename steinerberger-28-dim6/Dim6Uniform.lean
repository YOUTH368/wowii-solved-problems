import Dim6RadialTerm
import Dim6Coeffs
import EvenTailMobius

open Set
noncomputable section
namespace VarianceDSix

theorem angularCoeffSix_eq_even (n : ℕ) : angularCoeffSix n = Stein28Even.angularCoef 6 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [angularCoeffSix,Stein28Even.angularCoef,ih]
    congr 1
    have H : 0 < (12+4*(n:ℚ))*((n:ℚ)+1) := by positivity
    have H' : 0 < 2*(6+2*(n:ℚ))*((n:ℚ)+1) := by positivity
    norm_num only [Nat.cast_ofNat]
    field_simp [H.ne',H'.ne']
    ring

def sixC (j : ℕ) : ℝ := (angularCoeffSix j:ℝ)

theorem sixC_abs_summable : Summable (fun j => |sixC j|) := by
  apply (summable_nat_add_iff 21).mp
  simpa only [sixC,angularCoeffSix_eq_even,add_comm] using Stein28Even.six_angular_tail_absolute.1

theorem sixC_abs_tsum_bound : (∑' j, |sixC j|) < 2 := by
  have htail : (∑' j : ℕ, |sixC (j+21)|)<1/100000000 := by
    simpa only [sixC,angularCoeffSix_eq_even,add_comm] using Stein28Even.six_angular_tail_absolute.2
  have hfin := (Rat.cast_lt (K:=ℝ)).2 Stein28Even.six_angular_tail_certificate.2
  push_cast at hfin
  rw [← sixC_abs_summable.sum_add_tsum_nat_add 21]
  have hfin' : (∑ j ∈ Finset.range 21, |sixC j|)+(1/100000000:ℝ)<2 := by
    simpa only [sixC,angularCoeffSix_eq_even] using hfin
  linarith only [htail,hfin']

def seriesW (t : ℝ) := ∑' j : ℕ, sixC j * radialWTerm j t
def seriesJ (t : ℝ) := ∑' j : ℕ, sixC j * radialJTerm j t
def seriesJD (t : ℝ) := ∑' j : ℕ, sixC j * radialJDTerm j t
def truncW (t : ℝ) := ∑ j ∈ Finset.range 21, sixC j * radialWTerm j t
def truncJ (t : ℝ) := ∑ j ∈ Finset.range 21, sixC j * radialJTerm j t
def truncJD (t : ℝ) := ∑ j ∈ Finset.range 21, sixC j * radialJDTerm j t

theorem sixC_summable_mul (u : ℕ → ℝ) {M : ℝ} (h : ∀ j, |u j|≤M) :
    Summable (fun j => |sixC j*u j|) := by
  refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) (sixC_abs_summable.mul_right M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem sixC_tsum_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑' j, sixC j*u j| ≤ 2*M := by
  have hs := sixC_summable_mul u h
  have hh : (∑' j, |sixC j*u j|) ≤ ∑' j, |sixC j| *M :=
    hs.tsum_le_tsum (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
      (sixC_abs_summable.mul_right M)
  rw [tsum_mul_right] at hh
  exact ((by simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs :
      Summable (fun j => ‖sixC j*u j‖)) : |∑' j, sixC j*u j| ≤ ∑' j, |sixC j*u j|).trans hh).trans
    (mul_le_mul_of_nonneg_right sixC_abs_tsum_bound.le hM)

theorem sixC_finite_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑ j ∈ Finset.range 21, sixC j*u j| ≤ 2*M := by
  have h₀ : (∑ j ∈ Finset.range 21, |sixC j|) ≤ ∑' j, |sixC j| :=
    sixC_abs_summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range 21, |sixC j*u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 21, |sixC j| *M := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h₀.trans sixC_abs_tsum_bound.le) hM

theorem sixC_tail_envelope (u : ℕ → ℝ) {M K : ℝ} (hM : ∀ j, |u j|≤M)
    (hK : 0 ≤ K) (hk : ∀ j, |u (j+21)| ≤ K) :
    |(∑' j, sixC j*u j) - (∑ j ∈ Finset.range 21, sixC j*u j)| ≤ K/100000000 := by
  have htail : Summable (fun j : ℕ => |sixC (j+21)|) ∧
      (∑' j : ℕ, |sixC (j+21)|)<1/100000000 := by
    simpa only [sixC,angularCoeffSix_eq_even,add_comm] using Stein28Even.six_angular_tail_absolute
  have hs := (sixC_summable_mul u hM).of_abs
  rw [← hs.sum_add_tsum_nat_add 21,add_sub_cancel_left]
  have hn : Summable (fun j : ℕ => ‖sixC (j+21)*u (j+21)‖) := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (htail.1.mul_right K)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
  calc
    _ ≤ ∑' j : ℕ, ‖sixC (j+21)*u (j+21)‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j : ℕ, |sixC (j+21)| *K := hn.tsum_le_tsum (fun j => by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)) (htail.1.mul_right _)
    _ ≤ _ := by rw [tsum_mul_right]; linarith only [mul_le_mul_of_nonneg_right htail.2.le hK]

theorem seriesW_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesW (t^5*seriesJ t) t := by
  have hS := sixC_abs_summable.mul_right 72
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖sixC j*(x^5*radialJTerm j x)‖ ≤ |sixC j| *72 := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hx.1.le _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := mul_le_mul (show x^5≤1 by simpa using pow_le_pow_left₀ hx.1.le hx.2.le 5)
      (radialJTerm_bound j hx.1.le hx.2.le) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have hw := (sixC_summable_mul (fun j => radialWTerm j t) (fun j => by
    have h := radialWTerm_nonneg_le j ht.1.le ht.2.le
    rw [abs_of_nonneg h.1]; exact h.2)).of_abs
  have H := hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialWTerm_deriv j x).const_mul (sixC j)) hB ht hw ht
  have he : (∑' j : ℕ, sixC j*(t^5*radialJTerm j t)) = t^5*seriesJ t := by
    rw [seriesJ, ← tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  rw [he] at H
  exact H

theorem seriesJ_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesJ (seriesJD t) t := by
  have hS := sixC_abs_summable.mul_right 1080
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖sixC j*radialJDTerm j x‖ ≤ |sixC j| *1080 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (radialJDTerm_bound j hx.1.le hx.2.le) (abs_nonneg _)
  have hj := (sixC_summable_mul (fun j => radialJTerm j t)
    (fun j => radialJTerm_bound j ht.1.le ht.2.le)).of_abs
  exact hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialJTerm_deriv j x).const_mul (sixC j)) hB ht hj ht


theorem truncW_deriv (t : ℝ) : HasDerivAt truncW (t^5*truncJ t) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.range 21)
    (fun j _ => (radialWTerm_deriv j t).const_mul (sixC j))
  unfold truncW truncJ
  convert h using 1 <;> try rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem truncJ_deriv (t : ℝ) : HasDerivAt truncJ (truncJD t) t := by
  exact HasDerivAt.fun_sum (u:=Finset.range 21)
    (fun j _ => (radialJTerm_deriv j t).const_mul (sixC j))

theorem series_trunc_envelopes {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |seriesW t| ≤ 2 ∧ |truncW t| ≤ 2 ∧ |seriesJ t| ≤ 144 ∧
    |truncJ t| ≤ 144 ∧ |truncJD t| ≤ 2160 ∧
    |seriesW t-truncW t| ≤ 1/100000000 ∧ |seriesJ t-truncJ t| ≤ 1/1000000 ∧
    |seriesJD t-truncJD t| ≤ 2/1000000 := by
  have hW (j : ℕ) : |radialWTerm j t|≤1 := by
    have h := radialWTerm_nonneg_le j ht₀ ht₁
    rw [abs_of_nonneg h.1]; exact h.2
  have hJ (j : ℕ) := radialJTerm_bound j ht₀ ht₁
  have hJD (j : ℕ) := radialJDTerm_bound j ht₀ ht₁
  have hd (j : ℕ) := radialJDTerm_tail_bound (j+21) (by omega) ht₀ ht₁
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [seriesW] using sixC_tsum_envelope _ (by norm_num) hW
  · simpa [truncW] using sixC_finite_envelope _ (by norm_num) hW
  · simpa only [seriesJ,show (2:ℝ)*72=144 by norm_num] using sixC_tsum_envelope _ (by norm_num) hJ
  · simpa only [truncJ,show (2:ℝ)*72=144 by norm_num] using sixC_finite_envelope _ (by norm_num) hJ
  · simpa only [truncJD,show (2:ℝ)*1080=2160 by norm_num] using sixC_finite_envelope _ (by norm_num) hJD
  · simpa [seriesW,truncW] using sixC_tail_envelope _ hW (by norm_num) (fun j => hW (j+21))
  · exact (sixC_tail_envelope _ hJ (by norm_num) (fun j => hJ (j+21))).trans (by norm_num)
  · exact (sixC_tail_envelope _ hJD (by norm_num) hd).trans (by norm_num)

#print axioms truncW_deriv
#print axioms truncJ_deriv
#print axioms series_trunc_envelopes

#print axioms sixC_abs_tsum_bound
#print axioms sixC_finite_envelope
#print axioms sixC_tail_envelope
#print axioms seriesW_deriv
#print axioms seriesJ_deriv
end VarianceDSix

