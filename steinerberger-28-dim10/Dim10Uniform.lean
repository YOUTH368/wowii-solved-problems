import Dim10RadialTerm
import Dim10Coeffs
import Dim10Arithmetic

open Set
noncomputable section
namespace VarianceDTen

theorem angularCoeffTen_eq_even (n : ℕ) : angularCoeffTen n = Stein28Even.angularCoef 10 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [angularCoeffTen,Stein28Even.angularCoef,ih]
    congr 1
    have H : 0 < (20+4*(n:ℚ))*((n:ℚ)+1) := by positivity
    have H' : 0 < 2*(10+2*(n:ℚ))*((n:ℚ)+1) := by positivity
    norm_num only [Nat.cast_ofNat]
    field_simp [H.ne',H'.ne']
    ring

theorem ten_angular_tail_absolute :
    Summable (fun j : ℕ => |(Stein28Even.angularCoef 10 (25+j) : ℝ)|) ∧
      (∑' j : ℕ, |(Stein28Even.angularCoef 10 (25+j) : ℝ)|) < 3/2000000000000 := by
  let v (j : ℕ) := (Stein28Even.angularCoef 10 (25+j) : ℝ)
  have hr (j : ℕ) : |v (j+1)| ≤
      |v j| * (((25+j:ℕ):ℝ)/((25+j+1:ℕ):ℝ))^2 := by
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have h := Stein28Even.angular_ratio_upper (10:ℝ) (((25+j:ℕ):ℝ)) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
    have he : v (j+1) = v j *
      ((2*(((25+j:ℕ):ℝ))-1)*(2*(((25+j:ℕ):ℝ))-10+1) /
        (2*(10+2*(((25+j:ℕ):ℝ)))*((((25+j:ℕ):ℝ))+1))) := by
      dsimp [v]
      rw [show 25+(j+1) = (25+j)+1 by omega, Stein28Even.angularCoef]
      push_cast
      norm_num
    rw [he, abs_mul]
    have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (v j))
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨hS,hT⟩ := Stein28Even.angular_tail_tsum_bound v 25 (by decide) hr
  have hrat : |v 0| * (625/24 : ℝ) < 3/2000000000000 := by
    have hh := (Rat.cast_lt (K:=ℝ)).2 ten_coefficient_tail_arithmetic.1
    push_cast at hh
    simpa [v] using hh
  refine ⟨hS, hT.trans_lt ?_⟩
  norm_num at hT ⊢
  nlinarith


def tenC (j : ℕ) : ℝ := (angularCoeffTen j:ℝ)

theorem tenC_abs_summable : Summable (fun j => |tenC j|) := by
  apply (summable_nat_add_iff 25).mp
  simpa only [tenC,angularCoeffTen_eq_even,add_comm] using ten_angular_tail_absolute.1

theorem tenC_abs_tsum_bound : (∑' j, |tenC j|) < 2 := by
  have htail : (∑' j : ℕ, |tenC (j+25)|)<3/2000000000000 := by
    simpa only [tenC,angularCoeffTen_eq_even,add_comm] using ten_angular_tail_absolute.2
  have hfin := (Rat.cast_lt (K:=ℝ)).2 ten_coefficient_tail_arithmetic.2
  push_cast at hfin
  rw [← tenC_abs_summable.sum_add_tsum_nat_add 25]
  have hfin' : (∑ j ∈ Finset.range 25, |tenC j|)+(3/2000000000000:ℝ)<2 := by
    simpa only [tenC,angularCoeffTen_eq_even] using hfin
  linarith only [htail,hfin']

def seriesW (t : ℝ) := ∑' j : ℕ, tenC j * radialWTerm j t
def seriesJ (t : ℝ) := ∑' j : ℕ, tenC j * radialJTerm j t
def seriesJD (t : ℝ) := ∑' j : ℕ, tenC j * radialJDTerm j t
def truncW (t : ℝ) := ∑ j ∈ Finset.range 25, tenC j * radialWTerm j t
def truncJ (t : ℝ) := ∑ j ∈ Finset.range 25, tenC j * radialJTerm j t
def truncJD (t : ℝ) := ∑ j ∈ Finset.range 25, tenC j * radialJDTerm j t

theorem tenC_summable_mul (u : ℕ → ℝ) {M : ℝ} (h : ∀ j, |u j|≤M) :
    Summable (fun j => |tenC j*u j|) := by
  refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) (tenC_abs_summable.mul_right M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem tenC_tsum_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑' j, tenC j*u j| ≤ 2*M := by
  have hs := tenC_summable_mul u h
  have hh : (∑' j, |tenC j*u j|) ≤ ∑' j, |tenC j| *M :=
    hs.tsum_le_tsum (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
      (tenC_abs_summable.mul_right M)
  rw [tsum_mul_right] at hh
  exact ((by simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs :
      Summable (fun j => ‖tenC j*u j‖)) : |∑' j, tenC j*u j| ≤ ∑' j, |tenC j*u j|).trans hh).trans
    (mul_le_mul_of_nonneg_right tenC_abs_tsum_bound.le hM)

theorem tenC_finite_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑ j ∈ Finset.range 25, tenC j*u j| ≤ 2*M := by
  have h₀ : (∑ j ∈ Finset.range 25, |tenC j|) ≤ ∑' j, |tenC j| :=
    tenC_abs_summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range 25, |tenC j*u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 25, |tenC j| *M := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h₀.trans tenC_abs_tsum_bound.le) hM

theorem tenC_tail_envelope (u : ℕ → ℝ) {M K : ℝ} (hM : ∀ j, |u j|≤M)
    (hK : 0 ≤ K) (hk : ∀ j, |u (j+25)| ≤ K) :
    |(∑' j, tenC j*u j) - (∑ j ∈ Finset.range 25, tenC j*u j)| ≤ K*(3/2000000000000) := by
  have htail : Summable (fun j : ℕ => |tenC (j+25)|) ∧
      (∑' j : ℕ, |tenC (j+25)|)<3/2000000000000 := by
    simpa only [tenC,angularCoeffTen_eq_even,add_comm] using ten_angular_tail_absolute
  have hs := (tenC_summable_mul u hM).of_abs
  rw [← hs.sum_add_tsum_nat_add 25,add_sub_cancel_left]
  have hn : Summable (fun j : ℕ => ‖tenC (j+25)*u (j+25)‖) := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (htail.1.mul_right K)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
  calc
    _ ≤ ∑' j : ℕ, ‖tenC (j+25)*u (j+25)‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j : ℕ, |tenC (j+25)| *K := hn.tsum_le_tsum (fun j => by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)) (htail.1.mul_right _)
    _ ≤ _ := by rw [tsum_mul_right]; linarith only [mul_le_mul_of_nonneg_right htail.2.le hK]

theorem seriesW_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesW (t^9*seriesJ t) t := by
  have hS := tenC_abs_summable.mul_right 200
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖tenC j*(x^9*radialJTerm j x)‖ ≤ |tenC j| *200 := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hx.1.le _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := mul_le_mul (show x^9≤1 by simpa using pow_le_pow_left₀ hx.1.le hx.2.le 9)
      (radialJTerm_bound j hx.1.le hx.2.le) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have hw := (tenC_summable_mul (fun j => radialWTerm j t) (fun j => by
    have h := radialWTerm_nonneg_le j ht.1.le ht.2.le
    rw [abs_of_nonneg h.1]; exact h.2)).of_abs
  have H := hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialWTerm_deriv j x).const_mul (tenC j)) hB ht hw ht
  have he : (∑' j : ℕ, tenC j*(t^9*radialJTerm j t)) = t^9*seriesJ t := by
    rw [seriesJ, ← tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  rw [he] at H
  exact H

theorem seriesJ_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesJ (seriesJD t) t := by
  have hS := tenC_abs_summable.mul_right 4600
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖tenC j*radialJDTerm j x‖ ≤ |tenC j| *4600 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (radialJDTerm_bound j hx.1.le hx.2.le) (abs_nonneg _)
  have hj := (tenC_summable_mul (fun j => radialJTerm j t)
    (fun j => radialJTerm_bound j ht.1.le ht.2.le)).of_abs
  exact hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialJTerm_deriv j x).const_mul (tenC j)) hB ht hj ht


theorem truncW_deriv (t : ℝ) : HasDerivAt truncW (t^9*truncJ t) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.range 25)
    (fun j _ => (radialWTerm_deriv j t).const_mul (tenC j))
  unfold truncW truncJ
  convert h using 1 <;> try rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem truncJ_deriv (t : ℝ) : HasDerivAt truncJ (truncJD t) t := by
  exact HasDerivAt.fun_sum (u:=Finset.range 25)
    (fun j _ => (radialJTerm_deriv j t).const_mul (tenC j))

theorem series_trunc_envelopes {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |seriesW t| ≤ 2 ∧ |truncW t| ≤ 2 ∧ |seriesJ t| ≤ 400 ∧
    |truncJ t| ≤ 400 ∧ |truncJD t| ≤ 9200 ∧
    |seriesW t-truncW t| ≤ 3/2000000000000 ∧ |seriesJ t-truncJ t| ≤ 300/1000000000000 ∧
    |seriesJD t-truncJD t| ≤ 600/1000000000000 := by
  have hW (j : ℕ) : |radialWTerm j t|≤1 := by
    have h := radialWTerm_nonneg_le j ht₀ ht₁
    rw [abs_of_nonneg h.1]; exact h.2
  have hJ (j : ℕ) := radialJTerm_bound j ht₀ ht₁
  have hJD (j : ℕ) := radialJDTerm_bound j ht₀ ht₁
  have hd (j : ℕ) := radialJDTerm_tail_bound (j+25) (by omega) ht₀ ht₁
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [seriesW] using tenC_tsum_envelope _ (by norm_num) hW
  · simpa [truncW] using tenC_finite_envelope _ (by norm_num) hW
  · simpa only [seriesJ,show (2:ℝ)*200=400 by norm_num] using tenC_tsum_envelope _ (by norm_num) hJ
  · simpa only [truncJ,show (2:ℝ)*200=400 by norm_num] using tenC_finite_envelope _ (by norm_num) hJ
  · simpa only [truncJD,show (2:ℝ)*4600=9200 by norm_num] using tenC_finite_envelope _ (by norm_num) hJD
  · simpa [seriesW,truncW] using tenC_tail_envelope _ hW (by norm_num) (fun j => hW (j+25))
  · exact (tenC_tail_envelope _ hJ (by norm_num) (fun j => hJ (j+25))).trans (by norm_num)
  · exact (tenC_tail_envelope _ hJD (by norm_num) hd).trans (by norm_num)

#print axioms truncW_deriv
#print axioms truncJ_deriv
#print axioms series_trunc_envelopes

#print axioms tenC_abs_tsum_bound
#print axioms tenC_finite_envelope
#print axioms tenC_tail_envelope
#print axioms seriesW_deriv
#print axioms seriesJ_deriv
end VarianceDTen

