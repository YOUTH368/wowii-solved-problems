import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Set
noncomputable section
namespace VarianceDEight

def radialWTerm (j : ℕ) (t : ℝ) :=
  (128/(8+2*(j:ℝ)))*((1-t^17)/17-(t^(8+2*j)-t^17)/(9-2*(j:ℝ)))

def radialJTerm (j : ℕ) (t : ℝ) := -128*(t^(2*j)-t^9)/(9-2*(j:ℝ))

def radialJDTerm (j : ℕ) (t : ℝ) :=
  -128*((2*(j:ℝ))*t^(2*j-1)-9*t^8)/(9-2*(j:ℝ))

theorem odd_denom_abs (j : ℕ) : 1 ≤ |9-2*(j:ℝ)| := by
  rcases le_or_gt j 4 with h|h
  · have hj : (j:ℝ) ≤ 4 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hj : (5:ℝ) ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem odd_denom_ne (j : ℕ) : 9-2*(j:ℝ) ≠ 0 := by
  have := odd_denom_abs j
  intro h
  rw [h,abs_zero] at this
  norm_num at this

theorem radialWTerm_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (radialWTerm j) (t^7*radialJTerm j t) t := by
  have z := hasDerivAt_id t
  have h₁ : HasDerivAt (fun x : ℝ => (1-x^17)/17) (-t^16) t := by
    convert HasDerivAt.div_const (HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 17)) 17 using 1 <;>
      first | rfl | (norm_num; ring)
  have h₂ : HasDerivAt (fun x : ℝ => (x^(8+2*j)-x^17)/(9-2*(j:ℝ)))
      (((8+2*(j:ℝ))*t^(7+2*j)-17*t^16)/(9-2*(j:ℝ))) t := by
    convert HasDerivAt.div_const (HasDerivAt.sub (z.pow (8+2*j)) (z.pow 17)) (9-2*(j:ℝ)) using 1 <;> try rfl
    have he : 8+2*j-1=7+2*j := by omega
    simp [he]
  have K := HasDerivAt.const_mul (128/(8+2*(j:ℝ))) (h₁.sub h₂)
  unfold radialWTerm radialJTerm
  convert K using 1 <;> try rfl
  rw [pow_add,show t^16=t^7*t^9 by ring]
  have hj : 0 < 8+2*(j:ℝ) := by positivity
  field_simp [hj.ne',odd_denom_ne j]
  ring

theorem radialJTerm_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (radialJTerm j) (radialJDTerm j t) t := by
  have z := hasDerivAt_id t
  have h := HasDerivAt.div_const (HasDerivAt.const_mul (-128)
    (HasDerivAt.sub (z.pow (2*j)) (z.pow 9))) (9-2*(j:ℝ))
  convert h using 1 <;> try rfl
  norm_num [radialJDTerm]

theorem radialWTerm_nonneg_le (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ radialWTerm j t ∧ radialWTerm j t ≤ 1 := by
  have hmono : AntitoneOn (radialWTerm j) (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ =>
      (radialWTerm_deriv j x).continuousAt.continuousWithinAt)
      (fun x _ => (radialWTerm_deriv j x).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    change x ∈ Ioo (0:ℝ) 1 at hx
    rw [(radialWTerm_deriv j x).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1.le _)
    unfold radialJTerm
    rcases le_or_gt j 4 with hj|hj
    · have hcast : (j:ℝ) ≤ 4 := by exact_mod_cast hj
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      have hpow : x^9 ≤ x^(2*j) := pow_le_pow_of_le_one hx.1.le hx.2.le (by omega)
      nlinarith only [hpow]
    · have hcast : (5:ℝ) ≤ j := by exact_mod_cast hj
      apply div_nonpos_of_nonneg_of_nonpos _ (by linarith)
      have hpow : x^(2*j) ≤ x^9 := pow_le_pow_of_le_one hx.1.le hx.2.le (by omega)
      nlinarith only [hpow]
  have h1 : radialWTerm j 1=0 := by norm_num [radialWTerm]
  have h0 : radialWTerm j 0=128/((8+2*(j:ℝ))*17) := by
    rw [radialWTerm,zero_pow (by decide : (17:ℕ) ≠ 0),zero_pow (by omega : 8+2*j ≠ 0)]
    rw [sub_self,zero_div,sub_zero,sub_zero,div_mul_div_comm,mul_one]
  refine ⟨h1 ▸ hmono ⟨ht₀,ht₁⟩ (by norm_num) ht₁,?_⟩
  have h := hmono (by norm_num : (0:ℝ)∈Icc 0 1) ⟨ht₀,ht₁⟩ ht₀
  rw [h0] at h
  apply h.trans
  have hden : 0 < (8+2*(j:ℝ))*17 := by positivity
  apply (div_le_one hden).mpr
  linarith [show (0:ℝ) ≤ j by positivity]

theorem radialJTerm_bound (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJTerm j t| ≤ 128 := by
  unfold radialJTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤128)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hd : |t^(2*j)-t^9|≤1 := abs_le.mpr ⟨by linarith [(hp (2*j)).1,(hp 9).2],
    by linarith [(hp (2*j)).2,(hp 9).1]⟩
  apply (div_le_iff₀ (by linarith : 0 < |9-2*(j:ℝ)|)).mpr
  linarith only [hn,hd]

theorem radialJDTerm_bound (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJDTerm j t| ≤ 2432 := by
  have hcoef : 2*(j:ℝ)+9 ≤ 19*|9-2*(j:ℝ)| := by
    rcases le_or_gt j 4 with h|h
    · have hj : (j:ℝ) ≤ 4 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hj : (5:ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
  unfold radialJDTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤128)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hA : |2*(j:ℝ)*t^(2*j-1)| ≤ 2*j := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hp _).2
  have hB : |9*t^8|≤9 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num) (hp _).2
  have hC := (abs_sub _ _).trans (add_le_add hA hB)
  apply (div_le_iff₀ (by linarith : 0 < |9-2*(j:ℝ)|)).mpr
  linarith only [hcoef,hC]

theorem radialJDTerm_tail_bound (j : ℕ) (hj : 16 ≤ j) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJDTerm j t| ≤ 256 := by
  have hcoef : 2*(j:ℝ)+9 ≤ 2*|9-2*(j:ℝ)| := by
    have hj' : (16:ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_of_nonpos (by linarith)]
    linarith
  unfold radialJDTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤128)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hA : |2*(j:ℝ)*t^(2*j-1)| ≤ 2*j := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hp _).2
  have hB : |9*t^8|≤9 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num) (hp _).2
  have hC := (abs_sub _ _).trans (add_le_add hA hB)
  apply (div_le_iff₀ (by linarith : 0 < |9-2*(j:ℝ)|)).mpr
  linarith only [hcoef,hC]


#print axioms radialJDTerm_tail_bound
#print axioms radialWTerm_deriv
#print axioms radialJTerm_deriv
#print axioms radialWTerm_nonneg_le
#print axioms radialJTerm_bound
#print axioms radialJDTerm_bound
end VarianceDEight

