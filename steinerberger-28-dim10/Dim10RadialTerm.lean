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
namespace VarianceDTen

def radialWTerm (j : ℕ) (t : ℝ) :=
  (200/(10+2*(j:ℝ)))*((1-t^21)/21-(t^(10+2*j)-t^21)/(11-2*(j:ℝ)))

def radialJTerm (j : ℕ) (t : ℝ) := -200*(t^(2*j)-t^11)/(11-2*(j:ℝ))

def radialJDTerm (j : ℕ) (t : ℝ) :=
  -200*((2*(j:ℝ))*t^(2*j-1)-11*t^10)/(11-2*(j:ℝ))

theorem odd_denom_abs (j : ℕ) : 1 ≤ |11-2*(j:ℝ)| := by
  rcases le_or_gt j 5 with h|h
  · have hj : (j:ℝ) ≤ 5 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hj : (6:ℝ) ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem odd_denom_ne (j : ℕ) : 11-2*(j:ℝ) ≠ 0 := by
  have := odd_denom_abs j
  intro h
  rw [h,abs_zero] at this
  norm_num at this

theorem radialWTerm_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (radialWTerm j) (t^9*radialJTerm j t) t := by
  have z := hasDerivAt_id t
  have h₁ : HasDerivAt (fun x : ℝ => (1-x^21)/21) (-t^20) t := by
    convert HasDerivAt.div_const (HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 21)) 21 using 1 <;>
      first | rfl | (norm_num; ring)
  have h₂ : HasDerivAt (fun x : ℝ => (x^(10+2*j)-x^21)/(11-2*(j:ℝ)))
      (((10+2*(j:ℝ))*t^(9+2*j)-21*t^20)/(11-2*(j:ℝ))) t := by
    convert HasDerivAt.div_const (HasDerivAt.sub (z.pow (10+2*j)) (z.pow 21)) (11-2*(j:ℝ)) using 1 <;> try rfl
    have he : 10+2*j-1=9+2*j := by omega
    simp [he]
  have K := HasDerivAt.const_mul (200/(10+2*(j:ℝ))) (h₁.sub h₂)
  unfold radialWTerm radialJTerm
  convert K using 1 <;> try rfl
  rw [pow_add,show t^20=t^9*t^11 by ring]
  have hj : 0 < 10+2*(j:ℝ) := by positivity
  field_simp [hj.ne',odd_denom_ne j]
  ring

theorem radialJTerm_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (radialJTerm j) (radialJDTerm j t) t := by
  have z := hasDerivAt_id t
  have h := HasDerivAt.div_const (HasDerivAt.const_mul (-200)
    (HasDerivAt.sub (z.pow (2*j)) (z.pow 11))) (11-2*(j:ℝ))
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
    rcases le_or_gt j 5 with hj|hj
    · have hcast : (j:ℝ) ≤ 5 := by exact_mod_cast hj
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      have hpow : x^11 ≤ x^(2*j) := pow_le_pow_of_le_one hx.1.le hx.2.le (by omega)
      nlinarith only [hpow]
    · have hcast : (6:ℝ) ≤ j := by exact_mod_cast hj
      apply div_nonpos_of_nonneg_of_nonpos _ (by linarith)
      have hpow : x^(2*j) ≤ x^11 := pow_le_pow_of_le_one hx.1.le hx.2.le (by omega)
      nlinarith only [hpow]
  have h1 : radialWTerm j 1=0 := by norm_num [radialWTerm]
  have h0 : radialWTerm j 0=200/((10+2*(j:ℝ))*21) := by
    rw [radialWTerm,zero_pow (by decide : (21:ℕ) ≠ 0),zero_pow (by omega : 10+2*j ≠ 0)]
    rw [sub_self,zero_div,sub_zero,sub_zero,div_mul_div_comm,mul_one]
  refine ⟨h1 ▸ hmono ⟨ht₀,ht₁⟩ (by norm_num) ht₁,?_⟩
  have h := hmono (by norm_num : (0:ℝ)∈Icc 0 1) ⟨ht₀,ht₁⟩ ht₀
  rw [h0] at h
  apply h.trans
  have hden : 0 < (10+2*(j:ℝ))*21 := by positivity
  apply (div_le_one hden).mpr
  linarith [show (0:ℝ) ≤ j by positivity]

theorem radialJTerm_bound (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJTerm j t| ≤ 200 := by
  unfold radialJTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤200)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hd : |t^(2*j)-t^11|≤1 := abs_le.mpr ⟨by linarith [(hp (2*j)).1,(hp 11).2],
    by linarith [(hp (2*j)).2,(hp 11).1]⟩
  apply (div_le_iff₀ (by linarith : 0 < |11-2*(j:ℝ)|)).mpr
  linarith only [hn,hd]

theorem radialJDTerm_bound (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJDTerm j t| ≤ 4600 := by
  have hcoef : 2*(j:ℝ)+11 ≤ 23*|11-2*(j:ℝ)| := by
    rcases le_or_gt j 5 with h|h
    · have hj : (j:ℝ) ≤ 5 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hj : (6:ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
  unfold radialJDTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤200)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hA : |2*(j:ℝ)*t^(2*j-1)| ≤ 2*j := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hp _).2
  have hB : |11*t^10|≤11 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num) (hp _).2
  have hC := (abs_sub _ _).trans (add_le_add hA hB)
  apply (div_le_iff₀ (by linarith : 0 < |11-2*(j:ℝ)|)).mpr
  linarith only [hcoef,hC]

theorem radialJDTerm_tail_bound (j : ℕ) (hj : 25 ≤ j) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJDTerm j t| ≤ 400 := by
  have hcoef : 2*(j:ℝ)+11 ≤ 2*|11-2*(j:ℝ)| := by
    have hj' : (25:ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_of_nonpos (by linarith)]
    linarith
  unfold radialJDTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤200)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hA : |2*(j:ℝ)*t^(2*j-1)| ≤ 2*j := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hp _).2
  have hB : |11*t^10|≤11 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num) (hp _).2
  have hC := (abs_sub _ _).trans (add_le_add hA hB)
  apply (div_le_iff₀ (by linarith : 0 < |11-2*(j:ℝ)|)).mpr
  linarith only [hcoef,hC]


#print axioms radialJDTerm_tail_bound
#print axioms radialWTerm_deriv
#print axioms radialJTerm_deriv
#print axioms radialWTerm_nonneg_le
#print axioms radialJTerm_bound
#print axioms radialJDTerm_bound
end VarianceDTen

