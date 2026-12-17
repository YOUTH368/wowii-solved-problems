import Dim8Double
import Dim8Coeffs
import Dim6Diagonal

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDEight
open VarianceDSix (baseTerm binCoeff lowerLine upperLine lowerLine_summable upperLine_summable
  lowerLine_tsum upperLine_tsum centerLine centerLine_tsum centerLine_summable)

set_option maxHeartbeats 2000000 in
theorem angular_double_coeff_eq {q : ℝ} (hq : |q|<1) :
    (∑' p : ℕ×ℕ, baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ)) =
      ∑' j : ℕ, (angularCoeffEight j:ℂ)*(q:ℂ)^(2*j) := by
  have he (p : ℕ×ℕ) : baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ) =
      lowerLine q 0 p-(3/4:ℂ)*(lowerLine q 2 p+upperLine q 2 p)+
        (3/10:ℂ)*(lowerLine q 4 p+upperLine q 4 p)-
        (1/20:ℂ)*(lowerLine q 6 p+upperLine q 6 p) := by
    rcases p with ⟨m,n⟩
    have h0 : ((m:ℤ)-n)=0 ↔ n=m+0 := by omega
    have h2 : ((m:ℤ)-n)=2 ↔ m=n+2 := by omega
    have h₂ : ((m:ℤ)-n)=-2 ↔ n=m+2 := by omega
    have h4 : ((m:ℤ)-n)=4 ↔ m=n+4 := by omega
    have h₄ : ((m:ℤ)-n)=-4 ↔ n=m+4 := by omega
    have h6 : ((m:ℤ)-n)=6 ↔ m=n+6 := by omega
    have h₆ : ((m:ℤ)-n)=-6 ↔ n=m+6 := by omega
    simp only [phaseWeight,lowerLine,upperLine,h0,h2,h₂,h4,h₄,h6,h₆]
    split_ifs <;> try omega
    all_goals
      simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,
        Complex.ofReal_zero]
      ring
  simp_rw [he]
  have a0 := lowerLine_summable hq 0
  have a2 := (lowerLine_summable hq 2).add (upperLine_summable hq 2)
  have a4 := (lowerLine_summable hq 4).add (upperLine_summable hq 4)
  have a6 := (lowerLine_summable hq 6).add (upperLine_summable hq 6)
  rw [((a0.sub (a2.mul_left _)).add (a4.mul_left _)).tsum_sub (a6.mul_left _),
    (a0.sub (a2.mul_left _)).tsum_add (a4.mul_left _),a0.tsum_sub (a2.mul_left _),
    tsum_mul_left,tsum_mul_left,tsum_mul_left,
    (lowerLine_summable hq 2).tsum_add (upperLine_summable hq 2),
    (lowerLine_summable hq 4).tsum_add (upperLine_summable hq 4),
    (lowerLine_summable hq 6).tsum_add (upperLine_summable hq 6)]
  simp_rw [lowerLine_tsum hq,upperLine_tsum hq]
  have h0 := centerLine_tsum hq 0
  have h1 := centerLine_tsum hq 1
  have h2 := centerLine_tsum hq 2
  have h3 := centerLine_tsum hq 3
  norm_num at h0 h1 h2 h3
  simp only [Nat.add_zero]
  rw [← h0,← h1,← h2,← h3]
  have hscalar :
      (∑' j, centerLine q 0 j) - (3/4:ℂ)*((∑' j, centerLine q 1 j)+(∑' j, centerLine q 1 j)) +
        (3/10:ℂ)*((∑' j, centerLine q 2 j)+(∑' j, centerLine q 2 j)) -
        (1/20:ℂ)*((∑' j, centerLine q 3 j)+(∑' j, centerLine q 3 j)) =
      (∑' j, (centerLine q 0 j - (3/2:ℂ)*centerLine q 1 j +(3/5:ℂ)*centerLine q 2 j -
        (1/10:ℂ)*centerLine q 3 j)) := by
    have c0 := centerLine_summable hq 0
    have c1 := centerLine_summable hq 1
    have c2 := centerLine_summable hq 2
    have c3 := centerLine_summable hq 3
    rw [((c0.sub (c1.mul_left _)).add (c2.mul_left _)).tsum_sub (c3.mul_left _),
      (c0.sub (c1.mul_left _)).tsum_add (c2.mul_left _),
      c0.tsum_sub (c1.mul_left _),tsum_mul_left,tsum_mul_left,tsum_mul_left]
    ring
  rw [hscalar]
  apply tsum_congr
  intro j
  rw [← rawAngularCoeff_eq]
  unfold rawAngularCoeff centerLine
  simp only [zero_le,Nat.sub_zero,Nat.add_zero,if_true]
  have prod (a b : ℕ) : baseTerm q a*baseTerm q b =
      (binCoeff a:ℂ)*(binCoeff b:ℂ)*(q:ℂ)^(a+b) := by
    unfold baseTerm
    rw [pow_add]
    ring
  simp only [prod]
  split_ifs with hj₁ hj₂ hj₃ <;> try omega
  all_goals
    push_cast
    try rw [show (j-1)+(j+1)=2*j by omega]
    try rw [show (j-2)+(j+2)=2*j by omega]
    try rw [show (j-3)+(j+3)=2*j by omega]
    rw [show j+j=2*j by omega]
    ring

#print axioms angular_double_coeff_eq
end VarianceDEight
