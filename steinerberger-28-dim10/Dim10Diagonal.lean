import Dim10Double
import Dim10Coeffs
import Dim6Diagonal

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDTen
open VarianceDSix (baseTerm binCoeff lowerLine upperLine lowerLine_summable upperLine_summable
  lowerLine_tsum upperLine_tsum centerLine centerLine_tsum centerLine_summable)

set_option maxHeartbeats 4000000 in
theorem angular_double_coeff_eq {q : ℝ} (hq : |q|<1) :
    (∑' p : ℕ×ℕ, baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ)) =
      ∑' j : ℕ, (angularCoeffTen j:ℂ)*(q:ℂ)^(2*j) := by
  have he (p : ℕ×ℕ) : baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ) =
      lowerLine q 0 p - (4/5:ℂ)*(lowerLine q 2 p+upperLine q 2 p)
         + (2/5:ℂ)*(lowerLine q 4 p+upperLine q 4 p)
         - (4/35:ℂ)*(lowerLine q 6 p+upperLine q 6 p)
         + (1/70:ℂ)*(lowerLine q 8 p+upperLine q 8 p) := by
    rcases p with ⟨m,n⟩
    have h0 : ((m:ℤ)-n)=0 ↔ n=m+0 := by omega
    have h2 : ((m:ℤ)-n)=2 ↔ m=n+2 := by omega
    have hn2 : ((m:ℤ)-n)=-2 ↔ n=m+2 := by omega
    have h4 : ((m:ℤ)-n)=4 ↔ m=n+4 := by omega
    have hn4 : ((m:ℤ)-n)=-4 ↔ n=m+4 := by omega
    have h6 : ((m:ℤ)-n)=6 ↔ m=n+6 := by omega
    have hn6 : ((m:ℤ)-n)=-6 ↔ n=m+6 := by omega
    have h8 : ((m:ℤ)-n)=8 ↔ m=n+8 := by omega
    have hn8 : ((m:ℤ)-n)=-8 ↔ n=m+8 := by omega
    simp only [phaseWeight,lowerLine,upperLine,h0,h2,hn2,h4,hn4,h6,hn6,h8,hn8]
    split_ifs <;> try omega
    all_goals
      simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,
        Complex.ofReal_zero]
      ring
  simp_rw [he]
  have a0 := lowerLine_summable hq 0
  have a1 := (lowerLine_summable hq 2).add (upperLine_summable hq 2)
  have a2 := (lowerLine_summable hq 4).add (upperLine_summable hq 4)
  have a3 := (lowerLine_summable hq 6).add (upperLine_summable hq 6)
  have a4 := (lowerLine_summable hq 8).add (upperLine_summable hq 8)
  rw [(((a0.sub (a1.mul_left _)).add (a2.mul_left _)).sub (a3.mul_left _)).tsum_add (a4.mul_left _),
    ((a0.sub (a1.mul_left _)).add (a2.mul_left _)).tsum_sub (a3.mul_left _),
    (a0.sub (a1.mul_left _)).tsum_add (a2.mul_left _),
    a0.tsum_sub (a1.mul_left _),
    tsum_mul_left,tsum_mul_left,tsum_mul_left,tsum_mul_left,
    (lowerLine_summable hq 2).tsum_add (upperLine_summable hq 2),
    (lowerLine_summable hq 4).tsum_add (upperLine_summable hq 4),
    (lowerLine_summable hq 6).tsum_add (upperLine_summable hq 6),
    (lowerLine_summable hq 8).tsum_add (upperLine_summable hq 8)]
  simp_rw [lowerLine_tsum hq,upperLine_tsum hq]
  have h0 := centerLine_tsum hq 0
  have h1 := centerLine_tsum hq 1
  have h2 := centerLine_tsum hq 2
  have h3 := centerLine_tsum hq 3
  have h4 := centerLine_tsum hq 4
  norm_num at h0 h1 h2 h3 h4
  simp only [Nat.add_zero]
  rw [← h0,← h1,← h2,← h3,← h4]
  have hscalar :
      (∑' j, centerLine q 0 j) - (4/5:ℂ)*((∑' i, centerLine q 1 i)+(∑' i, centerLine q 1 i))
         + (2/5:ℂ)*((∑' i, centerLine q 2 i)+(∑' i, centerLine q 2 i))
         - (4/35:ℂ)*((∑' i, centerLine q 3 i)+(∑' i, centerLine q 3 i))
         + (1/70:ℂ)*((∑' i, centerLine q 4 i)+(∑' i, centerLine q 4 i)) =
      (∑' j, (centerLine q 0 j - (8/5:ℂ)*centerLine q 1 j
         + (4/5:ℂ)*centerLine q 2 j
         - (8/35:ℂ)*centerLine q 3 j
         + (2/70:ℂ)*centerLine q 4 j)) := by
    have c0 := centerLine_summable hq 0
    have c1 := centerLine_summable hq 1
    have c2 := centerLine_summable hq 2
    have c3 := centerLine_summable hq 3
    have c4 := centerLine_summable hq 4
    rw [(((c0.sub (c1.mul_left _)).add (c2.mul_left _)).sub (c3.mul_left _)).tsum_add (c4.mul_left _),
      ((c0.sub (c1.mul_left _)).add (c2.mul_left _)).tsum_sub (c3.mul_left _),
      (c0.sub (c1.mul_left _)).tsum_add (c2.mul_left _),
      c0.tsum_sub (c1.mul_left _),
      tsum_mul_left,tsum_mul_left,tsum_mul_left,tsum_mul_left]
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
  split_ifs with hj₁ hj₂ hj₃ hj₄ <;> try omega
  all_goals
    push_cast
    try rw [show (j-1)+(j+1)=2*j by omega]
    try rw [show (j-2)+(j+2)=2*j by omega]
    try rw [show (j-3)+(j+3)=2*j by omega]
    try rw [show (j-4)+(j+4)=2*j by omega]
    rw [show j+j=2*j by omega]
    ring

#print axioms angular_double_coeff_eq
end VarianceDTen
