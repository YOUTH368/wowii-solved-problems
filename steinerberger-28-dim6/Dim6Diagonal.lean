import Dim6Double

open Set Filter MeasureTheory intervalIntegral
open scoped Interval ENNReal
noncomputable section
namespace VarianceDSix

def upperLine (q : ℝ) (k : ℕ) (p : ℕ×ℕ) : ℂ :=
  if p.1=p.2+k then baseTerm q p.1*baseTerm q p.2 else 0

def lowerLine (q : ℝ) (k : ℕ) (p : ℕ×ℕ) : ℂ :=
  if p.2=p.1+k then baseTerm q p.1*baseTerm q p.2 else 0

theorem lowerLine_summable {q : ℝ} (hq : |q|<1) (k : ℕ) :
    Summable (lowerLine q k) := by
  have h := (baseTerm_abs_summable hq).mul_norm (baseTerm_abs_summable hq)
  apply Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h)
  intro p
  unfold lowerLine
  split_ifs
  · exact le_rfl
  · exact le_trans (by simp) (norm_nonneg _)

theorem upperLine_summable {q : ℝ} (hq : |q|<1) (k : ℕ) :
    Summable (upperLine q k) := by
  have h := (lowerLine_summable hq k).comp_injective (Equiv.prodComm ℕ ℕ).injective
  have he (p : ℕ×ℕ) : lowerLine q k ((Equiv.prodComm ℕ ℕ) p)=upperLine q k p := by
    simp [lowerLine,upperLine,mul_comm]
  change Summable (fun p : ℕ×ℕ => lowerLine q k ((Equiv.prodComm ℕ ℕ) p)) at h
  simp_rw [he] at h
  exact h

theorem lowerLine_tsum {q : ℝ} (hq : |q|<1) (k : ℕ) :
    (∑' p : ℕ×ℕ, lowerLine q k p) = ∑' j : ℕ, baseTerm q j*baseTerm q (j+k) := by
  rw [(lowerLine_summable hq k).tsum_prod]
  apply tsum_congr
  intro j
  rw [tsum_eq_single (j+k)]
  · simp [lowerLine]
  · intro b hb
    simp [lowerLine,hb]

theorem upperLine_tsum {q : ℝ} (hq : |q|<1) (k : ℕ) :
    (∑' p : ℕ×ℕ, upperLine q k p) = ∑' j : ℕ, baseTerm q j*baseTerm q (j+k) := by
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (upperLine q k)]
  simpa [lowerLine,upperLine,mul_comm] using lowerLine_tsum hq k

def centerLine (q : ℝ) (k j : ℕ) : ℂ :=
  if k ≤ j then baseTerm q (j-k)*baseTerm q (j+k) else 0

theorem centerLine_summable {q : ℝ} (hq : |q|<1) (k : ℕ) :
    Summable (centerLine q k) := by
  apply (summable_nat_add_iff k).mp
  have hinj : Function.Injective (fun j : ℕ => (j,j+2*k)) := by
    intro i j h
    exact congrArg Prod.fst h
  have h : Summable (fun j : ℕ => lowerLine q (2*k) (j,j+2*k)) :=
    (lowerLine_summable hq (2*k)).comp_injective hinj
  have he (j : ℕ) : centerLine q k (j+k) = lowerLine q (2*k) (j,j+2*k) := by
    unfold centerLine lowerLine
    simp only [le_add_self,if_true,Nat.add_sub_cancel]
    rw [show j+k+k=j+2*k by omega]
  simpa only [Function.comp_def,← he] using h

theorem centerLine_tsum {q : ℝ} (hq : |q|<1) (k : ℕ) :
    (∑' j, centerLine q k j) = ∑' j, baseTerm q j*baseTerm q (j+2*k) := by
  have h := (centerLine_summable hq k).sum_add_tsum_nat_add k
  have h0 : (∑ j ∈ Finset.range k,centerLine q k j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [centerLine,not_le_of_gt hj']
  rw [h0,zero_add] at h
  rw [← h]
  apply tsum_congr
  intro j
  unfold centerLine
  simp only [le_add_self,if_true,Nat.add_sub_cancel]
  rw [show j+k+k=j+2*k by omega]

theorem angular_double_coeff_eq {q : ℝ} (hq : |q|<1) :
    (∑' p : ℕ×ℕ, baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ)) =
      ∑' j : ℕ, (angularCoeffSix j:ℂ)*(q:ℂ)^(2*j) := by
  have he (p : ℕ×ℕ) : baseTerm q p.1 * baseTerm q p.2 * (phaseWeight ((p.1:ℤ)-p.2):ℂ) =
      lowerLine q 0 p-(2/3:ℂ)*(lowerLine q 2 p+upperLine q 2 p)+
        (1/6:ℂ)*(lowerLine q 4 p+upperLine q 4 p) := by
    rcases p with ⟨m,n⟩
    have h0 : ((m:ℤ)-n)=0 ↔ n=m+0 := by omega
    have h2 : ((m:ℤ)-n)=2 ↔ m=n+2 := by omega
    have h₂ : ((m:ℤ)-n)=-2 ↔ n=m+2 := by omega
    have h4 : ((m:ℤ)-n)=4 ↔ m=n+4 := by omega
    have h₄ : ((m:ℤ)-n)=-4 ↔ n=m+4 := by omega
    simp only [phaseWeight,lowerLine,upperLine,h0,h2,h₂,h4,h₄]
    split_ifs <;> try omega
    all_goals
      simp only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,
        Complex.ofReal_zero]
      ring
  simp_rw [he]
  rw [Summable.tsum_add ((lowerLine_summable hq 0).sub
      (((lowerLine_summable hq 2).add (upperLine_summable hq 2)).mul_left _))
      (((lowerLine_summable hq 4).add (upperLine_summable hq 4)).mul_left _),
    (lowerLine_summable hq 0).tsum_sub (((lowerLine_summable hq 2).add
      (upperLine_summable hq 2)).mul_left _),tsum_mul_left,tsum_mul_left,
    (lowerLine_summable hq 2).tsum_add (upperLine_summable hq 2),
    (lowerLine_summable hq 4).tsum_add (upperLine_summable hq 4)]
  simp_rw [lowerLine_tsum hq,upperLine_tsum hq]
  have h0 := centerLine_tsum hq 0
  have h1 := centerLine_tsum hq 1
  have h2 := centerLine_tsum hq 2
  norm_num at h0 h1 h2
  simp only [Nat.add_zero]
  rw [← h0,← h1,← h2]
  have hscalar :
      (∑' j, centerLine q 0 j) - (2/3:ℂ)*((∑' j, centerLine q 1 j)+(∑' j, centerLine q 1 j)) +
        (1/6:ℂ)*((∑' j, centerLine q 2 j)+(∑' j, centerLine q 2 j)) =
      (∑' j, (centerLine q 0 j - (4/3:ℂ)*centerLine q 1 j +(1/3:ℂ)*centerLine q 2 j)) := by
    rw [Summable.tsum_add ((centerLine_summable hq 0).sub ((centerLine_summable hq 1).mul_left _))
      ((centerLine_summable hq 2).mul_left _),
      (centerLine_summable hq 0).tsum_sub ((centerLine_summable hq 1).mul_left _),
      tsum_mul_left,tsum_mul_left]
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
  split_ifs with hj₁ hj₂ <;> try omega
  all_goals
    push_cast
    try rw [show (j-1)+(j+1)=2*j by omega]
    try rw [show (j-2)+(j+2)=2*j by omega]
    rw [show j+j=2*j by omega]
    ring

#print axioms angular_double_coeff_eq
end VarianceDSix
