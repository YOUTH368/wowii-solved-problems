/- SPDX-License-Identifier: MIT -/
import PrimeExtremal
namespace PrimeExtremal
open Finset BooleanMeasure PrimeIndex
variable (P:Finset ℕ)

theorem prefix_low_product (hp:∀p∈P,3≤p) (S:Cube P.card) :
    (PrimeSupportCounts.prodP (decode P S):ℚ) * (∏ i∈S,bias P i)=1 := by
  rw [prod_idx,←prod_mul_distrib]
  apply prod_eq_one
  intro i _
  have hpos : (0:ℚ) < idx P i:=by exact_mod_cast (show 0 < idx P i from (lt_of_lt_of_le (by decide : 0 < 3) (hp _ (idx_mem P i))))
  unfold bias
  field_simp

theorem prefix_high_product (hp:∀p∈P,3≤p) (S:Cube P.card) :
    (PrimeSupportCounts.prodP (decode P S):ℚ) * (∏ i∈S,complementBias (bias P) i)
      = (∏ p∈decode P S,(p-1):ℕ) := by
  rw [prod_idx,←prod_mul_distrib]
  simp only [decode,Nat.cast_prod,prod_map]
  apply prod_congr rfl
  intro i _
  have hp1:=hp _ (idx_mem P i)
  have hpos : (0:ℚ) < idx P i:=by exact_mod_cast (show 0 < idx P i by omega)
  change (idx P i:ℚ)*(1-bias P i)=((idx P i-1:ℕ):ℚ)
  rw [Nat.cast_sub (by omega),Nat.cast_one,bias]
  field_simp

def deficit (j:ℕ) : ℕ := PrimeSupportCounts.prodP (P\primePrefix P j)*
    ((∏ p∈primePrefix P j,(p-1))-1)

theorem candidate_formula (hp:∀p∈P,3≤p) {j:ℕ} (hj:0<j) (hjn:j≤P.card) :
    candidate P j=PrimeSupportCounts.prodP P - deficit P j := by
  let S:=initialSegment P.card j
  let M:=PrimeSupportCounts.prodP P
  let A:=PrimeSupportCounts.prodP (decode P S)
  let B:=PrimeSupportCounts.prodP (P\decode P S)
  let phi:ℕ:=∏ p∈decode P S,(p-1)
  have hM:A*B=M:=PrimeSupportCounts.product_split (decode_subset P S)
  have hphi:1≤phi:=by
    apply Nat.succ_le_of_lt
    apply prod_pos
    intro p hp'
    have :=hp _ (decode_subset P S hp')
    omega
  have hl:=prefix_low_product P hp S
  have hh:=prefix_high_product P hp S
  change (A:ℚ)*(∏ i∈S,bias P i)=1 at hl
  change (A:ℚ)*(∏ i∈S,complementBias (bias P) i)=(phi:ℚ) at hh
  have hcast : (M:ℚ)=(A:ℚ)*(B:ℚ):=by exact_mod_cast hM.symm
  have hc:=candidate_normalized P hp hj hjn
  change (candidate P j:ℚ) = (M:ℚ)*(1-andGap (bias P) (complementBias (bias P)) S) at hc
  have hsum : (candidate P j:ℚ)+(B:ℚ)*((phi:ℚ)-1)=(M:ℚ):=by
    rw [hc,hcast]
    unfold andGap
    linear_combination -(B:ℚ)*hh+(B:ℚ)*hl
  have hsum' : candidate P j+B*(phi-1)=M :=by
    exact_mod_cast (show (candidate P j:ℚ)+(B:ℚ)*((phi-1:ℕ):ℚ)=(M:ℚ) from by
      rw [Nat.cast_sub hphi,Nat.cast_one]
      exact hsum)
  change candidate P j=M-B*(phi-1)
  omega

#print axioms prefix_low_product
#print axioms prefix_high_product
#print axioms candidate_formula
end PrimeExtremal
