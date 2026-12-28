/- SPDX-License-Identifier: MIT -/
import PrimeIndex
import SupportExtremal
namespace PrimeIndex
open Finset BooleanMeasure
open scoped BigOperators
variable (P : Finset ℕ)

theorem decode_sdiff (S : Cube P.card) :
    P \ decode P S = decode P (univ \ S) := by
  unfold decode
  rw [Finset.map_sdiff]
  exact congrArg (fun T=> T \ map (idx P).toEmbedding S) (idx_univ P).symm

theorem prod_idx (S : Cube P.card) :
    (PrimeSupportCounts.prodP (decode P S) : ℚ) = ∏ i∈S,(idx P i:ℚ) := by
  simp [PrimeSupportCounts.prodP,decode,prod_map]

theorem weight_idx (hp:∀p∈P,3≤p) (S:Cube P.card) :
    (PrimeSupportCounts.weight P (decode P S):ℚ) =
      ∏ i∈univ\S,((idx P i:ℚ)-1) := by
  unfold PrimeSupportCounts.weight
  rw [decode_sdiff P]
  simp only [decode,Nat.cast_prod,prod_map]
  apply prod_congr rfl
  intro i _
  change ((idx P i-1:ℕ):ℚ)=(idx P i:ℚ)-1
  rw [Nat.cast_sub (by have :=hp _ (idx_mem P i); omega),Nat.cast_one]

theorem normalized_weight (hp:∀p∈P,3≤p) (S:Cube P.card) :
    (PrimeSupportCounts.prodP P:ℚ)*BooleanMeasure.weight (bias P) S =
      (PrimeSupportCounts.weight P (decode P S):ℚ) := by
  have hprod : (PrimeSupportCounts.prodP P:ℚ)=∏ i:Fin P.card,(idx P i:ℚ) := by
    simpa only [idx_univ] using prod_idx P univ
  rw [hprod,BooleanMeasure.weight,←prod_mul_distrib,weight_idx P hp]
  -- Split the product using the complement indicator.
  have hsplit : (∏ i:Fin P.card, (idx P i:ℚ)*(if i∈S then bias P i else 1-bias P i)) =
      ∏ i∈univ\S,((idx P i:ℚ)-1) := by
    have hprod' := prod_sdiff (f:=fun i:Fin P.card=>(idx P i:ℚ)*(if i∈S then bias P i else 1-bias P i)) (subset_univ S)
    rw [←hprod']
    have hS : (∏ i∈S,(idx P i:ℚ)*(if i∈S then bias P i else 1-bias P i))=1:=by
      apply prod_eq_one
      intro i hi
      have hpos : (0:ℚ) < idx P i:=by exact_mod_cast (show 0 < idx P i from (lt_of_lt_of_le (by decide : 0 < 3) (hp _ (idx_mem P i))))
      rw [if_pos hi,bias]
      field_simp
    rw [hS,mul_one]
    apply prod_congr rfl
    intro i hi
    rw [if_neg (mem_sdiff.mp hi).2,bias]
    have hpos : (0:ℚ) < idx P i:=by exact_mod_cast (show 0 < idx P i from (lt_of_lt_of_le (by decide : 0 < 3) (hp _ (idx_mem P i))))
    field_simp
  exact hsplit

theorem normalized_family (hp:∀p∈P,3≤p) (T:Finset (Finset ℕ))
    (hT:∀A∈T,A⊆P) :
    (PrimeSupportCounts.prodP P:ℚ)*mu (bias P) (familyEncode P T) =
      (∑ A∈T,PrimeSupportCounts.weight P A:ℕ) := by
  rw [mu,mul_sum,familyEncode,sum_image]
  · push_cast
    apply sum_congr rfl
    intro A ha
    rw [normalized_weight P hp,decode_encode P (hT A ha)]
  · intro A ha B hb he
    exact encode_inj P (hT A ha) (hT B hb) he

#print axioms decode_sdiff
#print axioms prod_idx
#print axioms weight_idx
#print axioms normalized_weight
#print axioms normalized_family
end PrimeIndex
