/- SPDX-License-Identifier: MIT -/
import PrefixArithmetic
namespace PrimeExtremal
open Finset BooleanMeasure PrimeIndex PrimeSupportCounts
variable (P:Finset ℕ)

def deficitValues := (Icc 1 P.card).image (deficit P)
theorem deficitValues_nonempty (hP:P.Nonempty) : (deficitValues P).Nonempty :=
  ⟨deficit P 1,mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_refl _,card_pos.mpr hP⟩,rfl⟩⟩
def minDeficit (hP:P.Nonempty) := (deficitValues P).min' (deficitValues_nonempty P hP)

theorem prefix_deficit_totient (hp:∀p∈P,p.Prime) (j:ℕ) :
    deficit P j=prodP (P\primePrefix P j)*((prodP (primePrefix P j)).totient-1) := by
  rw [deficit,prod_totient (fun p hp'=>hp p (prefix_subset P j hp'))]

theorem prefix_product_quotient (hp:∀p∈P,p.Prime) (j:ℕ) :
    prodP P / prodP (primePrefix P j) = prodP (P\primePrefix P j) := by
  have h:=product_split (prefix_subset P j)
  rw [←h,Nat.mul_comm,Nat.mul_div_cancel _ (prod_pos (fun p hp'=>hp p (prefix_subset P j hp')))]

theorem explicit_lambda (hp:∀p∈P,3≤p) (hP:P.Nonempty) :
    Lambda P hP=prodP P-minDeficit P hP := by
  obtain ⟨j,hj,hjn,he⟩:=coeff_attained P hP
  have hd : minDeficit P hP≤deficit P j := min'_le _ _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,hjn⟩,rfl⟩)
  have h1 := candidate_formula P hp hj hjn
  have hle : Lambda P hP≤prodP P-minDeficit P hP:=by omega
  obtain ⟨i,hi,hei⟩:=mem_image.mp (min'_mem _ (deficitValues_nonempty P hP))
  have h2:=candidate_formula P hp (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have hmax : candidate P i≤Lambda P hP:=le_max' _ _ (mem_image.mpr ⟨i,hi,rfl⟩)
  change deficit P i=minDeficit P hP at hei
  rw [h2,hei] at hmax
  exact le_antisymm hle hmax

#print axioms prefix_deficit_totient
#print axioms prefix_product_quotient
#print axioms explicit_lambda
end PrimeExtremal
