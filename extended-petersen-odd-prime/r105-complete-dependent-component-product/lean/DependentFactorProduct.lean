/- SPDX-License-Identifier: MIT -/
import DependentBadInventory
namespace DependentFactorProduct
open Finset

variable {α : Type*}
def p2 (d : α→ℕ) (e : α→Bool) (r : α) : ℕ := if e r then if d r=0 then 1 else 0 else d r
def p3 (d : α→ℕ) (e : α→Bool) (r : α) : ℕ := if e r=true ∧ d r=1 then 1 else 0
def p5 (d : α→ℕ) (e : α→Bool) (r : α) : ℕ := if e r=true ∧ d r=2 then 1 else 0
def p0 (d : α→ℕ) (e : α→Bool) (r : α) : ℕ := if e r=true ∧ d r=0 then 1 else 0

theorem local_factor (d : α→ℕ) (e : α→Bool) (r : α) (hd : d r≤2) :
    2^(d r)+(if e r then 1 else 0)=2^(p2 d e r)*3^(p3 d e r)*5^(p5 d e r) := by
  have hh : d r=0 ∨ d r=1 ∨ d r=2 := by omega
  rcases hh with hh|hh|hh <;> cases he : e r <;> simp [p2,p3,p5,hh,he]

theorem local_exponent (d : α→ℕ) (e : α→Bool) (r : α) (hd : d r≤2) :
    p2 d e r + p3 d e r + 2*p5 d e r=d r+p0 d e r := by
  have hh : d r=0 ∨ d r=1 ∨ d r=2 := by omega
  rcases hh with hh|hh|hh <;> cases he : e r <;> simp [p2,p3,p5,p0,hh,he]

theorem sum_p3 (R : Finset α) (d : α→ℕ) (e : α→Bool) :
    ∑ r∈R,p3 d e r = (R.filter (fun r=>e r=true ∧ d r=1)).card := by
  rw [card_eq_sum_ones,sum_filter]
  rfl

theorem sum_p5 (R : Finset α) (d : α→ℕ) (e : α→Bool) :
    ∑ r∈R,p5 d e r = (R.filter (fun r=>e r=true ∧ d r=2)).card := by
  rw [card_eq_sum_ones,sum_filter]
  rfl

theorem sum_p0 (R : Finset α) (d : α→ℕ) (e : α→Bool) :
    ∑ r∈R,p0 d e r = (R.filter (fun r=>e r=true ∧ d r=0)).card := by
  rw [card_eq_sum_ones,sum_filter]
  rfl

theorem closed_product (R : Finset α) (d : α→ℕ) (e : α→Bool) (hd : ∀ r∈R,d r≤2) :
    (∏ r∈R,(2^(d r)+(if e r then 1 else 0))) =
      2^((∑ r∈R,d r)+(R.filter (fun r=>e r=true ∧ d r=0)).card
        -(R.filter (fun r=>e r=true ∧ d r=1)).card
        -2*(R.filter (fun r=>e r=true ∧ d r=2)).card) *
      3^((R.filter (fun r=>e r=true ∧ d r=1)).card) *
      5^((R.filter (fun r=>e r=true ∧ d r=2)).card) := by
  have he : ∑ r∈R,(p2 d e r+p3 d e r+2*p5 d e r)=∑ r∈R,(d r+p0 d e r) :=
    sum_congr rfl (fun r hr=>local_exponent d e r (hd r hr))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_add_distrib,sum_p0,sum_p3,sum_p5] at he
  have hex : ∑ r∈R,p2 d e r = (∑ r∈R,d r)+(R.filter (fun r=>e r=true ∧ d r=0)).card
        -(R.filter (fun r=>e r=true ∧ d r=1)).card
        -2*(R.filter (fun r=>e r=true ∧ d r=2)).card := by omega
  calc
    _ = ∏ r∈R,(2^(p2 d e r)*3^(p3 d e r)*5^(p5 d e r)) :=
      prod_congr rfl (fun r hr=>local_factor d e r (hd r hr))
    _ = _ := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hex,sum_p3,sum_p5]

#print axioms local_factor
#print axioms local_exponent
#print axioms sum_p3
#print axioms sum_p5
#print axioms sum_p0
#print axioms closed_product
end DependentFactorProduct
