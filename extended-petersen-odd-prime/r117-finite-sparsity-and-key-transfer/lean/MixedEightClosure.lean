/- SPDX-License-Identifier: MIT -/
import MixedEightAntiConcentration

namespace MixedEightClosure
open Finset BigOperators MixedEightWindows MixedEightAntiConcentration
variable {R : Type*} [Ring R]

theorem base_sum_zero (c : Fin 4→Bool) (x : Fin 4→R) :
    ∑ j : Fin 8,(sign c j:R)*x (role j)=0 := by
  rw [←sum_fiberwise univ role (fun j=>(sign c j:R)*x (role j))]
  apply sum_eq_zero
  intro r _
  calc
    _ = ∑ j∈(univ : Finset (Fin 8)).filter (fun j=>role j=r),(sign c j:R)*x r := by
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]
    _ = (∑ j∈(univ : Finset (Fin 8)).filter (fun j=>role j=r),(sign c j:R))*x r := by rw [sum_mul]
    _ = 0 := by rw [←Int.cast_sum,role_sign_sum,Int.cast_zero,zero_mul]

theorem offset_sum_zero (c : Fin 4→Bool) :
    ∑ j : Fin 8,(sign c j:R)*(offset c j:R)=0 := by
  have h : ((∑ j : Fin 8,sign c j*offset c j:ℤ):R)=0 := by rw [offset_sign_sum,Int.cast_zero]
  push_cast at h
  exact h

/-- Every orientation assignment and every choice of lower lengths closes
the signed eight-step walk. Distinct vertices are a separate requirement. -/
theorem step_sum_zero (c : Fin 4→Bool) (x : Fin 4→R) :
    ∑ j : Fin 8,step c x j=0 := by
  simp only [step,mul_add,sum_add_distrib,base_sum_zero,offset_sum_zero,zero_add]

#print axioms base_sum_zero
#print axioms offset_sum_zero
#print axioms step_sum_zero
end MixedEightClosure
