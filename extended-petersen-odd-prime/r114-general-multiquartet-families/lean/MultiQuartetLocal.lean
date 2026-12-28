/- SPDX-License-Identifier: MIT -/
import SmallQuartet

namespace MultiQuartetLocal
open Finset SmallQuartet

def qVertex (z : ℤ) (c : Fin 6) (i : Fin 4) : ℤ :=
 (![![4*z+5,8*z+7,4*z+3,0],![4*z+5,8*z+7,4*z+4,0],![1,4*z+3,0,4*z+5],
    ![8*z+7,4*z+3,0,4*z+5],![8*z+7,4*z+4,0,4*z+5],![4*z+3,0,4*z+5,1]] : Fin 6→Fin 4→ℤ) c i

def qLength (z : ℤ) (c : Fin 6) (i : Fin 4) : ℤ := 4*z+SmallQuartet.qLength c i

theorem qVertex_bound (z : ℤ) (hz:0≤z) (c:Fin 6) (i:Fin 4) :
    0≤qVertex z c i ∧ qVertex z c i≤8*z+7 := by
  fin_cases c <;> fin_cases i <;> norm_num [qVertex,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> omega

set_option maxHeartbeats 1000000 in
theorem qVertex_inj (z : ℤ) (hz:0≤z) (c:Fin 6) (i j:Fin 4) : qVertex z c i=qVertex z c j → i=j := by
  fin_cases c <;> fin_cases i <;> fin_cases j
  · intro _; rfl
  · intro he; change (4*z+5)=(8*z+7) at he; omega
  · intro he; change (4*z+5)=(4*z+3) at he; omega
  · intro he; change (4*z+5)=(0) at he; omega
  · intro he; change (8*z+7)=(4*z+5) at he; omega
  · intro _; rfl
  · intro he; change (8*z+7)=(4*z+3) at he; omega
  · intro he; change (8*z+7)=(0) at he; omega
  · intro he; change (4*z+3)=(4*z+5) at he; omega
  · intro he; change (4*z+3)=(8*z+7) at he; omega
  · intro _; rfl
  · intro he; change (4*z+3)=(0) at he; omega
  · intro he; change (0)=(4*z+5) at he; omega
  · intro he; change (0)=(8*z+7) at he; omega
  · intro he; change (0)=(4*z+3) at he; omega
  · intro _; rfl
  · intro _; rfl
  · intro he; change (4*z+5)=(8*z+7) at he; omega
  · intro he; change (4*z+5)=(4*z+4) at he; omega
  · intro he; change (4*z+5)=(0) at he; omega
  · intro he; change (8*z+7)=(4*z+5) at he; omega
  · intro _; rfl
  · intro he; change (8*z+7)=(4*z+4) at he; omega
  · intro he; change (8*z+7)=(0) at he; omega
  · intro he; change (4*z+4)=(4*z+5) at he; omega
  · intro he; change (4*z+4)=(8*z+7) at he; omega
  · intro _; rfl
  · intro he; change (4*z+4)=(0) at he; omega
  · intro he; change (0)=(4*z+5) at he; omega
  · intro he; change (0)=(8*z+7) at he; omega
  · intro he; change (0)=(4*z+4) at he; omega
  · intro _; rfl
  · intro _; rfl
  · intro he; change (1)=(4*z+3) at he; omega
  · intro he; change (1)=(0) at he; omega
  · intro he; change (1)=(4*z+5) at he; omega
  · intro he; change (4*z+3)=(1) at he; omega
  · intro _; rfl
  · intro he; change (4*z+3)=(0) at he; omega
  · intro he; change (4*z+3)=(4*z+5) at he; omega
  · intro he; change (0)=(1) at he; omega
  · intro he; change (0)=(4*z+3) at he; omega
  · intro _; rfl
  · intro he; change (0)=(4*z+5) at he; omega
  · intro he; change (4*z+5)=(1) at he; omega
  · intro he; change (4*z+5)=(4*z+3) at he; omega
  · intro he; change (4*z+5)=(0) at he; omega
  · intro _; rfl
  · intro _; rfl
  · intro he; change (8*z+7)=(4*z+3) at he; omega
  · intro he; change (8*z+7)=(0) at he; omega
  · intro he; change (8*z+7)=(4*z+5) at he; omega
  · intro he; change (4*z+3)=(8*z+7) at he; omega
  · intro _; rfl
  · intro he; change (4*z+3)=(0) at he; omega
  · intro he; change (4*z+3)=(4*z+5) at he; omega
  · intro he; change (0)=(8*z+7) at he; omega
  · intro he; change (0)=(4*z+3) at he; omega
  · intro _; rfl
  · intro he; change (0)=(4*z+5) at he; omega
  · intro he; change (4*z+5)=(8*z+7) at he; omega
  · intro he; change (4*z+5)=(4*z+3) at he; omega
  · intro he; change (4*z+5)=(0) at he; omega
  · intro _; rfl
  · intro _; rfl
  · intro he; change (8*z+7)=(4*z+4) at he; omega
  · intro he; change (8*z+7)=(0) at he; omega
  · intro he; change (8*z+7)=(4*z+5) at he; omega
  · intro he; change (4*z+4)=(8*z+7) at he; omega
  · intro _; rfl
  · intro he; change (4*z+4)=(0) at he; omega
  · intro he; change (4*z+4)=(4*z+5) at he; omega
  · intro he; change (0)=(8*z+7) at he; omega
  · intro he; change (0)=(4*z+4) at he; omega
  · intro _; rfl
  · intro he; change (0)=(4*z+5) at he; omega
  · intro he; change (4*z+5)=(8*z+7) at he; omega
  · intro he; change (4*z+5)=(4*z+4) at he; omega
  · intro he; change (4*z+5)=(0) at he; omega
  · intro _; rfl
  · intro _; rfl
  · intro he; change (4*z+3)=(0) at he; omega
  · intro he; change (4*z+3)=(4*z+5) at he; omega
  · intro he; change (4*z+3)=(1) at he; omega
  · intro he; change (0)=(4*z+3) at he; omega
  · intro _; rfl
  · intro he; change (0)=(4*z+5) at he; omega
  · intro he; change (0)=(1) at he; omega
  · intro he; change (4*z+5)=(4*z+3) at he; omega
  · intro he; change (4*z+5)=(0) at he; omega
  · intro _; rfl
  · intro he; change (4*z+5)=(1) at he; omega
  · intro he; change (1)=(4*z+3) at he; omega
  · intro he; change (1)=(0) at he; omega
  · intro he; change (1)=(4*z+5) at he; omega
  · intro _; rfl

theorem qLength_bound (z : ℤ) (c:Fin 6) (i:Fin 4) :
    4*z+2≤qLength z c i ∧ qLength z c i≤4*z+5 := by
  have := SmallQuartet.qLength_bound c i
  unfold qLength
  omega

theorem qLength_inj (z : ℤ) (c:Fin 6) (i j:Fin 4) (he:qLength z c i=qLength z c j) : i=j := by
  apply SmallQuartet.qLength_inj c i j
  unfold qLength at he
  omega

theorem qLength_onto (z a : ℤ) (c:Fin 6) (ha:4*z+2≤a) (hb:a≤4*z+5) :
    ∃ i,qLength z c i=a := by
  let a6 : Fin 6 := ⟨(a-4*z).toNat,by omega⟩
  obtain ⟨i,hi⟩ := SmallQuartet.qLength_onto c a6 (by dsimp [a6]; omega)
  exact ⟨i,by unfold qLength; dsimp [a6] at hi; omega⟩

set_option maxHeartbeats 1000000 in
theorem qLength_abs (z : ℤ) (hz:0≤z) (c:Fin 6) (i:Fin 4) :
    |qVertex z c (i+1)-qVertex z c i|=qLength z c i := by
  fin_cases c <;> fin_cases i
  · change |(8*z+7)-(4*z+5)|=4*z+2
    rw [abs_of_nonneg (by omega)]; omega
  · change |(4*z+3)-(8*z+7)|=4*z+4
    rw [abs_of_nonpos (by omega)]; omega
  · change |(0)-(4*z+3)|=4*z+3
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+5)-(0)|=4*z+5
    rw [abs_of_nonneg (by omega)]; omega
  · change |(8*z+7)-(4*z+5)|=4*z+2
    rw [abs_of_nonneg (by omega)]; omega
  · change |(4*z+4)-(8*z+7)|=4*z+3
    rw [abs_of_nonpos (by omega)]; omega
  · change |(0)-(4*z+4)|=4*z+4
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+5)-(0)|=4*z+5
    rw [abs_of_nonneg (by omega)]; omega
  · change |(4*z+3)-(1)|=4*z+2
    rw [abs_of_nonneg (by omega)]; omega
  · change |(0)-(4*z+3)|=4*z+3
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+5)-(0)|=4*z+5
    rw [abs_of_nonneg (by omega)]; omega
  · change |(1)-(4*z+5)|=4*z+4
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+3)-(8*z+7)|=4*z+4
    rw [abs_of_nonpos (by omega)]; omega
  · change |(0)-(4*z+3)|=4*z+3
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+5)-(0)|=4*z+5
    rw [abs_of_nonneg (by omega)]; omega
  · change |(8*z+7)-(4*z+5)|=4*z+2
    rw [abs_of_nonneg (by omega)]; omega
  · change |(4*z+4)-(8*z+7)|=4*z+3
    rw [abs_of_nonpos (by omega)]; omega
  · change |(0)-(4*z+4)|=4*z+4
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+5)-(0)|=4*z+5
    rw [abs_of_nonneg (by omega)]; omega
  · change |(8*z+7)-(4*z+5)|=4*z+2
    rw [abs_of_nonneg (by omega)]; omega
  · change |(0)-(4*z+3)|=4*z+3
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+5)-(0)|=4*z+5
    rw [abs_of_nonneg (by omega)]; omega
  · change |(1)-(4*z+5)|=4*z+4
    rw [abs_of_nonpos (by omega)]; omega
  · change |(4*z+3)-(1)|=4*z+2
    rw [abs_of_nonneg (by omega)]; omega

theorem qLeft_shift (z : ℤ) (c:Fin 6) (a:ℤ) :
    (∃ i:Fin 2,qLength z c (qPos false i)=a) ↔ a-4*z ∈ SmallQuartet.qLeft c := by
  constructor
  · rintro ⟨i,hi⟩
    exact mem_image.mpr ⟨i,mem_univ _,by unfold qLength at hi; omega⟩
  · intro hi
    obtain ⟨i,_,hi⟩ := mem_image.mp hi
    exact ⟨i,by unfold qLength; omega⟩

#print axioms qVertex_bound
#print axioms qVertex_inj
#print axioms qLength_bound
#print axioms qLength_inj
#print axioms qLength_onto
#print axioms qLength_abs
#print axioms qLeft_shift
end MultiQuartetLocal
