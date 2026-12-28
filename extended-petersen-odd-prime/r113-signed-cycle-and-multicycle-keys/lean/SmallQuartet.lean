/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace SmallQuartet
open Finset
/-- All six choices of two of lengths 2,3,4,5 on one side of a 4-cycle.
The last three rows are one-position rotations of the first three. -/
def qVertex (c : Fin 6) (i : Fin 4) : ℤ :=
  (![![5,7,3,0],![5,7,4,0],![1,3,0,5],![7,3,0,5],![7,4,0,5],![3,0,5,1]] : Fin 6→Fin 4→ℤ) c i

def qLength (c : Fin 6) (i : Fin 4) : ℤ :=
  (![![2,4,3,5],![2,3,4,5],![2,3,5,4],![4,3,5,2],![3,4,5,2],![3,5,4,2]] : Fin 6→Fin 4→ℤ) c i

def qPos (b : Bool) (i : Fin 2) : Fin 4 := ⟨2*i.val+(if b then 1 else 0),by cases b <;> simp <;> omega⟩

theorem qVertex_bound : ∀ (c : Fin 6) (p : Fin 4),0≤qVertex c p ∧ qVertex c p≤7 := by decide

theorem qVertex_inj : ∀ (c : Fin 6) (i j : Fin 4),qVertex c i=qVertex c j → i=j := by decide

theorem qLength_bound : ∀ (c : Fin 6) (p : Fin 4),2≤qLength c p ∧ qLength c p≤5 := by decide

theorem qLength_inj : ∀ (c : Fin 6) (i j : Fin 4),qLength c i=qLength c j → i=j := by decide

theorem qLength_onto : ∀ (c : Fin 6) (a : Fin 6),2≤a.val → ∃ p : Fin 4,qLength c p=a.val := by decide

theorem qLength_abs : ∀ (c : Fin 6) (i : Fin 4),|qVertex c (i+1)-qVertex c i|=qLength c i := by decide

theorem qPos_inj : ∀ (b d : Bool) (i j : Fin 2),qPos b i=qPos d j → b=d ∧ i=j := by decide

theorem qPos_onto : ∀ p : Fin 4,∃ (b : Bool) (i : Fin 2),qPos b i=p := by decide

def qLeft (c : Fin 6) : Finset ℤ := univ.image (fun i : Fin 2=>qLength c (qPos false i))
theorem qLeft_inj : ∀ c d : Fin 6,qLeft c=qLeft d → c=d := by decide

#print axioms qVertex_bound
#print axioms qVertex_inj
#print axioms qLength_bound
#print axioms qLength_inj
#print axioms qLength_onto
#print axioms qLength_abs
#print axioms qPos_inj
#print axioms qPos_onto
#print axioms qLeft_inj
end SmallQuartet
