/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace MixedEightWindows
open Finset BigOperators

/-- A,C,B,D,C,A,D,B, with A=0,B=1,C=2,D=3. -/
def role : Fin 8 → Fin 4 := ![0,2,1,3,2,0,3,1]
def red (j : Fin 8) : Bool := decide (j.val%2=0)

/-- Proper cyclic intervals of positions, length ℓ in {1,...,7}. -/
def window (s l : Fin 8) : Finset (Fin 8) :=
  univ.filter (fun j=>(j.val+8-s.val)%8<l.val)

theorem role_red_once : ∀ r : Fin 4,
    ((univ : Finset (Fin 8)).filter (fun j=>role j=r ∧ red j=true)).card=1 := by decide
theorem role_blue_once : ∀ r : Fin 4,
    ((univ : Finset (Fin 8)).filter (fun j=>role j=r ∧ red j=false)).card=1 := by decide

/-- Every proper nonempty cyclic interval has a role appearing exactly once.
This rules out a partial interval made from complete adjacent pairs. -/
theorem singleton_role : ∀ s l : Fin 8,l≠0 → ∃ r : Fin 4,
    ((window s l).filter (fun j=>role j=r)).card=1 := by decide

theorem singleton_position (s l : Fin 8) (hl : l≠0) :
    ∃ j∈window s l,∀ i∈window s l,role i=role j → i=j := by
  obtain ⟨r,hr⟩:=singleton_role s l hl
  obtain ⟨j,hj⟩:=card_eq_one.mp hr
  have hJ : j∈(window s l).filter (fun i=>role i=r) := by rw [hj]; simp
  refine ⟨j,(mem_filter.mp hJ).1,?_⟩
  intro i hi he
  have hI : i∈(window s l).filter (fun i=>role i=r) :=
    mem_filter.mpr ⟨hi,he.trans (mem_filter.mp hJ).2⟩
  rw [hj] at hI
  exact mem_singleton.mp hI

/-- choice r=true means the red edge of role r is the lower one. -/
def lower (choice : Fin 4→Bool) (j : Fin 8) : Bool :=
  if red j then choice (role j) else !(choice (role j))

/-- A,B have positive lower steps; C,D have negative lower steps. -/
def positive (choice : Fin 4→Bool) (j : Fin 8) : Bool :=
  if (role j).val<2 then lower choice j else !(lower choice j)

def sign (choice : Fin 4→Bool) (j : Fin 8) : ℤ :=
  if positive choice j then 1 else -1

def offset (choice : Fin 4→Bool) (j : Fin 8) : ℤ :=
  if lower choice j then 0 else 1

theorem sign_cases (choice : Fin 4→Bool) (j : Fin 8) :
    sign choice j=1 ∨ sign choice j= -1 := by
  unfold sign
  split <;> simp

/-- The contribution of each role's two positions cancels its base length,
leaving a signed unit. Two roles have each sign, so full sum vanishes. -/
theorem role_sign_sum : ∀ (choice : Fin 4→Bool) (r : Fin 4),
    ∑ j∈(univ : Finset (Fin 8)).filter (fun j=>role j=r),sign choice j=0 := by decide

theorem offset_sign_sum : ∀ choice : Fin 4→Bool,
    ∑ j : Fin 8,sign choice j*offset choice j=0 := by decide

#print axioms role_red_once
#print axioms role_blue_once
#print axioms singleton_role
#print axioms singleton_position
#print axioms sign_cases
#print axioms role_sign_sum
#print axioms offset_sign_sum
end MixedEightWindows
