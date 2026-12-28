/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.FinRange

namespace FiniteKeyBase33
open Finset

def folded (a b : Nat) : Nat := let r := (b+33-a)%33; min r (33-r)
def fN (P : List ℕ) (i : Fin 16) : ℕ := P[i.val]!
def epos (b : Bool) (i : Fin 8) : Fin 16 := ⟨2*i.val+(if b then 1 else 0),by cases b <;> simp <;> omega⟩
def dN (P : List ℕ) (b : Bool) (i : Fin 8) : ℕ :=
  let j := epos b i
  folded (fN P j) (fN P (j+1))
def sideN (P : List ℕ) : Finset ℕ := univ.image (dN P false)
def rightN (P : List ℕ) : Finset ℕ := univ.image (dN P true)
def allD (P : List ℕ) : List ℕ := List.ofFn (dN P false) ++ List.ofFn (dN P true)
def GoodIndexed (P : List ℕ) : Prop :=
  (List.ofFn (fN P)).Nodup ∧ (List.ofFn (fN P)).all (·<33)=true ∧
  (allD P).Nodup ∧ (allD P).all (fun d=>0<d && d≤16)=true
instance (P : List ℕ) : Decidable (GoodIndexed P) := by unfold GoodIndexed; infer_instance

def foldMul (u d : Nat) : Nat := let r := (u*d)%33; min r (33-r)
def rotatedScaled (P : List Nat) (u : Nat) (b : Bool) : List Nat :=
  List.ofFn (fun j : Fin 16 => (u*fN P (j+(if b then 1 else 0)))%33)

def sideCode (S : Finset ℕ) : ℕ := S.sum (fun d=>2^(d-1))
#print axioms GoodIndexed
#print axioms rotatedScaled
end FiniteKeyBase33
