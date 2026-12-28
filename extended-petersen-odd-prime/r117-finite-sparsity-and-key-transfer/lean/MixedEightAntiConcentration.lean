/- SPDX-License-Identifier: MIT -/
import MixedEightWindows
import Mathlib.Data.ZMod.Basic

namespace MixedEightAntiConcentration
open Finset BigOperators MixedEightWindows

variable {R : Type*} [Ring R]

def step (c : Fin 4→Bool) (x : Fin 4→R) (j : Fin 8) : R :=
  (sign c j:R)*(x (role j)+(offset c j:R))

def intervalSum (c : Fin 4→Bool) (x : Fin 4→R) (s l : Fin 8) : R :=
  ∑ j∈window s l,step c x j

/-- At a singleton role, equality of window sums forces equality of that
role's base length if all other base lengths stay fixed. Works over every ring,
including ZMod n. -/
theorem singleton_eq (c : Fin 4→Bool) (x y : Fin 4→R) (s l j : Fin 8)
    (hj : j∈window s l) (hs : ∀ i∈window s l,role i=role j → i=j)
    (he : ∀ r, r≠role j→x r=y r)
    (h : intervalSum c x s l=intervalSum c y s l) : x (role j)=y (role j) := by
  classical
  have hrest : ∑ i∈(window s l).erase j,step c x i=∑ i∈(window s l).erase j,step c y i := by
    apply sum_congr rfl
    intro i hi
    have hin := mem_erase.mp hi
    have hne : role i≠role j := fun h=>hin.1 (hs i hin.2 h)
    unfold step
    rw [he _ hne]
  have hsumX := sum_erase_add (window s l) (step c x) hj
  have hsumY := sum_erase_add (window s l) (step c y) hj
  unfold intervalSum at h
  rw [←hsumX,←hsumY,hrest] at h
  have hs' := add_left_cancel h
  unfold step at hs'
  rcases sign_cases c j with he'|he'
  · simpa [he'] using hs'
  · have hneg : -(x (role j)+(offset c j:R))= -(y (role j)+(offset c j:R)) := by simpa [he'] using hs'
    exact add_right_cancel (neg_injective hneg)

/-- There is a distinguished role, depending only on the proper interval,
for which changing its value gives an injective window-sum function. -/
theorem window_injective (s l : Fin 8) (hl : l≠0) :
    ∃ r : Fin 4, ∀ (c : Fin 4→Bool) (x : Fin 4→R),
      Function.Injective (fun z:R=>intervalSum c (Function.update x r z) s l) := by
  obtain ⟨j,hj,hs⟩:=singleton_position s l hl
  refine ⟨role j,?_⟩
  intro c x a b he
  have hh := singleton_eq c (Function.update x (role j) a) (Function.update x (role j) b) s l j hj hs
    (fun r hr=>by simp [Function.update_of_ne hr]) he
  simpa using hh

/-- Distinct labels in the positive folded range have distinct odd-base casts. -/
theorem odd_base_inj (k : ℕ) : Function.Injective (fun i : Fin k=> ((2*i.val+1:ℕ):ZMod (4*k+1))) := by
  intro i j he
  have hi : 2*i.val+1<4*k+1 := by have := i.isLt; omega
  have hj : 2*j.val+1<4*k+1 := by have := j.isLt; omega
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at h
  exact Fin.ext (by omega)

def candidateSum (k : ℕ) (r : Fin 4) (c : Fin 4→Bool) (x : Fin 4→ZMod (4*k+1))
    (χ : Fin k→Bool) (s l : Fin 8) (i : Fin k) : ZMod (4*k+1) :=
  intervalSum (Function.update c r (χ i)) (Function.update x r ((2*i.val+1:ℕ):ZMod (4*k+1))) s l

/-- Even when the unknown pair's color orientation depends on its label,
each sign-residue target has at most two roots, one per orientation. -/
theorem window_roots (k : ℕ) (s l : Fin 8) (hl : l≠0) :
    ∃ r : Fin 4, ∀ (c : Fin 4→Bool) (x : Fin 4→ZMod (4*k+1))
      (χ : Fin k→Bool) (t : ZMod (4*k+1)),
      ((univ : Finset (Fin k)).filter (fun i=>candidateSum k r c x χ s l i=t)).card≤2 := by
  classical
  obtain ⟨r,hr⟩:=window_injective (R:=ZMod (4*k+1)) s l hl
  refine ⟨r,?_⟩
  intro c x χ t
  let A := (univ : Finset (Fin k)).filter (fun i=>candidateSum k r c x χ s l i=t)
  let A₀ := A.filter (fun i=>χ i=false)
  let A₁ := A.filter (fun i=>χ i=true)
  have he : A=A₀∪A₁ := by
    ext i
    cases hχ : χ i <;> simp [A₀,A₁,hχ]
  have hcard (b : Bool) : (A.filter (fun i=>χ i=b)).card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hiT := (mem_filter.mp (mem_filter.mp hi).1).2
    have hjT := (mem_filter.mp (mem_filter.mp hj).1).2
    have hiB := (mem_filter.mp hi).2
    have hjB := (mem_filter.mp hj).2
    have h := hiT.trans hjT.symm
    unfold candidateSum at h
    rw [hiB,hjB] at h
    exact odd_base_inj k (hr (Function.update c r b) x h)
  change A.card≤2
  rw [he]
  have h0 := hcard false
  have h1 := hcard true
  exact (card_union_le A₀ A₁).trans (by dsimp [A₀,A₁]; omega)

#print axioms singleton_eq
#print axioms window_injective
#print axioms odd_base_inj
#print axioms window_roots
end MixedEightAntiConcentration
