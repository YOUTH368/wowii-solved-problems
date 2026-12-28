/- SPDX-License-Identifier: MIT -/
import FiveGridHorizontal
import GridFactorMembership
import GridKeyPreservation
namespace FiveCutSystem
open Finset GridLabelRect GridLabelLegality GridKeyPreservation
variable {L:ℕ} [NeZero L]

def i0 (p b:Bool) : Fin 5 := if p then (if b then 1 else 3) else (if b then 2 else 0)
def i1 (p b:Bool) : Fin 5 := if p then (if b then 2 else 4) else (if b then 3 else 1)
def start (B C:ZMod L) (T:Fin 5→ZMod L) (p b:Bool) : ZMod L :=
  if T (i1 p b)=T (i0 p b)+step B C b then T (i0 p b) else T (i1 p b)
def cuts (B C:ZMod L) (T:Fin 5→ZMod L) : CutSystem L := fun p b=>{start B C T p b}
def Steps (B C:ZMod L) (T:Fin 5→ZMod L) : Prop :=
  ∀p b,T (i1 p b)=T (i0 p b)+step B C b∨T (i0 p b)=T (i1 p b)+step B C b

omit [NeZero L] in
theorem pair_eq (B C:ZMod L) (T:Fin 5→ZMod L) (hs:Steps B C T) (p b:Bool) :
    rowPair B C b (start B C T p b)={T (i0 p b),T (i1 p b)} := by
  rcases hs p b with h|h
  · simp [start,rowPair,h]
  · by_cases hh:T (i1 p b)=T (i0 p b)+step B C b
    · simp [start,rowPair,hh]
    · rw [start,if_neg hh];unfold rowPair;rw [←h,pair_comm]

omit [NeZero L] in
theorem matching (B C:ZMod L) (T:Fin 5→ZMod L) (hT:Function.Injective T) (hs:Steps B C T) :
    Matching B C (cuts B C T) := by
  intro p b c r s hr hs' hn
  have hr':r=start B C T p b:=mem_singleton.mp hr
  have hs'':s=start B C T p c:=mem_singleton.mp hs'
  subst r;subst s
  rw [pair_eq B C T hs p b,pair_eq B C T hs p c]
  have hbc:b≠c:=fun h=>hn (Prod.ext h (by rw [h]))
  apply disjoint_left.mpr
  intro x hx hy
  cases p <;> cases b <;> cases c <;> simp [i0,i1] at hx hy hbc ⊢ <;>
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    have h:=hT (hx.symm.trans hy) <;> contradiction

omit [NeZero L] in
theorem starts_ne (B C:ZMod L) (T:Fin 5→ZMod L) (hT:Function.Injective T) (hs:Steps B C T) (b:Bool) :
    start B C T false b≠start B C T true b := by
  intro he
  have h1:=pair_eq B C T hs false b
  have h2:=pair_eq B C T hs true b
  rw [he,h2] at h1
  have hm:T (i1 false b)∈({T (i0 true b),T (i1 true b)}:Finset (ZMod L)) := by
    rw [h1]
    exact mem_insert_of_mem (mem_singleton_self _)
  cases b
  · simp [i0,i1] at hm
    rcases hm with h|h <;> have hh:=hT h <;> contradiction
  · -- C even edge 2--3; C odd edge 1--2, so its end 3 is not shared.
    simp [i0,i1] at hm
    rcases hm with h|h <;> have hh:=hT h <;> contradiction

omit [NeZero L] in
theorem disjointCuts (B C:ZMod L) (T:Fin 5→ZMod L) (hT:Function.Injective T) (hs:Steps B C T) :
    DisjointCuts (cuts B C T) := by
  intro b
  apply disjoint_left.mpr
  intro x hx hy
  exact starts_ne B C T hT hs b ((mem_singleton.mp hx).symm.trans (mem_singleton.mp hy))

omit [NeZero L] in
theorem budget (B C:ZMod L) (T:Fin 5→ZMod L) (hL:5≤L) :
    (allB (cuts B C T)).card+(allC (cuts B C T)).card<L := by
  have h0:=card_union_le (cuts B C T false false) (cuts B C T true false)
  have h1:=card_union_le (cuts B C T false true) (cuts B C T true true)
  simp only [cuts,card_singleton] at h0 h1
  unfold allB allC cuts
  omega

#print axioms pair_eq
#print axioms matching
#print axioms disjointCuts
#print axioms budget
end FiveCutSystem
