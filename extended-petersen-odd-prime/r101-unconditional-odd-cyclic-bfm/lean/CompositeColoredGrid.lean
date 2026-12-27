/- SPDX-License-Identifier: MIT -/
import CompositeOddGridCoordinates

namespace CompositeColoredGrid
open Finset
abbrev Vertex (A m : ℕ) := Fin A × Fin m
abbrev Tag (A m : ℕ) := Bool × Vertex A m

def nextIndex {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val+1)%N,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def step {A m : ℕ} (c : Fin m) (e : Tag A m) : Vertex A m :=
  if e.1 then
    if h : e.2.1.val+1<A then (⟨e.2.1.val+1,h⟩,e.2.2)
    else (⟨0,Nat.zero_lt_of_lt e.2.1.isLt⟩,
      ⟨(e.2.2.val+c.val)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩)
  else (e.2.1,nextIndex e.2.2)

def edgeRep {A m : ℕ} (c : Fin m) (e : Tag A m) : Sym2 (Vertex A m) := s(e.2,step c e)

/-- Cyclic enumeration with each traversed edge carrying an actual
origin/direction tag. The tags remain distinct even in a parallel base. -/
structure GridCycle (A m : ℕ) (c : Fin m) where
  vertices : Fin (A*m) → Vertex A m
  tags : Fin (A*m) → Tag A m
  vertices_bijective : Function.Bijective vertices
  tags_injective : Function.Injective tags
  incidence : ∀ i, edgeRep c (tags i)=s(vertices i,vertices (nextIndex i))

structure ColoredPair (A m : ℕ) (c : Fin m) where
  first : GridCycle A m c
  second : GridCycle A m c
  disjoint : ∀ i j, first.tags i ≠ second.tags j
  cover : ∀ e, (∃ i, first.tags i=e) ∨ (∃ i, second.tags i=e)

def HasHSeam {A m : ℕ} {c : Fin m} (C : GridCycle A m c) : Prop :=
  ∃ i, (C.tags i).1=true ∧ (C.tags i).2.1.val+1=A

def HasVSeam {A m : ℕ} {c : Fin m} (C : GridCycle A m c) : Prop :=
  ∃ i, (C.tags i).1=false ∧ (C.tags i).2.2.val+1=m

theorem step_column {A m : ℕ} (c : Fin m) (v : Vertex A m) :
    step c (false,v)=(v.1,nextIndex v.2) := by simp [step]

theorem step_row {A m : ℕ} (c : Fin m) (v : Vertex A m) (h : v.1.val+1 < A) :
    step c (true,v)=(⟨v.1.val+1,h⟩,v.2) := by simp [step,h]

theorem step_wrap {A m : ℕ} (c : Fin m) (v : Vertex A m) (h : v.1.val+1=A) :
    step c (true,v)=(⟨0,Nat.zero_lt_of_lt v.1.isLt⟩,
      ⟨(v.2.val+c.val)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩) := by simp [step,h]

#print axioms step_column
#print axioms step_row
#print axioms step_wrap
end CompositeColoredGrid
