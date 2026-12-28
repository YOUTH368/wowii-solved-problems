/- SPDX-License-Identifier: MIT -/
import RectangleIncidence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace ParallelSwitches
open Finset LabelledSwitch
variable {I E V:Type*} [DecidableEq I] [DecidableEq E]

theorem biUnion_incident (s:Finset I) (f:I→Finset E) (ends:E→V→Bool)
    (h:∀i∈s,∀j∈s,i≠j→Disjoint (f i) (f j)) (v:V) :
    incident ends (s.biUnion f) v=∑ i∈s,incident ends (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [incident]
  | @insert i s hi ih =>
    have hsub : ∀j∈s,∀k∈s,j≠k→Disjoint (f j) (f k):=fun j hj k hk hn=>h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hn
    have hdis : Disjoint (f i) (s.biUnion f) := by
      apply disjoint_left.mpr
      intro e he hx
      obtain ⟨j,hj,hx⟩:=mem_biUnion.mp hx
      exact disjoint_left.mp (h i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun hh=>hi (hh ▸ hj))) he hx
    rw [biUnion_insert,sum_insert hi,←ih hsub]
    unfold incident
    rw [filter_union,card_union_of_disjoint]
    exact disjoint_left.mpr (fun e he hf=>disjoint_left.mp hdis (mem_filter.mp he).1 (mem_filter.mp hf).1)

theorem simultaneous_balance (s:Finset I) (X Y:I→Finset E) (ends:E→V→Bool)
    (hX:∀i∈s,∀j∈s,i≠j→Disjoint (X i) (X j))
    (hY:∀i∈s,∀j∈s,i≠j→Disjoint (Y i) (Y j))
    (hb:∀i∈s,∀v,incident ends (X i) v=incident ends (Y i) v) :
    ∀v,incident ends (s.biUnion X) v=incident ends (s.biUnion Y) v := by
  intro v
  rw [biUnion_incident s X ends hX v,biUnion_incident s Y ends hY v]
  exact sum_congr rfl (fun i hi=>hb i hi v)

/-- All rectangles of a simultaneous color exchange may be collected first;
exact union, disjointness and vertex incidences are preserved. -/
theorem parallel_exchange (s:Finset I) (X Y:I→Finset E) (ends:E→V→Bool) (A B:Finset E)
    (hab:Disjoint A B) (hXA:∀i∈s,X i⊆A) (hYB:∀i∈s,Y i⊆B)
    (hX:∀i∈s,∀j∈s,i≠j→Disjoint (X i) (X j))
    (hY:∀i∈s,∀j∈s,i≠j→Disjoint (Y i) (Y j))
    (hb:∀i∈s,∀v,incident ends (X i) v=incident ends (Y i) v) :
    Disjoint (exchange A (s.biUnion X) (s.biUnion Y)) (exchange B (s.biUnion Y) (s.biUnion X)) ∧
    exchange A (s.biUnion X) (s.biUnion Y) ∪ exchange B (s.biUnion Y) (s.biUnion X)=A∪B ∧
    (∀v,incident ends (exchange A (s.biUnion X) (s.biUnion Y)) v=incident ends A v) ∧
    (∀v,incident ends (exchange B (s.biUnion Y) (s.biUnion X)) v=incident ends B v) := by
  have hx:s.biUnion X⊆A := by intro e he; obtain ⟨i,hi,he⟩:=mem_biUnion.mp he; exact hXA i hi he
  have hy:s.biUnion Y⊆B := by intro e he; obtain ⟨i,hi,he⟩:=mem_biUnion.mp he; exact hYB i hi he
  exact ⟨(exchange_partition A B _ _ hab hx hy).1,(exchange_partition A B _ _ hab hx hy).2,
    exchange_both_incident ends A B _ _ hab hx hy (simultaneous_balance s X Y ends hX hY hb)⟩

#print axioms biUnion_incident
#print axioms simultaneous_balance
#print axioms parallel_exchange
end ParallelSwitches
