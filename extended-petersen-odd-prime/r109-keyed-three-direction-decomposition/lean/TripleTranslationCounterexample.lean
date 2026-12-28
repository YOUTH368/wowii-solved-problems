/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup

namespace TripleTranslationCounterexample
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def h0 : List (Fin 21) :=
 [0,15,16,17,2,3,18,19,4,5,20,14,13,12,6,9,8,11,10,7,1]
def h1 : List (Fin 21) :=
 [0,3,9,15,12,11,5,6,7,13,16,10,4,1,19,20,2,8,14,17,18]
def h2 : List (Fin 21) :=
 [0,20,17,11,14,15,18,12,9,10,13,19,16,1,2,5,8,7,4,3,6]

def cycle (i : Fin 3) : List (Fin 21) :=
 if i=0 then h0 else if i=1 then h1 else h2

def edgeList (i : Fin 3) : List (Fin 21 × Fin 21) :=
 let c := cycle i
 c.zip (c.drop 1 ++ c.take 1)

def edge (i : Fin 3) (u v : Fin 21) : Bool :=
 (edgeList i).contains (u,v) || (edgeList i).contains (v,u)

def allowed (u v : Fin 21) : Bool :=
 [1,3,6,15,18,20].contains (v-u)

theorem hamilton_cycles : ∀ i : Fin 3, (cycle i).Nodup ∧ (cycle i).length=21 := by decide

theorem decomposition : ∀ u v : Fin 21,
 ((edge 0 u v).toNat + (edge 1 u v).toNat + (edge 2 u v).toNat) =
 (allowed u v).toNat := by decide

theorem prescribed_disjoint : ([0,3,10,16,4,5] : List (Fin 21)).Nodup := by decide

theorem prescribed_directions :
 allowed 0 3 = true ∧ allowed 10 16 = true ∧ allowed 4 5 = true := by decide

theorem no_rainbow_translate : ∀ t : Fin 21, ¬ ∃ i j k : Fin 3,
 i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
 edge i t (t+3) = true ∧ edge j (t+10) (t+16) = true ∧
 edge k (t+4) (t+5) = true := by decide

def a0 : List (Fin 21) :=
 [0,6,12,18,3,4,1,16,19,20,5,8,2,17,11,14,13,7,10,9,15]
def a1 : List (Fin 21) :=
 [0,3,9,6,7,8,11,10,4,5,2,1,19,18,15,12,13,16,17,14,20]
def a2 : List (Fin 21) :=
 [0,18,17,20,2,3,6,5,11,12,9,8,14,15,16,10,13,19,4,7,1]

def altCycle (i : Fin 3) : List (Fin 21) :=
 if i=0 then a0 else if i=1 then a1 else a2

def altEdge (i : Fin 3) (u v : Fin 21) : Bool :=
 let c := altCycle i
 let es := c.zip (c.drop 1 ++ c.take 1)
 es.contains (u,v) || es.contains (v,u)

theorem alt_hamilton_cycles : ∀ i : Fin 3, (altCycle i).Nodup ∧ (altCycle i).length=21 := by decide

theorem alt_decomposition : ∀ u v : Fin 21,
 ((altEdge 0 u v).toNat + (altEdge 1 u v).toNat + (altEdge 2 u v).toNat) =
 (allowed u v).toNat := by decide

theorem alt_rainbow_translate : ∃ i j k : Fin 3,
 i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
 altEdge i 13 (13+3) = true ∧ altEdge j (13+10) (13+16) = true ∧
 altEdge k (13+4) (13+5) = true := by decide

#print axioms hamilton_cycles
#print axioms decomposition
#print axioms prescribed_disjoint
#print axioms prescribed_directions
#print axioms no_rainbow_translate
#print axioms alt_hamilton_cycles
#print axioms alt_decomposition
#print axioms alt_rainbow_translate
end TripleTranslationCounterexample
