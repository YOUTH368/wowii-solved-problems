/- SPDX-License-Identifier: MIT -/
import TaggedTypedComponent
import FiniteTwinCode

namespace GraphDeletionBridge
open ComponentOrderCost ParityAutomaton GlobalTypedBridge LinearTwinAnchors
variable {V : Type}

def componentMatrix (G : V→V→Bool) (S : List V) (CS : List (List V)) (j : Nat) :
    Fin (CS[j]?.getD []).length → Fin (CS[j]?.getD []).length → Bool :=
  fun u v => internalAdj G S CS j u.val v.val

theorem componentMatrix_sym (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (S : List V) (CS : List (List V)) (j : Nat) :
    ∀ u v, componentMatrix G S CS j u v=componentMatrix G S CS j v u := by
  intro u v
  unfold componentMatrix internalAdj
  cases decode S CS (.outside j u.val) <;> cases decode S CS (.outside j v.val) <;>
    simp [optionAdj,sym]

/-- Unconditionally build the actual typed family from the raw graph.
The number of base labels is the computed number of twin classes. -/
def actualTypedFamily (G : V→V→Bool) (S : List V) (CS : List (List V)) (j : Nat) :
    TypedComponent S.length :=
  let E := componentMatrix G S CS j
  tagTypedComponent G S CS j (finReps E).length (finBase E) (finTypeAdj E)

theorem actualTypedFamily_valid (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (S : List V) (CS : List (List V)) (j : Nat) (hj : j<CS.length) :
    (actualTypedFamily G S CS j).Valid (coverAdj G S) (crossAdj G S CS)
      (internalAdj G S CS) (tags S CS) j :=
  tagTypedComponent_valid G S CS j _ _ _ hj
    (fun u v hne => finTypeAdj_correct (componentMatrix G S CS j) (componentMatrix_sym G sym S CS j) u v hne)

#print axioms componentMatrix_sym
#print axioms actualTypedFamily_valid
end GraphDeletionBridge
