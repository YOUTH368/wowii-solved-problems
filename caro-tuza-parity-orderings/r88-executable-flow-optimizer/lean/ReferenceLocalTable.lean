/- SPDX-License-Identifier: MIT -/
import BoundedCountOracle

namespace ParityAutomaton
open _root_.DirectedEuler

def refinedReferenceOracle {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) : CountOracle (labelBound k t) :=
  fun charge prof =>
    let n := labelBound k t
    let H := refinedAdj k t B D
    let cover := coverLabel k
    let L := neighborLists n H
    let K := neighborLists n (restrictedAdj cover H)
    referenceCountOracle TraceArc.src TraceArc.dst (fun e : TraceArc n => e.emit.val)
      (arcCharge (fun a => !(cover a)) typeB L) (allowedArcs n cover K prof)
      (cursorStates n prof.length) (List.range n)
      (startFinite n (rowLabel base X),0)
      (terminalFinite n (rowLabel base X),prof.length) (rowLabel base X) charge

/-- Unconditional completeness of the bounded reference implementation.
It is deliberately a finite exhaustive oracle, NOT a verified efficient
ILP solver. All certificates are checked by the same finite checker. -/
theorem refinedReferenceOracle_complete {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) :
    OracleComplete base B X D typeB desired (refinedReferenceOracle base B X D typeB) := by
  intro charge prof h
  obtain ⟨x,hx⟩ := (rowAcceptance_checked_iff _ _ _ _ _ _ _ _).mp h
  have hprof := h.1
  unfold rowCountCheck at hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨y,hy,hycheck⟩ := referenceCountOracle_complete TraceArc.src TraceArc.dst
    (fun e : TraceArc (labelBound k t) => e.emit.val)
    (arcCharge (fun a => !(coverLabel k a)) typeB (neighborLists (labelBound k t) (refinedAdj k t B D)))
    (allowedArcs (labelBound k t) (coverLabel k)
      (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D))) prof)
    (cursorStates (labelBound k t) prof.length) (List.range (labelBound k t))
    (startFinite (labelBound k t) (rowLabel base X),0)
    (terminalFinite (labelBound k t) (rowLabel base X),prof.length) (rowLabel base X) charge
    (allowedArcs_nodup _ _ _ _)
    ((cursorStates_mem _ _ _).mpr (by simp))
    (fun e he => allowedArc_endpoint_membership _ _ _ e he)
    (fun e _ => List.mem_range.mpr e.emit.isLt) ⟨x,hx.2⟩
  refine ⟨y,hy,?_⟩
  unfold rowCountCheck
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hprof,hycheck⟩

def referenceLocalTable {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) : List (CountEntry (labelBound k t)) :=
  certifiedLocalTable base B X D typeB desired (refinedReferenceOracle base B X D typeB)

theorem referenceLocalTable_sound {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (e : CountEntry (labelBound k t))
    (he : e∈referenceLocalTable base B X D typeB desired) :
    ∃ prof x, e=countEntry prof e.cost x ∧
      rowCountCheck base B X D typeB desired e.cost prof x=true ∧
      physicalRow base B X E typeB desired e.cost prof :=
  certifiedLocalTable_sound base B X E D hbase typeB desired _ e he

/-- Every feasible actual local ordering has a no-more-expensive
representative with the same signature in the executable reference table. -/
theorem referenceLocalTable_dominates {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k))
    (charge : Nat) (prof : CoverProfile)
    (h : physicalRow base B X E typeB desired charge prof) :
    ∃ e∈referenceLocalTable base B X D typeB desired,
      e.signature=profileFlags prof ∧ e.cost≤charge :=
  certifiedLocalTable_dominates base B X E D hbase typeB desired _
    (refinedReferenceOracle_complete base B X D typeB desired) charge prof
    ((refined_local_row_iff base B X E D hbase typeB desired charge prof).mpr h)

theorem referenceLocalTable_minimum {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k))
    (e : CountEntry (labelBound k t)) (he : e∈referenceLocalTable base B X D typeB desired)
    (charge : Nat) (prof : CoverProfile)
    (h : physicalRow base B X E typeB desired charge prof)
    (hs : e.signature=profileFlags prof) : e.cost≤charge :=
  certifiedLocalTable_minimum base B X E D hbase typeB desired _
    (refinedReferenceOracle_complete base B X D typeB desired) e he charge prof
    ((refined_local_row_iff base B X E D hbase typeB desired charge prof).mpr h) hs

theorem referenceLocalTable_size {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) :
    (referenceLocalTable base B X D typeB desired).length ≤ 6^desired.length :=
  certifiedLocalTable_size _ _ _ _ _ _ _

#print axioms refinedReferenceOracle_complete
#print axioms referenceLocalTable_sound
#print axioms referenceLocalTable_dominates
#print axioms referenceLocalTable_minimum
#print axioms referenceLocalTable_size
end ParityAutomaton
