/- SPDX-License-Identifier: MIT -/
import FiniteCountChecker
import FiniteRowBounds

namespace ParityAutomaton
open _root_.DirectedEuler

/-- The actual finite count certificate checker for a local graph row. -/
def rowCountCheck {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat) : Bool :=
  let n := labelBound k t
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  let types := allowedArcs n cover K prof
  decide (prof.map Prod.fst=desired.map Fin.val) &&
    checkCounts TraceArc.src TraceArc.dst (fun e : TraceArc n => e.emit.val)
      (arcCharge (fun a => !(cover a)) typeB L) types
      (cursorStates n prof.length) (List.range n) x
      (startFinite n (rowLabel base X),0)
      (terminalFinite n (rowLabel base X),prof.length) (rowLabel base X) charge

/-- A certificate is accepted exactly when its given counts have a feasible
positive support, and the requested cover-order projection is correct. -/
theorem rowCountCheck_iff {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat) :
    rowCountCheck base B X D typeB desired charge prof x=true ↔
      prof.map Prod.fst=desired.map Fin.val ∧
      ∃ P, finiteFeasibleOnSupport TraceArc.src TraceArc.dst
        (fun e : TraceArc (labelBound k t) => e.emit.val)
        (arcCharge (fun a => !(coverLabel k a)) typeB
          (neighborLists (labelBound k t) (refinedAdj k t B D)))
        (allowedArcs (labelBound k t) (coverLabel k)
          (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D))) prof)
        P (cursorStates (labelBound k t) prof.length) (List.range (labelBound k t)) x
        (startFinite (labelBound k t) (rowLabel base X),0)
        (terminalFinite (labelBound k t) (rowLabel base X),prof.length) (rowLabel base X) charge := by
  unfold rowCountCheck
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  exact checkCounts_exists_support _ _ _ _ _ _ _ _ _ _ _ _
    ((cursorStates_mem _ _ _).mpr (by simp))
    (fun e he => allowedArc_endpoint_membership _ _ _ e he)

/-- Complete existential characterization of row acceptance in terms of
accepted executable positive count certificates. -/
theorem rowAcceptance_checked_iff {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile) :
    rowAcceptance base B X D typeB desired charge prof ↔
      ∃ x, rowCountCheck base B X D typeB desired charge prof x=true := by
  rw [rowAcceptance_finiteFlow_iff]
  unfold finiteRowFeasible
  constructor
  · rintro ⟨h,P,x,hx⟩
    exact ⟨x,(rowCountCheck_iff _ _ _ _ _ _ _ _ _).mpr ⟨h,P,hx⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨hprof,P,hP⟩ := (rowCountCheck_iff _ _ _ _ _ _ _ _ _).mp h
    exact ⟨hprof,P,x,hP⟩

/-- A positive certificate from any source implies a real physical local
vertex order of the requested cost and profile. No solver assumption. -/
theorem rowCountCheck_physical {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat)
    (h : rowCountCheck base B X D typeB desired charge prof x=true) :
    physicalRow base B X E typeB desired charge prof :=
  (refined_local_row_iff base B X E D hbase typeB desired charge prof).mp
    ((rowAcceptance_checked_iff _ _ _ _ _ _ _ _).mpr ⟨x,h⟩)

#print axioms rowCountCheck_iff
#print axioms rowAcceptance_checked_iff
#print axioms rowCountCheck_physical
end ParityAutomaton
