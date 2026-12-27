/- SPDX-License-Identifier: MIT -/
import ConnectedSupportCheck

namespace DirectedEuler
variable {E V T : Type}

/-- Check the actual supplied nonnegative integer assignment. Its positive
support is computed, rather than supplied as an untrusted second input. -/
def checkCounts [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) : Bool :=
  connectedSupportCheck src dst s (positiveSupport types x) states &&
    states.all (fun v => decide (linearBalance src dst types x v=delta s v-delta t v)) &&
    labels.all (fun a => decide (linearLabelCount label types x a=multiplicity a)) &&
    decide ((types.map (fun e => x e * weight e)).sum=charge)

/-- The Boolean check is exactly feasibility on the computed positive support.
All validation is finite, including weak support connectivity; an ILP solver
need not be trusted for positive certificates. -/
theorem checkCounts_iff [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (he : ∀ e∈types, src e∈states ∧ dst e∈states) :
    checkCounts src dst label weight types states labels x s t multiplicity charge = true ↔
      finiteFeasibleOnSupport src dst label weight types (positiveSupport types x)
        states labels x s t multiplicity charge := by
  have hp : ∀ e∈positiveSupport types x, src e∈states ∧ dst e∈states := by
    intro e h
    exact he e ((List.mem_filter.mp h).1)
  unfold checkCounts finiteFeasibleOnSupport
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    connectedSupportCheck_iff src dst s (positiveSupport types x) states hs hp]
  constructor
  · rintro ⟨⟨⟨hc,hb⟩,hm⟩,hw⟩
    exact ⟨positiveSupport_enumerated types x,hc,actual_support_constraints types x,hb,hm,hw⟩
  · rintro ⟨_,hc,_,hb,hm,hw⟩
    exact ⟨⟨⟨hc,hb⟩,hm⟩,hw⟩

/-- A supplied count assignment is accepted precisely when some support
makes the finite linear model feasible. Its support cannot be forged. -/
theorem checkCounts_exists_support [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (he : ∀ e∈types, src e∈states ∧ dst e∈states) :
    checkCounts src dst label weight types states labels x s t multiplicity charge = true ↔
      ∃ P, finiteFeasibleOnSupport src dst label weight types P states labels x s t multiplicity charge := by
  rw [checkCounts_iff src dst label weight types states labels x s t multiplicity charge hs he]
  constructor
  · intro h
    exact ⟨_,h⟩
  · rintro ⟨P,hP,hc,hsup,hb,hm,hw⟩
    exact ⟨positiveSupport_enumerated types x,
      (support_connected_constraints src dst s types P x hP hsup).mp hc,
      actual_support_constraints types x,hb,hm,hw⟩

/-- Certified count checker implies a real directed arc occurrence trail,
with exactly the supplied edge counts, emissions and objective. -/
theorem checkedCounts_walk [DecidableEq E] [BEq E] [LawfulBEq E] [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hnt : types.Nodup) (hs : s∈states) (ht : t∈states)
    (he : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hl : ∀ e∈types, label e∈labels)
    (hm : ∀ a, a∉labels → multiplicity a=0)
    (h : checkCounts src dst label weight types states labels x s t multiplicity charge=true) :
    ∃ w : List E, (∀ e, edgeCount e w=if e∈types then x e else 0) ∧
      Walk src dst s t w ∧ (∀ a, labelCount label a w=multiplicity a) ∧ weighted weight w=charge := by
  have hP := (checkCounts_iff src dst label weight types states labels x s t multiplicity charge hs he).mp h
  have hP' := (finiteFeasible_iff src dst label weight types (positiveSupport types x)
    states labels x s t multiplicity charge hs ht he hl hm).mp hP
  exact (supportFlow_iff src dst label weight types x hnt s t multiplicity charge).mp ⟨_,hP'⟩

#print axioms checkCounts_iff
#print axioms checkCounts_exists_support
#print axioms checkedCounts_walk
end DirectedEuler
