import ExecutableEuler
import FiniteCountChecker
namespace DirectedEuler

variable {E V T : Type}

/-- Validate supplied integer counts and deterministically reconstruct an
actual directed edge word. Invalid certificates return none. -/
def checkedExtract [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) : Option (List E) :=
  if checkCounts src dst label weight types states labels x s t multiplicity charge then
    eulerExec src dst (expandCounts types x) s t
  else none

theorem checkedExtract_sound [DecidableEq E] [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat) (w : List E)
    (hnt : types.Nodup) (hs : s∈states) (ht : t∈states)
    (he : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hl : ∀ e∈types, label e∈labels) (hm : ∀ a, a∉labels → multiplicity a=0)
    (h : checkedExtract src dst label weight types states labels x s t multiplicity charge=some w) :
    (∀ e, edgeCount e w=if e∈types then x e else 0) ∧
      Walk src dst s t w ∧ (∀ a, labelCount label a w=multiplicity a) ∧
      weighted weight w=charge := by
  unfold checkedExtract at h
  by_cases hc : checkCounts src dst label weight types states labels x s t multiplicity charge=true
  · rw [if_pos hc] at h
    obtain ⟨hperm,hwalk⟩ := eulerExec_sound src dst (expandCounts types x) s t w h
    have hP := (checkCounts_iff src dst label weight types states labels x s t multiplicity charge hs he).mp hc
    have hP' := (finiteFeasible_iff src dst label weight types (positiveSupport types x) states labels
      x s t multiplicity charge hs ht he hl hm).mp hP
    refine ⟨?_,hwalk,?_,?_⟩
    · intro e
      rw [← edgeCount_perm e hperm,edgeCount_expand types x e hnt]
    · intro a
      rw [← labelCount_perm label a hperm,labelCount_expand,hP'.2.2.2.2.1]
    · rw [← weighted_perm weight hperm,weighted_expand,hP'.2.2.2.2.2]
  · simp [hc] at h

theorem checkedExtract_success [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (ht : t∈states)
    (he : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hl : ∀ e∈types, label e∈labels) (hm : ∀ a, a∉labels → multiplicity a=0)
    (h : checkCounts src dst label weight types states labels x s t multiplicity charge=true) :
    ∃ w, checkedExtract src dst label weight types states labels x s t multiplicity charge=some w := by
  have hP := (checkCounts_iff src dst label weight types states labels x s t multiplicity charge hs he).mp h
  have hP' := (finiteFeasible_iff src dst label weight types (positiveSupport types x) states labels
    x s t multiplicity charge hs ht he hl hm).mp hP
  have hb : ∀ v, balance src dst (expandCounts types x) v=delta s v-delta t v := by
    intro v
    rw [balance_expand,hP'.2.2.2.1]
  have hc := (support_expand_iff src dst s types x).mpr hP'.2.1
  obtain ⟨w,hw⟩ := eulerExec_success src dst (expandCounts types x) s t hb hc
  exact ⟨w,by simp [checkedExtract,h,hw]⟩

theorem checkedExtract_iff [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (ht : t∈states)
    (he : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hl : ∀ e∈types, label e∈labels) (hm : ∀ a, a∉labels → multiplicity a=0) :
    (∃ w, checkedExtract src dst label weight types states labels x s t multiplicity charge=some w) ↔
      checkCounts src dst label weight types states labels x s t multiplicity charge=true := by
  constructor
  · rintro ⟨w,h⟩
    by_cases hc : checkCounts src dst label weight types states labels x s t multiplicity charge=true
    · exact hc
    · simp [checkedExtract,hc] at h
  · exact checkedExtract_success src dst label weight types states labels x s t multiplicity charge hs ht he hl hm

theorem checkedExtract_none_iff [DecidableEq V] [DecidableEq T]
    (src dst : E→V) (label : E→T) (weight : E→Nat) (types : List E)
    (states : List V) (labels : List T) (x : E→Nat)
    (s t : V) (multiplicity : T→Nat) (charge : Nat)
    (hs : s∈states) (ht : t∈states)
    (he : ∀ e∈types, src e∈states ∧ dst e∈states)
    (hl : ∀ e∈types, label e∈labels) (hm : ∀ a, a∉labels → multiplicity a=0) :
    checkedExtract src dst label weight types states labels x s t multiplicity charge=none ↔
      checkCounts src dst label weight types states labels x s t multiplicity charge=false := by
  constructor
  · intro h
    cases hc : checkCounts src dst label weight types states labels x s t multiplicity charge with
    | false => rfl
    | true =>
      obtain ⟨w,h'⟩ := checkedExtract_success src dst label weight types states labels x s t
        multiplicity charge hs ht he hl hm hc
      rw [h] at h'
      contradiction
  · intro h
    simp [checkedExtract,h]

#print axioms checkedExtract_sound
#print axioms checkedExtract_success
#print axioms checkedExtract_iff
#print axioms checkedExtract_none_iff
end DirectedEuler
