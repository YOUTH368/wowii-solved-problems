/- SPDX-License-Identifier: MIT -/
import FiniteArcUniverse
import FiniteConstraints

namespace ParityAutomaton

def finiteStepBool {n : Nat} (q r : finiteState n) (a : Fin n) : Bool :=
  (List.finRange n).all (fun t =>
    if t=a then
      (decodeFlags (q t)).live && (decodeFlags (r t)).seen &&
        ((decodeFlags (r t)).parity == !(decodeFlags (q t)).parity)
    else r t == q t)

theorem finiteStepBool_iff {n : Nat} (q r : finiteState n) (a : Fin n) :
    finiteStepBool q r a = true ↔ finiteStep q r a := by
  unfold finiteStepBool finiteStep
  rw [List.all_eq_true]
  constructor
  · intro h t
    have ht := h t (List.mem_finRange t)
    by_cases he : t=a <;> simpa [he,Bool.and_eq_true,and_assoc] using ht
  · intro h t _
    have ht := h t
    by_cases he : t=a <;> simpa [he,Bool.and_eq_true,and_assoc] using ht

def allowedArcBool {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n) : Bool :=
  finiteStepBool e.src.1 e.dst.1 e.emit &&
    if cover e.emit.val then
      decide (desired[e.src.2]? = some (arcProfile K e) ∧ e.dst.2=e.src.2+1)
    else decide (e.dst.2=e.src.2)

theorem allowedArcBool_iff {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n) :
    allowedArcBool cover K desired e = true ↔ allowedArc cover K desired e := by
  unfold allowedArcBool allowedArc
  rw [Bool.and_eq_true, finiteStepBool_iff]
  by_cases h : cover e.emit.val = true <;> simp [h]

def allowedArcs (n : Nat) (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) : List (TraceArc n) :=
  (candidateArcs n desired.length cover).filter (allowedArcBool cover K desired)

theorem allowedArcs_mem {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n) :
    e ∈ allowedArcs n cover K desired ↔ e ∈ candidateArcs n desired.length cover ∧ allowedArc cover K desired e := by
  rw [allowedArcs,List.mem_filter,allowedArcBool_iff]

theorem allowedArcs_nodup (n : Nat) (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) : (allowedArcs n cover K desired).Nodup :=
  List.filter_sublist.nodup (candidateArcs_nodup n desired.length cover)

theorem allowedArcs_length (n : Nat) (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) :
    (allowedArcs n cover K desired).length ≤ 6^n*(desired.length+1)*(2*n) :=
  by
    rw [← candidateArcs_length n desired.length cover]
    exact List.filter_sublist.length_le

theorem allowedArc_cursor_mono {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n) (h : allowedArc cover K desired e) :
    e.src.2≤e.dst.2 := by
  by_cases he : cover e.emit.val=true
  · have h' := h.2
    rw [if_pos he] at h'
    omega
  · have h' := h.2
    rw [if_neg he] at h'
    omega

theorem ArcWalk.cursor_mono {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (w : ArcWalk s t es) (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (h : ∀ e ∈ es, allowedArc cover K desired e) :
    s.2≤t.2 := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons e w ih =>
    exact Nat.le_trans (allowedArc_cursor_mono cover K desired e (h e List.mem_cons_self))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem ArcWalk.arc_source_le_terminal {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (w : ArcWalk s t es) (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (h : ∀ e ∈ es, allowedArc cover K desired e) :
    ∀ e ∈ es, e.src.2≤t.2 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have htail := fun a ha => h a (List.mem_cons_of_mem _ ha)
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Nat.le_trans (allowedArc_cursor_mono cover K desired _ (h _ List.mem_cons_self))
        (w.cursor_mono cover K desired htail)
    · exact ih htail a ha

theorem ArcWalk.mem_allowedArcs {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (w : ArcWalk s t es) (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (h : ∀ e ∈ es, allowedArc cover K desired e)
    (ht : t.2=desired.length) :
    ∀ e ∈ es, e ∈ allowedArcs n cover K desired := by
  intro e he
  apply (allowedArcs_mem cover K desired e).mpr
  exact ⟨allowedArc_candidate cover K desired e (h e he)
    (ht ▸ w.arc_source_le_terminal cover K desired h e he),h e he⟩

#print axioms finiteStepBool_iff
#print axioms allowedArcBool_iff
#print axioms allowedArcs_mem
#print axioms allowedArcs_nodup
#print axioms allowedArcs_length
#print axioms allowedArc_cursor_mono
#print axioms ArcWalk.cursor_mono
#print axioms ArcWalk.arc_source_le_terminal
#print axioms ArcWalk.mem_allowedArcs
end ParityAutomaton
