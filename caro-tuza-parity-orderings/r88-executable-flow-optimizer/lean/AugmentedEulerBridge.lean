import AugmentedTraceConverse
import DirectedEuler

namespace ParityAutomaton

theorem ArcWalk.directed {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (h : ArcWalk s t es) : DirectedEuler.Walk TraceArc.src TraceArc.dst s t es := by
  induction h with
  | nil q => exact .nil q
  | cons e h ih => exact .cons e ih

theorem DirectedEuler.Walk.augmented {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (h : DirectedEuler.Walk TraceArc.src TraceArc.dst s t es) : ArcWalk s t es := by
  induction h with
  | nil q => exact .nil q
  | cons e h ih => exact .cons e ih

/-- Conditions on a multiset of actual augmented automaton arc occurrences.
The balance equation and weak-support connectivity are precisely Euler's
criterion, including parallel copies and loops. -/
def flowAccepted {n : Nat} [DecidableEq (AugState n)]
    (cover : Nat → Bool) (K : Nat → List Nat) (m : Nat → Nat)
    (desired : CoverProfile) (es : List (TraceArc n)) : Prop :=
  let s := (startFinite n m,0)
  let t := (terminalFinite n m,desired.length)
  (∀ e∈es, allowedArc cover K desired e) ∧
    (∀ a, m a=count a (emittedWord es)) ∧
    (∀ v, DirectedEuler.balance TraceArc.src TraceArc.dst es v =
      DirectedEuler.delta s v - DirectedEuler.delta t v) ∧
    DirectedEuler.SupportConnected TraceArc.src TraceArc.dst s es

/-- Exact if-and-only-if reduction from feasible finite traces to balanced
connected finite augmented edge occurrences with assigned multiplicities. -/
theorem trace_euler_iff {n : Nat} [DecidableEq (AugState n)]
    (C cover : Nat → Bool) (B : Bool) (L K : Nat → List Nat)
    (m : Nat → Nat) (desired : CoverProfile) (c : Nat) :
    (∃ w, (∀ a, m a=count a w) ∧
      FiniteCoverTrace n C cover B L K (startFinite n m) w c desired) ↔
    ∃ es : List (TraceArc n), flowAccepted cover K m desired es ∧
      traceWeight C B L es=c := by
  constructor
  · rintro ⟨w,hm,ht⟩
    obtain ⟨es,hw,ha,he,hc⟩ := finite_trace_walk C cover B L K m w c desired hm ht
    have hd := (DirectedEuler.euler_iff TraceArc.src TraceArc.dst es _ _).mp
      ⟨es,List.Perm.refl _,hw.directed⟩
    refine ⟨es,⟨ha,?_,hd⟩,hc⟩
    intro a
    rw [he,hm a]
  · rintro ⟨es,⟨ha,hm,hb,hcon⟩,hc⟩
    obtain ⟨walk,hp,hw⟩ := DirectedEuler.euler_trail TraceArc.src TraceArc.dst es
      (startFinite n m,0) (terminalFinite n m,desired.length) hb hcon
    rw [← hc]
    exact multiset_walk_trace C cover B L K m desired es walk hp (DirectedEuler.Walk.augmented hw) ha hm

/-- Concrete specialization: row acceptance in the refined physical local
graph model is equivalent to balanced connected allowed arc multiplicities,
with exact profile order and numeric objective. -/
theorem rowAcceptance_euler_iff {k m t : Nat}
    [DecidableEq (AugState (labelBound k t))]
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile) :
    rowAcceptance base B X D typeB desired charge prof ↔
      prof.map Prod.fst=desired.map Fin.val ∧
      ∃ es : List (TraceArc (labelBound k t)),
        flowAccepted (coverLabel k)
          (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D)))
          (rowLabel base X) prof es ∧
        traceWeight (fun a => !(coverLabel k a)) typeB
          (neighborLists (labelBound k t) (refinedAdj k t B D)) es=charge := by
  unfold rowAcceptance
  exact and_congr_right (fun _ => trace_euler_iff _ _ _ _ _ _ _ _)

#print axioms ArcWalk.directed
#print axioms DirectedEuler.Walk.augmented
#print axioms trace_euler_iff
#print axioms rowAcceptance_euler_iff
end ParityAutomaton
