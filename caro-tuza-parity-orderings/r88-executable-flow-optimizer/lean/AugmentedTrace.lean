import RefinedLocalRow

namespace ParityAutomaton

abbrev AugState (n : Nat) := finiteState n × Nat

structure TraceArc (n : Nat) where
  src : AugState n
  dst : AugState n
  emit : Fin n

def arcCharge {n : Nat} (C : Nat → Bool) (B : Bool) (L : Nat → List Nat)
    (e : TraceArc n) : Nat :=
  localCharge C B L (embedState e.src.1) (embedState e.dst.1) e.emit.val

def arcProfile {n : Nat} (K : Nat → List Nat) (e : TraceArc n) : Nat × Signature :=
  (e.emit.val, transitionSignature (embedState e.src.1) (embedState e.dst.1) (K e.emit.val))

def allowedArc {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n) : Prop :=
  finiteStep e.src.1 e.dst.1 e.emit ∧
    if cover e.emit.val then
      desired[e.src.2]? = some (arcProfile K e) ∧ e.dst.2 = e.src.2+1
    else e.dst.2 = e.src.2

/-- Explicit directed walk in the finite flag states with a cover cursor. -/
inductive ArcWalk {n : Nat} : AugState n → AugState n → List (TraceArc n) → Prop where
  | nil (q : AugState n) : ArcWalk q q []
  | cons (e : TraceArc n) {t : AugState n} {es : List (TraceArc n)} :
    ArcWalk e.dst t es → ArcWalk e.src t (e::es)

def emittedWord {n : Nat} (es : List (TraceArc n)) : List Nat :=
  es.map (fun e => e.emit.val)

def traceWeight {n : Nat} (C : Nat → Bool) (B : Bool) (L : Nat → List Nat)
    (es : List (TraceArc n)) : Nat :=
  (es.map (arcCharge C B L)).sum

theorem drop_eq_cons_of_getElem {α : Type} (xs : List α) (i : Nat) (a : α)
    (h : xs[i]? = some a) : xs.drop i = a :: xs.drop (i+1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      have he : x=a := by simpa using h
      subst x
      rfl
    | succ i =>
      have hh : xs[i]?=some a := by simpa using h
      simpa using ih i hh

/-- Every accepted augmented edge-list walk gives the actual finite trace,
including precisely the requested remaining cover profile and total charge. -/
theorem ArcWalk.finiteTrace {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (h : ArcWalk s t es) (C cover : Nat → Bool) (B : Bool)
    (L K : Nat → List Nat) (desired : CoverProfile)
    (ha : ∀ e ∈ es, allowedArc cover K desired e)
    (ht : ∀ a : Fin n, (decodeFlags (t.1 a)).live=false)
    (hc : t.2=desired.length) :
    FiniteCoverTrace n C cover B L K s.1 (emittedWord es)
      (traceWeight C B L es) (desired.drop s.2) := by
  induction h with
  | nil q => simpa [emittedWord,traceWeight,hc] using FiniteCoverTrace.nil q.1 ht
  | cons e hr ih =>
    have he := ha e List.mem_cons_self
    have htail := ih (fun e he => ha e (List.mem_cons_of_mem _ he)) ht hc
    have hfull := FiniteCoverTrace.cons _ _ e.emit _ _ _ he.1 htail
    have hp : flagCoverProfileStep cover K (embedState e.src.1)
        (embedState e.dst.1) e.emit.val (desired.drop e.dst.2) =
        desired.drop e.src.2 := by
      by_cases hcover : cover e.emit.val = true
      · have hh : desired[e.src.2]? = some (arcProfile K e) ∧ e.dst.2=e.src.2+1 := by
          simpa [allowedArc,hcover] using he.2
        rw [flagCoverProfileStep,if_pos hcover,hh.2]
        exact (drop_eq_cons_of_getElem desired e.src.2 _ hh.1).symm
      · have hh : e.dst.2=e.src.2 := by
          simpa [allowedArc,hcover] using he.2
        rw [flagCoverProfileStep,if_neg hcover,hh]
    rw [hp] at hfull
    simpa [emittedWord,traceWeight,arcCharge] using hfull

/-- Traversal order cannot change aggregate arc multiplicities or charges. -/
theorem emittedWord_perm {n : Nat} (es fs : List (TraceArc n))
    (h : es.Perm fs) : (emittedWord es).Perm (emittedWord fs) := h.map _

theorem emittedCount_perm {n : Nat} (es fs : List (TraceArc n))
    (h : es.Perm fs) (a : Nat) :
    count a (emittedWord es) = count a (emittedWord fs) := by
  exact (emittedWord_perm es fs h).countP_eq _

theorem traceWeight_perm {n : Nat} (C : Nat → Bool) (B : Bool)
    (L : Nat → List Nat) (es fs : List (TraceArc n)) (h : es.Perm fs) :
    traceWeight C B L es = traceWeight C B L fs := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [traceWeight,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
  | swap a b l => simp [traceWeight,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Terminal flags determined by exact label multiplicities, with no live labels. -/
def terminalFinite (n : Nat) (m : Nat → Nat) : finiteState n :=
  fun a => encodeFlags ⟨m a.val % 2 == 1, m a.val != 0,false⟩

theorem terminalFinite_dead (n : Nat) (m : Nat → Nat) (a : Fin n) :
    (decodeFlags (terminalFinite n m a)).live=false := by
  have hv : validFlags ⟨m a.val % 2 == 1,m a.val != 0,false⟩ := by
    intro h
    have hh : m a.val=0 := by
      by_cases h' : m a.val=0
      · exact h'
      · simp [h'] at h
    simp [hh]
  simp [terminalFinite,decode_encode _ hv]

/-- Concrete accepted path through supplied multiset of arc occurrences
realizes the exact row weight/profile. All multiplicities are explicit. -/
theorem multiset_walk_trace {n : Nat}
    (C cover : Nat → Bool) (B : Bool) (L K : Nat → List Nat)
    (m : Nat → Nat) (desired : CoverProfile) (es walk : List (TraceArc n))
    (hperm : es.Perm walk)
    (hw : ArcWalk (startFinite n m,0) (terminalFinite n m,desired.length) walk)
    (ha : ∀ e ∈ es, allowedArc cover K desired e)
    (hm : ∀ a, m a=count a (emittedWord es)) :
    ∃ w : List Nat, (∀ a, m a=count a w) ∧
      FiniteCoverTrace n C cover B L K (startFinite n m) w
        (traceWeight C B L es) desired := by
  have htrace := hw.finiteTrace C cover B L K desired
    (fun e he => ha e (hperm.mem_iff.mpr he)) (terminalFinite_dead n m) rfl
  refine ⟨emittedWord walk,?_,?_⟩
  · intro a
    rw [hm a,emittedCount_perm es walk hperm]
  · rw [traceWeight_perm C B L es walk hperm]
    simpa using htrace

#print axioms drop_eq_cons_of_getElem
#print axioms ArcWalk.finiteTrace
#print axioms emittedWord_perm
#print axioms emittedCount_perm
#print axioms traceWeight_perm
#print axioms terminalFinite_dead
#print axioms multiset_walk_trace
end ParityAutomaton
