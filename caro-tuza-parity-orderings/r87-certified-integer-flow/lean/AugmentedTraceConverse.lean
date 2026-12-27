import AugmentedTrace

namespace ParityAutomaton

theorem getElem_append_here {α : Type} (pre : List α) (a : α) (rest : List α) :
    (pre ++ a::rest)[pre.length]? = some a := by
  induction pre with
  | nil => rfl
  | cons x xs ih => exact ih

/-- All finite accepted traces yield allowed augmented edge occurrences,
with exact emitted word, weight, and appropriate cover cursor. -/
theorem FiniteCoverTrace.toArcWalk {n C cover B L K q w c prof}
    (h : FiniteCoverTrace n C cover B L K q w c prof) (pre : CoverProfile) :
    ∃ t : finiteState n, ∃ es : List (TraceArc n),
      ArcWalk (q,pre.length) (t,(pre++prof).length) es ∧
      (∀ e∈es, allowedArc cover K (pre++prof) e) ∧
      emittedWord es=w ∧ traceWeight C B L es=c ∧
      (∀ a : Fin n, (decodeFlags (t a)).live=false) := by
  induction h generalizing pre with
  | nil q hn =>
    exact ⟨q,[],by simpa using ArcWalk.nil (q,pre.length),by simp,rfl,rfl,hn⟩
  | cons q r a as c rest hs ht ih =>
    by_cases hc : cover a.val = true
    · let ab := (a.val,transitionSignature (embedState q) (embedState r) (K a.val))
      obtain ⟨t,es,hw,ha,he,hc',hn⟩ := ih (pre++[ab])
      let e : TraceArc n := ⟨(q,pre.length),(r,pre.length+1),a⟩
      have hprof : pre++flagCoverProfileStep cover K (embedState q) (embedState r) a.val rest =
          (pre++[ab])++rest := by simp [flagCoverProfileStep,hc,ab,List.append_assoc]
      have hwalk : ArcWalk e.dst (t,(pre++flagCoverProfileStep cover K
          (embedState q) (embedState r) a.val rest).length) es := by
        rw [hprof]
        simpa [e] using hw
      refine ⟨t,e::es,ArcWalk.cons e hwalk,?_,?_,?_,hn⟩
      · intro f hf
        rcases List.mem_cons.mp hf with h|h
        · subst f
          refine ⟨hs,?_⟩
          simp only [e,hc,if_true]
          simp [flagCoverProfileStep,hc,arcProfile]
        · rw [hprof]
          exact ha f h
      · simp [emittedWord,e,← he]
      · simp [traceWeight,arcCharge,e,← hc']
    · obtain ⟨t,es,hw,ha,he,hc',hn⟩ := ih pre
      let e : TraceArc n := ⟨(q,pre.length),(r,pre.length),a⟩
      have hprof : flagCoverProfileStep cover K (embedState q) (embedState r) a.val rest=rest := by
        simp [flagCoverProfileStep,hc]
      have hwalk : ArcWalk e.dst (t,(pre++flagCoverProfileStep cover K
          (embedState q) (embedState r) a.val rest).length) es := by rwa [hprof]
      refine ⟨t,e::es,ArcWalk.cons e hwalk,?_,?_,?_,hn⟩
      · intro f hf
        rcases List.mem_cons.mp hf with h|h
        · subst f
          exact ⟨hs,by simp [e,hc]⟩
        · rw [hprof]
          exact ha f h
      · simp [emittedWord,e,← he]
      · simp [traceWeight,arcCharge,e,← hc']

theorem ArcWalk.pastExact_final {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (hw : ArcWalk s t es) (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (ha : ∀ e∈es, allowedArc cover K desired e)
    (past : List Nat) (hp : pastExact (embedState s.1) past) :
    pastExact (embedState t.1) (past++emittedWord es) := by
  induction hw generalizing past with
  | nil q => simpa [emittedWord] using hp
  | cons e hw ih =>
    have hstep : step (embedState e.src.1) (embedState e.dst.1) e.emit.val :=
      (finiteStep_iff _ _ _).mp (ha e List.mem_cons_self).1
    have hh := ih (fun e he => ha e (List.mem_cons_of_mem _ he)) (past++[e.emit.val])
      (past_step_exact _ _ _ _ hp hstep)
    simpa [emittedWord,List.append_assoc] using hh

theorem terminalFinite_exact {n : Nat} (q : finiteState n)
    (m : Nat → Nat) (w : List Nat)
    (hm : ∀ a, m a=count a w)
    (hp : pastExact (embedState q) w)
    (ht : ∀ a : Fin n, (decodeFlags (q a)).live=false) :
    q=terminalFinite n m := by
  funext a
  have h := hp a.val
  have hP : (decodeFlags (q a)).parity=(m a.val % 2 == 1) := by
    simpa [embedState,a.isLt,← hm] using h.2
  have hS : (decodeFlags (q a)).seen=(m a.val != 0) := by
    simpa [embedState,a.isLt,← hm] using h.1
  rw [← encode_decode (q a)]
  unfold terminalFinite
  congr
  cases hh : decodeFlags (q a)
  simp [hh] at hP hS
  have hT := ht a
  simp [hh] at hT
  simp [hP,hS,hT]

/-- Converse: with exact multiplicities, an accepted finite trace yields
an actual augmented walk from the exact start to the exact terminal. -/
theorem finite_trace_walk {n : Nat}
    (C cover : Nat → Bool) (B : Bool) (L K : Nat → List Nat)
    (m : Nat → Nat) (w : List Nat) (c : Nat) (desired : CoverProfile)
    (hm : ∀ a, m a=count a w)
    (ht : FiniteCoverTrace n C cover B L K (startFinite n m) w c desired) :
    ∃ es : List (TraceArc n),
      ArcWalk (startFinite n m,0) (terminalFinite n m,desired.length) es ∧
      (∀ e∈es, allowedArc cover K desired e) ∧ emittedWord es=w ∧
      traceWeight C B L es=c := by
  obtain ⟨t,es,hw,ha,he,hc,hn⟩ := ht.toArcWalk []
  simp only [List.length_nil,List.nil_append] at hw ha
  have hp := hw.pastExact_final cover K desired ha [] (start_fresh n m)
  rw [List.nil_append,he] at hp
  have hT := terminalFinite_exact t m w hm hp hn
  subst t
  exact ⟨es,hw,ha,he,hc⟩

#print axioms getElem_append_here
#print axioms FiniteCoverTrace.toArcWalk
#print axioms ArcWalk.pastExact_final
#print axioms terminalFinite_exact
#print axioms finite_trace_walk
end ParityAutomaton
