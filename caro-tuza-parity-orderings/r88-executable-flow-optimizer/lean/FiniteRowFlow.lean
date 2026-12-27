/- SPDX-License-Identifier: MIT -/
import AllowedArcUniverse

namespace ParityAutomaton
open _root_.DirectedEuler

instance traceArcBEq (n : Nat) : BEq (TraceArc n) :=
  ⟨fun a b => decide (a=b)⟩
instance traceArcLawfulBEq (n : Nat) : LawfulBEq (TraceArc n) where
  eq_of_beq h := of_decide_eq_true h
  rfl := by simp [BEq.beq]

theorem candidate_source_cursor {n r : Nat} {cover : Nat → Bool}
    {e : TraceArc n} (h : e∈candidateArcs n r cover) : e.src.2≤r := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact (cursorStates_mem n r p.1).mp ((cross_mem _ _ _ _).mp hp).1

theorem allowedArc_dst_cursor {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n)
    (he : e∈allowedArcs n cover K desired) : e.dst.2≤desired.length := by
  have hm := (allowedArcs_mem cover K desired e).mp he
  have hs := candidate_source_cursor hm.1
  have ha := hm.2.2
  by_cases hcov : cover e.emit.val=true
  · rw [if_pos hcov] at ha
    have hl : e.src.2<desired.length := by
      by_cases hn : e.src.2<desired.length
      · exact hn
      · have hnone : desired[e.src.2]?=none := List.getElem?_eq_none (by omega)
        rw [hnone] at ha
        simp at ha
    omega
  · rw [if_neg hcov] at ha
    omega

theorem allowedArc_endpoint_membership {n : Nat} (cover : Nat → Bool) (K : Nat → List Nat)
    (desired : CoverProfile) (e : TraceArc n)
    (he : e∈allowedArcs n cover K desired) :
    e.src∈cursorStates n desired.length ∧ e.dst∈cursorStates n desired.length :=
  ⟨(cursorStates_mem _ _ _).mpr (candidate_source_cursor ((allowedArcs_mem cover K desired e).mp he).1),
   (cursorStates_mem _ _ _).mpr (allowedArc_dst_cursor cover K desired e he)⟩

theorem emission_labelCount {n : Nat} (es : List (TraceArc n)) (a : Nat) :
    labelCount (fun e : TraceArc n => e.emit.val) a es = count a (emittedWord es) := by
  unfold labelCount count emittedWord
  rw [List.countP_map]
  apply List.countP_congr
  intro e _
  simp

def finiteRowFeasible {n : Nat} (C cover : Nat → Bool) (B : Bool)
    (L K : Nat → List Nat) (m : Nat → Nat) (desired : CoverProfile) (c : Nat) : Prop :=
  ∃ P x, finiteFeasibleOnSupport TraceArc.src TraceArc.dst (fun e : TraceArc n => e.emit.val)
    (arcCharge C B L) (allowedArcs n cover K desired) P
    (cursorStates n desired.length) (List.range n) x
    (startFinite n m,0) (terminalFinite n m,desired.length) m c

/-- Exact local finite integer-support model with a bounded list of actual
legal arcs, finite state/label universes, and no assumed Euler theorem. -/
theorem finiteRowFeasible_iff {n : Nat}
    (C cover : Nat → Bool) (B : Bool) (L K : Nat → List Nat)
    (m : Nat → Nat) (desired : CoverProfile) (c : Nat)
    (hm : ∀ a, n≤a → m a=0) :
    finiteRowFeasible (n:=n) C cover B L K m desired c ↔
      ∃ w, (∀ a, m a=count a w) ∧
        FiniteCoverTrace n C cover B L K (startFinite n m) w c desired := by
  unfold finiteRowFeasible
  have hS := (cursorStates_mem n desired.length (startFinite n m,0)).mpr (by simp)
  have hT := (cursorStates_mem n desired.length (terminalFinite n m,desired.length)).mpr (Nat.le_refl _)
  rw [finiteSupportFlow_exists_iff TraceArc.src TraceArc.dst
    (fun e : TraceArc n => e.emit.val) (arcCharge C B L) _ (allowedArcs_nodup _ _ _ _)
    _ _ _ _ _ _ hS hT
    (fun e he => allowedArc_endpoint_membership cover K desired e he)
    (fun e _ => List.mem_range.mpr e.emit.isLt)
    (fun a ha => hm a (by simpa [List.mem_range] using ha))]
  constructor
  · rintro ⟨es,hmem,hw,hl,hc⟩
    have hwalk := DirectedEuler.Walk.augmented hw
    have ha : ∀ e ∈ es, allowedArc cover K desired e :=
      fun e he => ((allowedArcs_mem cover K desired e).mp (hmem e he)).2
    have ht := hwalk.finiteTrace C cover B L K desired ha
      (fun a => terminalFinite_dead n m a) rfl
    have hc' : traceWeight C B L es=c := hc
    rw [hc'] at ht
    refine ⟨emittedWord es,?_,by simpa using ht⟩
    intro a
    exact (hl a).symm.trans (emission_labelCount es a)
  · rintro ⟨w,hw,ht⟩
    obtain ⟨es,hwalk,ha,he,hc⟩ := finite_trace_walk C cover B L K m w c desired hw ht
    refine ⟨es,hwalk.mem_allowedArcs cover K desired ha rfl,hwalk.directed,?_,hc⟩
    intro a
    rw [emission_labelCount,he,←hw a]

theorem rowLabel_zero_outside {k m t : Nat} (base : Fin m → Fin t)
    (X : Fin m → Fin k → Bool) (a : Nat) (ha : labelBound k t≤a) :
    rowLabel base X a=0 := by
  unfold rowLabel count
  apply List.countP_eq_zero.mpr
  intro b hb
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  have h := refined_label_bound base X v
  simp
  omega

/-- Complete local reduction for the actual refined graph. Allowed arc
universe, support choices and all balance and multiplicity rows are
finite and explicit. No external Euler assumption or opaque feasibility
oracle is present in this equivalence. -/
theorem rowAcceptance_finiteFlow_iff {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile) :
    rowAcceptance base B X D typeB desired charge prof ↔
      prof.map Prod.fst=desired.map Fin.val ∧
      finiteRowFeasible (n:=labelBound k t) (fun a => !(coverLabel k a)) (coverLabel k) typeB
        (neighborLists (labelBound k t) (refinedAdj k t B D))
        (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D)))
        (rowLabel base X) prof charge := by
  unfold rowAcceptance
  exact and_congr_right (fun _ => (finiteRowFeasible_iff _ _ _ _ _ _ _ _
    (rowLabel_zero_outside base X)).symm)

theorem support_count_bound (n : Nat) (cover : Nat → Bool)
    (K : Nat → List Nat) (prof : CoverProfile) :
    (allSupports (allowedArcs n cover K prof)).length ≤ 2^(6^n*(prof.length+1)*(2*n)) := by
  rw [allSupports_length]
  exact Nat.pow_le_pow_right (by decide) (allowedArcs_length n cover K prof)

#print axioms candidate_source_cursor
#print axioms allowedArc_dst_cursor
#print axioms allowedArc_endpoint_membership
#print axioms emission_labelCount
#print axioms finiteRowFeasible_iff
#print axioms rowLabel_zero_outside
#print axioms rowAcceptance_finiteFlow_iff
#print axioms support_count_bound
end ParityAutomaton
