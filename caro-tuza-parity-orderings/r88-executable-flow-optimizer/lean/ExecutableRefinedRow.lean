/- SPDX-License-Identifier: MIT -/
import ExecutableLabelLift

namespace ParityAutomaton
open _root_.DirectedEuler

def extractRowArcs {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat) : Option (List (TraceArc (labelBound k t))) :=
  let n := labelBound k t
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  if prof.map Prod.fst=desired.map Fin.val then
    checkedExtract TraceArc.src TraceArc.dst (fun e : TraceArc n => e.emit.val)
      (arcCharge (fun a => !(cover a)) typeB L) (allowedArcs n cover K prof)
      (cursorStates n prof.length) (List.range n) x
      (startFinite n (rowLabel base X),0) (terminalFinite n (rowLabel base X),prof.length)
      (rowLabel base X) charge
  else none

theorem extractRowArcs_success {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat)
    (h : rowCountCheck base B X D typeB desired charge prof x=true) :
    ∃ es, extractRowArcs base B X D typeB desired charge prof x=some es := by
  unfold rowCountCheck at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨es,hes⟩ := checkedExtract_success TraceArc.src TraceArc.dst
    (fun e : TraceArc (labelBound k t) => e.emit.val)
    (arcCharge (fun a => !(coverLabel k a)) typeB (neighborLists (labelBound k t) (refinedAdj k t B D)))
    (allowedArcs (labelBound k t) (coverLabel k)
      (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D))) prof)
    (cursorStates (labelBound k t) prof.length) (List.range (labelBound k t)) x
    (startFinite (labelBound k t) (rowLabel base X),0)
    (terminalFinite (labelBound k t) (rowLabel base X),prof.length) (rowLabel base X) charge
    ((cursorStates_mem _ _ _).mpr (by simp))
    ((cursorStates_mem _ _ _).mpr (Nat.le_refl _))
    (fun e he => allowedArc_endpoint_membership _ _ _ e he)
    (fun e _ => List.mem_range.mpr e.emit.isLt)
    (fun a ha=>rowLabel_zero_outside base X a (by simpa [List.mem_range] using ha)) h.2
  exact ⟨es,by simp only [extractRowArcs,if_pos h.1]; exact hes⟩

theorem extractRowArcs_sound {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat) (es : List (TraceArc (labelBound k t)))
    (h : extractRowArcs base B X D typeB desired charge prof x=some es) :
    prof.map Prod.fst=desired.map Fin.val ∧
      (∀ a, rowLabel base X a=count a (emittedWord es)) ∧
      FiniteCoverTrace (labelBound k t) (fun a=>!(coverLabel k a)) (coverLabel k) typeB
        (neighborLists (labelBound k t) (refinedAdj k t B D))
        (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D)))
        (startFinite (labelBound k t) (rowLabel base X)) (emittedWord es) charge prof := by
  unfold extractRowArcs at h
  by_cases hprof : prof.map Prod.fst=desired.map Fin.val
  · rw [if_pos hprof] at h
    let types := allowedArcs (labelBound k t) (coverLabel k)
      (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D))) prof
    obtain ⟨hcounts,hwalk,hm,hw⟩ := checkedExtract_sound TraceArc.src TraceArc.dst
      (fun e : TraceArc (labelBound k t) => e.emit.val)
      (arcCharge (fun a => !(coverLabel k a)) typeB (neighborLists (labelBound k t) (refinedAdj k t B D)))
      types (cursorStates (labelBound k t) prof.length) (List.range (labelBound k t)) x
      (startFinite (labelBound k t) (rowLabel base X),0)
      (terminalFinite (labelBound k t) (rowLabel base X),prof.length) (rowLabel base X) charge es
      (allowedArcs_nodup _ _ _ _)
      ((cursorStates_mem _ _ _).mpr (by simp))
      ((cursorStates_mem _ _ _).mpr (Nat.le_refl _))
      (fun e he => allowedArc_endpoint_membership _ _ _ e he)
      (fun e _ => List.mem_range.mpr e.emit.isLt)
      (fun a ha=>rowLabel_zero_outside base X a (by simpa [List.mem_range] using ha)) h
    have hmem : ∀ e∈es, e∈types := by
      intro e he
      by_cases ht : e∈types
      · exact ht
      · have hz : edgeCount e es=0 := by rw [hcounts,if_neg ht]
        have hzero := List.countP_eq_zero.mp hz e he
        simp at hzero
    have ha := fun e he => ((allowedArcs_mem _ _ _ _).mp (hmem e he)).2
    have htrace := (DirectedEuler.Walk.augmented hwalk).finiteTrace
      (fun a=>!(coverLabel k a)) (coverLabel k) typeB
      (neighborLists (labelBound k t) (refinedAdj k t B D))
      (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D)))
      prof ha (terminalFinite_dead _ _) rfl
    have hc : traceWeight (fun a=>!(coverLabel k a)) typeB
      (neighborLists (labelBound k t) (refinedAdj k t B D)) es=charge := hw
    rw [hc] at htrace
    refine ⟨hprof,?_,by simpa using htrace⟩
    intro a
    rw [←emission_labelCount]
    exact (hm a).symm
  · simp [hprof] at h

/-- Physically reconstruct the vertex permutation from a supplied count
certificate: checked Euler word followed by deterministic label lifting. -/
def extractLocalOrder {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat) : Option (List (LocalVertex k m)) := do
  let es ← extractRowArcs base B X D typeB desired charge prof x
  liftWordExec (refinedLabel base X) (localVertices k m) (emittedWord es)

theorem extractLocalOrder_success {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat)
    (h : rowCountCheck base B X D typeB desired charge prof x=true) :
    ∃ order, extractLocalOrder base B X D typeB desired charge prof x=some order := by
  obtain ⟨es,hes⟩ := extractRowArcs_success base B X D typeB desired charge prof x h
  obtain ⟨_,hm,_⟩ := extractRowArcs_sound base B X D typeB desired charge prof x es hes
  obtain ⟨order,ho⟩ := (liftWordExec_iff (refinedLabel base X) (localVertices k m) (emittedWord es)).mpr hm
  exact ⟨order,by simp [extractLocalOrder,hes,ho]⟩

/-- Every actual returned local vertex list, not merely some witness,
has the precise requested cost, cover subsequence and profile. -/
theorem extractLocalOrder_sound {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (x : TraceArc (labelBound k t) → Nat) (order : List (LocalVertex k m))
    (h : extractLocalOrder base B X D typeB desired charge prof x=some order) :
    (localVertices k m).Perm order ∧
    order.filter localCover=desired.map Sum.inl ∧
    physicalObjective (fun a => !(coverLabel k a)) typeB (localAdj B X E) (refinedLabel base X) [] order=charge ∧
    physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] order=prof := by
  unfold extractLocalOrder at h
  cases he : extractRowArcs base B X D typeB desired charge prof x with
  | none => simp [he] at h
  | some es =>
    simp only [he] at h
    obtain ⟨hperm,hword⟩ := liftWordExec_sound (refinedLabel base X) (localVertices k m) (emittedWord es) order h
    obtain ⟨hprof,hm,ht⟩ := extractRowArcs_sound base B X D typeB desired charge prof x es he
    let lab := refinedLabel base X
    let A := localAdj B X E
    let H := refinedAdj k t B D
    let cover := coverLabel k
    let C := fun a=>!(cover a)
    let L := neighborLists (labelBound k t) H
    let K := neighborLists (labelBound k t) (restrictedAdj cover H)
    have hH := refined_homogeneous base B X E D hbase
    have hn := localVertices_nodup k m
    have ho := hperm.nodup_iff.mp hn
    obtain ⟨other,hp,heq,hcost,hprofile⟩ :=
      (finite_typed_cover_acceptance lab A H hH C cover typeB L K
        (refined_exactLists k t B D) (refined_restrictedLists k t B D)
        (localVertices k m) (labelBound k t) (emittedWord es) hn charge prof ht.wordBound).mp ⟨hm,ht⟩
    have hon := hp.nodup_iff.mp hn
    have hcost' : physicalObjective C typeB A lab [] order=charge := by
      rw [physical_objective_exact lab A H hH C typeB [] order (by simpa using ho),hword,
        ←heq,←physical_objective_exact lab A H hH C typeB [] other (by simpa using hon),hcost]
    have hprofile' : physicalCoverProfile lab A cover [] order=prof := by
      rw [physical_profile_exact lab A H cover hH [] order (by simpa using ho),hword,
        ←heq,←physical_profile_exact lab A H cover hH [] other (by simpa using hon),hprofile]
    refine ⟨hperm,?_,hcost',hprofile'⟩
    rw [←refined_cover_filter base X order]
    apply physical_cover_order_exact lab A cover (localVertices k m) order (desired.map Sum.inl)
      hperm (fun u _ v _ hu hv hh => cover_refined_inj base X u v hu hv hh)
    · intro v hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      exact ⟨localVertices_all _,coverLabel_refined base X _⟩
    · rw [hprofile',hprof,mapped_cover_labels base X desired]

/-- A returned count entry in the exact reference table always yields an
actual optimal-for-signature executable witness. -/
theorem referenceEntry_extract {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (e : CountEntry (labelBound k t))
    (he : e∈referenceLocalTable base B X D typeB desired) :
    ∃ prof x order, e=countEntry prof e.cost x ∧
      extractLocalOrder base B X D typeB desired e.cost prof x=some order ∧
      (localVertices k m).Perm order ∧ order.filter localCover=desired.map Sum.inl ∧
      physicalObjective (fun a => !(coverLabel k a)) typeB (localAdj B X E) (refinedLabel base X) [] order=e.cost ∧
      physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] order=prof ∧
      ∀ c p, physicalRow base B X E typeB desired c p → e.signature=profileFlags p → e.cost≤c := by
  obtain ⟨prof,x,heq,hc,_⟩ := referenceLocalTable_sound base B X E D hbase typeB desired e he
  obtain ⟨order,ho⟩ := extractLocalOrder_success base B X D typeB desired e.cost prof x hc
  obtain ⟨hp,hcover,hcost,hprofile⟩ := extractLocalOrder_sound base B X E D hbase typeB desired e.cost prof x order ho
  refine ⟨prof,x,order,heq,ho,hp,hcover,hcost,hprofile,?_⟩
  exact fun c p h hs=>referenceLocalTable_minimum base B X E D hbase typeB desired e he c p h hs

#print axioms extractRowArcs_success
#print axioms extractRowArcs_sound
#print axioms extractLocalOrder_success
#print axioms extractLocalOrder_sound
#print axioms referenceEntry_extract
end ParityAutomaton
