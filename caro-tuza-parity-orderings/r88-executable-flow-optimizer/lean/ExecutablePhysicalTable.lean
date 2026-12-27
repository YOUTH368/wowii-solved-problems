/- SPDX-License-Identifier: MIT -/
import ExecutableRefinedRow

namespace ParityAutomaton
open SixSignatureDP ExactMinPlus

def extractTableEntry {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (e : CountEntry (labelBound k t)) :
    Option (LocalEntry k m) :=
  match e.witness with
  | [(prof,x)] => (extractLocalOrder base B X D typeB desired e.cost prof x).map
      (fun order => ⟨e.signature,e.cost,order⟩)
  | _ => none

def executablePhysicalTable {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t)) :
    List (LocalEntry k m) :=
  (certifiedLocalTable base B X D typeB desired solver).filterMap
    (extractTableEntry base B X D typeB desired)

theorem extractCertifiedEntry_success {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (e : CountEntry (labelBound k t)) (he : e∈certifiedLocalTable base B X D typeB desired solver) :
    ∃ z, extractTableEntry base B X D typeB desired e=some z ∧
      z.signature=e.signature ∧ z.cost=e.cost := by
  obtain ⟨prof,x,heq,hc,_⟩ := acceptedOracleRows_sound base B X D typeB desired solver e
    (prune_subset _ e he)
  obtain ⟨order,ho⟩ := extractLocalOrder_success base B X D typeB desired e.cost prof x hc
  have hw := congrArg Entry.witness heq
  change e.witness=[(prof,x)] at hw
  refine ⟨⟨e.signature,e.cost,order⟩,?_,rfl,rfl⟩
  simp [extractTableEntry,hw,ho]

theorem extractCertifiedEntry_sound {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (e : CountEntry (labelBound k t)) (he : e∈certifiedLocalTable base B X D typeB desired solver)
    (z : LocalEntry k m) (hz : extractTableEntry base B X D typeB desired e=some z) :
    z.signature=e.signature ∧ z.cost=e.cost ∧
      ∃ prof, z.signature=profileFlags prof ∧ (localVertices k m).Perm z.witness ∧
        z.witness.filter localCover=desired.map Sum.inl ∧
        physicalObjective (fun a=>!(coverLabel k a)) typeB (localAdj B X E) (refinedLabel base X) [] z.witness=z.cost ∧
        physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] z.witness=prof := by
  obtain ⟨prof,x,heq,_,_⟩ := acceptedOracleRows_sound base B X D typeB desired solver e
    (prune_subset _ e he)
  have hw := congrArg Entry.witness heq
  change e.witness=[(prof,x)] at hw
  have hsig := congrArg Entry.signature heq
  change e.signature=profileFlags prof at hsig
  unfold extractTableEntry at hz
  rw [hw] at hz
  cases ho : extractLocalOrder base B X D typeB desired e.cost prof x with
  | none => simp [ho] at hz
  | some order =>
    simp [ho] at hz
    subst z
    obtain ⟨hp,hcover,hcost,hprofile⟩ :=
      extractLocalOrder_sound base B X E D hbase typeB desired e.cost prof x order ho
    exact ⟨rfl,rfl,prof,hsig,hp,hcover,hcost,hprofile⟩

/-- Each mapped row retains a literal executable physical permutation.
Soundness requires no completeness assumption on external ILP solver. -/
theorem executablePhysicalTable_sound {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (z : LocalEntry k m) (hz : z∈executablePhysicalTable base B X D typeB desired solver) :
    z∈actualLocalRow base B X E typeB desired := by
  obtain ⟨e,he,hez⟩ := List.mem_filterMap.mp hz
  obtain ⟨_,_,prof,hs,hp,hcover,hcost,hprofile⟩ :=
    extractCertifiedEntry_sound base B X E D hbase typeB desired solver e he z hez
  apply (actualLocalRow_membership base B X E typeB desired z).mpr
  refine ⟨hp,hcover,?_⟩
  cases z
  simp [makeLocalEntry,hcost,hprofile]
  exact hs.symm

/-- With positive-oracle completeness, physical table dominates every
exhaustively enumerated actual local permutation, exactly as R86. -/
theorem executablePhysicalTable_dominates {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (hcomplete : OracleComplete base B X D typeB desired solver) :
    Dominates (executablePhysicalTable base B X D typeB desired solver)
      (actualLocalRow base B X E typeB desired) := by
  intro z hz
  obtain ⟨prof,hs,hrow⟩ := actualLocalRow_to_physical base B X E typeB desired z hz
  have haccept := (refined_local_row_iff base B X E D hbase typeB desired z.cost prof).mpr hrow
  obtain ⟨e,he,heSig,heCost⟩ := certifiedLocalTable_dominates base B X E D hbase typeB desired solver hcomplete z.cost prof haccept
  obtain ⟨y,hy,hys,hyc⟩ := extractCertifiedEntry_success base B X D typeB desired solver e he
  refine ⟨y,List.mem_filterMap.mpr ⟨e,he,hy⟩,?_,?_⟩
  · exact hys.trans (heSig.trans hs.symm)
  · exact hyc ▸ heCost

/-- Unconditional complete physical table for the bounded-reference oracle.
It is now a drop-in replacement (same signature minima) for the old
factorial enumeration, with an exact constructive local order witness. -/
theorem referencePhysicalTable_dominates {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) :
    Dominates (executablePhysicalTable base B X D typeB desired (refinedReferenceOracle base B X D typeB))
      (actualLocalRow base B X E typeB desired) :=
  executablePhysicalTable_dominates base B X E D hbase typeB desired _
    (refinedReferenceOracle_complete base B X D typeB desired)

theorem executablePhysicalTable_size {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t)) :
    (executablePhysicalTable base B X D typeB desired solver).length≤6^desired.length :=
  Nat.le_trans (List.length_filterMap_le _ _) (certifiedLocalTable_size base B X D typeB desired solver)

#print axioms extractCertifiedEntry_success
#print axioms extractCertifiedEntry_sound
#print axioms executablePhysicalTable_sound
#print axioms executablePhysicalTable_dominates
#print axioms referencePhysicalTable_dominates
#print axioms executablePhysicalTable_size
end ParityAutomaton
