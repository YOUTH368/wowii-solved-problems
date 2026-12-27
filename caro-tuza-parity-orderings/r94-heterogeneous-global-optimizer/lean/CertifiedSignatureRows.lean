/- SPDX-License-Identifier: MIT -/
import HeterogeneousEmbedding
import FiniteRowBounds
namespace ParityAutomaton
open SixSignatureDP ExactMinPlus

abbrev SignatureOracle (k m : Nat) := CoverProfile→Option (List (LocalVertex k m))

def checkedSignatureEntry {k m t : Nat} (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (cost : LocalVertex k m→Flag→Nat) (desired : List (Fin k))
    (solver : SignatureOracle k m) (prof : CoverProfile) : Option (LocalEntry k m) :=
  match solver prof with
  | none=>none
  | some ord=>
    if (localVertices k m).Perm ord ∧ ord.filter localCover=desired.map Sum.inl ∧
      physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord=prof
    then some ⟨profileFlags prof,physical_cost_nat cost (localAdj B X E) [] ord,ord⟩
    else none

theorem checkedSignatureEntry_exact {k m t : Nat} (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (cost : LocalVertex k m→Flag→Nat) (desired : List (Fin k))
    (solver : SignatureOracle k m) (prof : CoverProfile) (e : LocalEntry k m) :
    checkedSignatureEntry base B X E cost desired solver prof=some e ↔
      ∃ ord,solver prof=some ord ∧ (localVertices k m).Perm ord ∧
        ord.filter localCover=desired.map Sum.inl ∧
        physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord=prof ∧
        e=⟨profileFlags prof,physical_cost_nat cost (localAdj B X E) [] ord,ord⟩ := by
  unfold checkedSignatureEntry
  cases hs : solver prof with
  | none=>simp
  | some ord=>
    dsimp only
    by_cases h : (localVertices k m).Perm ord ∧ ord.filter localCover=desired.map Sum.inl ∧
        physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord=prof
    · rw [if_pos h]
      simp only [Option.some.injEq]
      constructor
      · intro he
        exact ⟨ord,rfl,h.1,h.2.1,h.2.2,he.symm⟩
      · rintro ⟨u,hu,_,_,_,he⟩
        cases hu
        exact he.symm
    · rw [if_neg h]
      constructor
      · intro he; cases he
      · rintro ⟨u,hu,hp,hco,hpr,_⟩
        cases hu
        exact False.elim (h ⟨hp,hco,hpr⟩)

def checkedSignatureTable {k m t : Nat} (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (cost : LocalVertex k m→Flag→Nat) (desired : List (Fin k))
    (solver : SignatureOracle k m) : List (LocalEntry k m) :=
  prune ((candidateProfiles (desired.map Fin.val)).filterMap
    (checkedSignatureEntry base B X E cost desired solver))

/-- External optimization completeness is explicit, while positive row
witnesses are checked by the exact physical order and objective. -/
def SignatureOracleComplete {k m t : Nat} (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool) (D : Fin t→Fin t→Bool)
    (cost : LocalVertex k m→Flag→Nat) (desired : List (Fin k))
    (solver : SignatureOracle k m) : Prop :=
  ∀ c prof,signatureFlowRow base B X D cost desired c prof →
    ∃ e,checkedSignatureEntry base B X E cost desired solver prof=some e ∧ e.cost≤c

theorem checkedSignatureTable_sound {k m t : Nat} (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (cost : LocalVertex k m→Flag→Nat) (desired : List (Fin k)) (solver : SignatureOracle k m)
    (e : LocalEntry k m) (he : e∈checkedSignatureTable base B X E cost desired solver) :
    (localVertices k m).Perm e.witness ∧ e.witness.filter localCover=desired.map Sum.inl ∧
    e.signature=profileFlags (physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] e.witness) ∧
    e.cost=physical_cost_nat cost (localAdj B X E) [] e.witness := by
  obtain ⟨prof,_,h⟩ := List.mem_filterMap.mp (prune_subset _ e he)
  obtain ⟨ord,_,hp,hco,hpr,rfl⟩ := (checkedSignatureEntry_exact _ _ _ _ _ _ _ _ _).mp h
  exact ⟨hp,hco,congrArg profileFlags hpr.symm,rfl⟩

theorem checkedSignatureTable_dominates {k m t : Nat} (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool) (D : Fin t→Fin t→Bool)
    (hbase : ∀ u v,u≠v→E u v=D (base u) (base v))
    (cost : LocalVertex k m→Flag→Nat) (desired : List (Fin k)) (solver : SignatureOracle k m)
    (hcomp : SignatureOracleComplete base B X E D cost desired solver)
    (c : Nat) (prof : CoverProfile) (hf : signatureFlowRow base B X D cost desired c prof) :
    ∃ e∈checkedSignatureTable base B X E cost desired solver,
      e.signature=profileFlags prof ∧ e.cost≤c := by
  obtain ⟨ord,_,hco,_,hprof⟩ := (signatureFlowRow_iff base B X E D hbase cost desired c prof).mp hf
  have h := physical_profile_enumerated (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord
  rw [hprof,refined_cover_filter base X ord,hco,mapped_cover_labels base X desired] at h
  obtain ⟨e,he,hcost⟩ := hcomp c prof hf
  obtain ⟨_,_,_,_,_,heq⟩ := (checkedSignatureEntry_exact _ _ _ _ _ _ _ _ _).mp he
  have hs : e.signature=profileFlags prof := congrArg Entry.signature heq
  have hm := List.mem_filterMap.mpr ⟨prof,h,he⟩
  obtain ⟨z,hz,hzs,hzc⟩ := prune_dominates _ _ hm
  exact ⟨z,hz,hzs.trans hs,Nat.le_trans hzc hcost⟩

theorem checkedSignatureTable_size {k m t : Nat} (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (cost : LocalVertex k m→Flag→Nat) (desired : List (Fin k)) (solver : SignatureOracle k m) :
    (checkedSignatureTable base B X E cost desired solver).length≤6^desired.length := by
  let table := ((candidateProfiles (desired.map Fin.val)).filterMap
    (checkedSignatureEntry base B X E cost desired solver))
  have hs : ((prune table).map Entry.signature) ⊆ allVectors desired.length := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    obtain ⟨prof,_,hep⟩ := List.mem_filterMap.mp (prune_subset table e he)
    obtain ⟨ord,_,_,hcov,hpr,heq⟩ := (checkedSignatureEntry_exact _ _ _ _ _ _ _ _ _).mp hep
    have hlen := congrArg List.length (physical_profile_order (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord)
    rw [hpr,refined_cover_filter base X ord,hcov] at hlen
    apply vector_member
    rw [heq]
    simpa [profileFlags] using hlen
  have hl := (prune_unique table).length_le_of_subset hs
  simpa [checkedSignatureTable,table,vectors_length] using hl

#print axioms checkedSignatureEntry_exact
#print axioms checkedSignatureTable_sound
#print axioms checkedSignatureTable_dominates
#print axioms checkedSignatureTable_size
end ParityAutomaton
