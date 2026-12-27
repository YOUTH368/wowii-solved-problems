/- SPDX-License-Identifier: MIT -/
import RefinedCountChecker

namespace ParityAutomaton
open ExactMinPlus SixSignatureDP

abbrev CountWitness (n : Nat) := CoverProfile × (TraceArc n → Nat)
abbrev CountEntry (n : Nat) := Entry (List Flag) (CountWitness n)
abbrev CountOracle (n : Nat) := Nat → CoverProfile → Option (TraceArc n → Nat)

/-- Enumerate only parameter-many cover profiles and a linear range of
integer charges. Each query may be handled by an external ILP solver;
the output certificate is checked separately. -/
def rowQueries (labels : List Nat) (m : Nat) : List (CoverProfile × Nat) :=
  cross (candidateProfiles labels) (List.range (m+1))

theorem rowQueries_length (labels : List Nat) (m : Nat) :
    (rowQueries labels m).length=6^labels.length*(m+1) := by
  simp [rowQueries,cross_length,candidateProfiles_length]

def countEntry {n : Nat} (prof : CoverProfile) (charge : Nat)
    (x : TraceArc n→Nat) : CountEntry n :=
  {signature := profileFlags prof,cost := charge,witness := [(prof,x)]}

def checkedOracleEntry {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (query : CoverProfile × Nat) : Option (CountEntry (labelBound k t)) :=
  match solver query.2 query.1 with
  | none => none
  | some x =>
    if rowCountCheck base B X D typeB desired query.2 query.1 x then
      some (countEntry query.1 query.2 x)
    else none

def acceptedOracleRows {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t)) :
    List (CountEntry (labelBound k t)) :=
  (rowQueries (desired.map Fin.val) m).filterMap (checkedOracleEntry base B X D typeB desired solver)

def certifiedLocalTable {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t)) :
    List (CountEntry (labelBound k t)) :=
  prune (acceptedOracleRows base B X D typeB desired solver)

theorem checkedOracleEntry_exact {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (query : CoverProfile × Nat) (e : CountEntry (labelBound k t)) :
    checkedOracleEntry base B X D typeB desired solver query=some e ↔
      ∃ x, solver query.2 query.1=some x ∧
        rowCountCheck base B X D typeB desired query.2 query.1 x=true ∧
        e=countEntry query.1 query.2 x := by
  unfold checkedOracleEntry
  cases hs : solver query.2 query.1 with
  | none => simp
  | some x =>
    by_cases h : rowCountCheck base B X D typeB desired query.2 query.1 x=true
    · simp only [h,if_true,Option.some.injEq]
      exact ⟨fun he => ⟨x,rfl,h,he.symm⟩,fun ⟨y,hy,_,he⟩ => by cases hy; exact he.symm⟩
    · simp [h]

theorem acceptedOracleRows_sound {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (e : CountEntry (labelBound k t)) (he : e∈acceptedOracleRows base B X D typeB desired solver) :
    ∃ prof x, e=countEntry prof e.cost x ∧
      rowCountCheck base B X D typeB desired e.cost prof x=true ∧
      rowAcceptance base B X D typeB desired e.cost prof := by
  obtain ⟨q,_,hq⟩ := List.mem_filterMap.mp he
  obtain ⟨x,_,hcheck,rfl⟩ := (checkedOracleEntry_exact base B X D typeB desired solver q e).mp hq
  exact ⟨q.1,x,rfl,hcheck,(rowAcceptance_checked_iff _ _ _ _ _ _ _ _).mpr ⟨x,hcheck⟩⟩

/-- All returned entries are certified, even if the solver is faulty or
incomplete. A fabricated positive output is rejected, and no negative
answer is used as a correctness claim here. -/
theorem certifiedLocalTable_sound {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (e : CountEntry (labelBound k t)) (he : e∈certifiedLocalTable base B X D typeB desired solver) :
    ∃ prof x, e=countEntry prof e.cost x ∧
      rowCountCheck base B X D typeB desired e.cost prof x=true ∧
      physicalRow base B X E typeB desired e.cost prof := by
  have hm := prune_subset _ e he
  obtain ⟨prof,x,hentry,hcheck,hrow⟩ := acceptedOracleRows_sound base B X D typeB desired solver e hm
  exact ⟨prof,x,hentry,hcheck,(refined_local_row_iff base B X E D hbase typeB desired e.cost prof).mp hrow⟩

/-- Solver completeness only concerns feasible positive instances. It does
not assume the returned data are correct without the Boolean check. -/
def OracleComplete {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t)) : Prop :=
  ∀ charge prof, rowAcceptance base B X D typeB desired charge prof →
    ∃ x, solver charge prof=some x ∧ rowCountCheck base B X D typeB desired charge prof x=true

theorem certifiedLocalTable_dominates {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (hcomplete : OracleComplete base B X D typeB desired solver)
    (charge : Nat) (prof : CoverProfile)
    (h : rowAcceptance base B X D typeB desired charge prof) :
    ∃ e∈certifiedLocalTable base B X D typeB desired solver,
      e.signature=profileFlags prof ∧ e.cost≤charge := by
  obtain ⟨hp,hc⟩ := accepted_row_finite_bounds base B X E D hbase typeB desired charge prof h
  obtain ⟨x,hx,hcheck⟩ := hcomplete charge prof h
  have hquery : (prof,charge)∈rowQueries (desired.map Fin.val) m :=
    (cross_mem _ _ _ _).mpr ⟨hp,List.mem_range.mpr (by omega)⟩
  have hrow : countEntry prof charge x∈acceptedOracleRows base B X D typeB desired solver :=
    List.mem_filterMap.mpr ⟨(prof,charge),hquery,
      (checkedOracleEntry_exact _ _ _ _ _ _ _ _ _).mpr ⟨x,hx,hcheck,rfl⟩⟩
  obtain ⟨e,he,hs,hc'⟩ := prune_dominates _ _ hrow
  exact ⟨e,he,hs,hc'⟩

theorem certifiedLocalTable_minimum {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t))
    (hcomplete : OracleComplete base B X D typeB desired solver)
    (e : CountEntry (labelBound k t)) (he : e∈certifiedLocalTable base B X D typeB desired solver)
    (charge : Nat) (prof : CoverProfile) (h : rowAcceptance base B X D typeB desired charge prof)
    (hs : e.signature=profileFlags prof) : e.cost≤charge := by
  obtain ⟨e',he',hs',hc⟩ := certifiedLocalTable_dominates base B X E D hbase typeB desired solver hcomplete charge prof h
  have hu := prune_unique (acceptedOracleRows base B X D typeB desired solver)
  have hE := signature_unique_entry _ hu e e' he he' (hs.trans hs'.symm)
  exact hE ▸ hc

theorem certifiedLocalTable_size {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (solver : CountOracle (labelBound k t)) :
    (certifiedLocalTable base B X D typeB desired solver).length ≤ 6^desired.length := by
  let row := certifiedLocalTable base B X D typeB desired solver
  have hu := prune_unique (acceptedOracleRows base B X D typeB desired solver)
  have hsub : (row.map Entry.signature) ⊆ allVectors desired.length := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    obtain ⟨prof,x,hentry,_,hr⟩ := acceptedOracleRows_sound base B X D typeB desired solver
      e (prune_subset _ e he)
    have hlen := congrArg List.length hr.1
    simp only [List.length_map] at hlen
    apply vector_member
    have hs := congrArg Entry.signature hentry
    change e.signature=profileFlags prof at hs
    rw [hs]
    simpa [profileFlags] using hlen
  have hl := hu.length_le_of_subset hsub
  simpa [row,certifiedLocalTable,vectors_length] using hl

#print axioms rowQueries_length
#print axioms checkedOracleEntry_exact
#print axioms acceptedOracleRows_sound
#print axioms certifiedLocalTable_sound
#print axioms certifiedLocalTable_dominates
#print axioms certifiedLocalTable_minimum
#print axioms certifiedLocalTable_size
end ParityAutomaton
