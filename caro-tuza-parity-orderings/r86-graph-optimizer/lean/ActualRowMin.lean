import RefinedLocalRow
import SixSignatureDP
import ExactChoiceWitness

namespace ParityAutomaton

def insertEvery {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b::bs => (a::b::bs)::(insertEvery a bs).map (b::·)

theorem insertEvery_perm {α : Type} (a : α) (xs w : List α)
    (h : w ∈ insertEvery a xs) : (a::xs).Perm w := by
  induction xs generalizing w with
  | nil =>
    have he : w=[a] := by simpa [insertEvery] using h
    subst w
    exact List.Perm.refl _
  | cons b bs ih =>
    rcases List.mem_cons.mp h with e|hm
    · subst w
      exact List.Perm.refl _
    · obtain ⟨rest,hr,he⟩ := List.mem_map.mp hm
      subst w
      exact (List.Perm.swap b a bs).trans ((ih rest hr).cons b)

theorem insertEvery_split {α : Type} (a : α) (pre post : List α) :
    pre++a::post ∈ insertEvery a (pre++post) := by
  induction pre with
  | nil =>
    cases post <;> simp [insertEvery]
  | cons b bs ih =>
    simp only [List.cons_append,insertEvery]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨_,ih,rfl⟩

def allPermutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::as => (allPermutations as).flatMap (insertEvery a)

theorem allPermutations_exact {α : Type} (xs w : List α) :
    w ∈ allPermutations xs ↔ xs.Perm w := by
  induction xs generalizing w with
  | nil =>
    constructor
    · intro h
      have he : w=[] := by simpa [allPermutations] using h
      subst w
      exact List.Perm.nil
    · intro h
      have he : w=[] := h.nil_eq.symm
      simp [he,allPermutations]
  | cons a as ih =>
    constructor
    · intro h
      obtain ⟨rest,hr,ht⟩ := List.mem_flatMap.mp h
      exact (((ih rest).mp hr).cons a).trans (insertEvery_perm a rest w ht)
    · intro h
      have hm : a∈w := h.mem_iff.mp List.mem_cons_self
      obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp hm
      subst w
      have hp : (a::as).Perm (a::(pre++post)) := h.trans List.perm_middle
      exact List.mem_flatMap.mpr ⟨pre++post,(ih _).mpr hp.cons_inv,insertEvery_split a pre post⟩

def flagFromSignature (s : Signature) : SixSignatureDP.Flag :=
  ((if s.2.1 then SixSignatureDP.LeftKind.zero
    else if s.1 then SixSignatureDP.LeftKind.odd else SixSignatureDP.LeftKind.positiveEven),s.2.2)

theorem flagFromSignature_exact (a b : Nat) :
    flagFromSignature (numericSignature a b) = SixSignatureDP.summary a b := by
  by_cases h0 : a=0
  · subst a
    rfl
  · by_cases hp : a%2=0
    · simp [flagFromSignature,numericSignature,SixSignatureDP.summary,SixSignatureDP.leftKind,h0,hp]
    · have he : a%2=1 := by omega
      simp [flagFromSignature,numericSignature,SixSignatureDP.summary,SixSignatureDP.leftKind,h0,he]

def profileFlags (prof : CoverProfile) : List SixSignatureDP.Flag :=
  prof.map (flagFromSignature ∘ Prod.snd)

abbrev LocalEntry (k m : Nat) := ExactMinPlus.Entry (List SixSignatureDP.Flag) (LocalVertex k m)

def makeLocalEntry {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (order : List (LocalVertex k m)) : LocalEntry k m :=
  let A := localAdj B X E
  let lab := refinedLabel base X
  let cover := coverLabel k
  ⟨profileFlags (physicalCoverProfile lab A cover [] order),
    physicalObjective (fun a => !(cover a)) typeB A lab [] order,
    order⟩

/-- Exhaustive finite reference enumeration, not the claimed FPT implementation. -/
def actualLocalRow {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (desired : List (Fin k)) : List (LocalEntry k m) :=
  ((allPermutations (localVertices k m)).filter
    (fun order => decide (order.filter localCover=desired.map Sum.inl))).map
      (makeLocalEntry base B X E typeB)

theorem actualLocalRow_membership {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (desired : List (Fin k)) (e : LocalEntry k m) :
    e ∈ actualLocalRow base B X E typeB desired ↔
      (localVertices k m).Perm e.witness ∧
      e.witness.filter localCover=desired.map Sum.inl ∧
      makeLocalEntry base B X E typeB e.witness=e := by
  unfold actualLocalRow
  constructor
  · intro h
    obtain ⟨order,hO,he⟩ := List.mem_map.mp h
    obtain ⟨hperm,hcover⟩ := List.mem_filter.mp hO
    have hp := (allPermutations_exact _ _).mp hperm
    have hc : order.filter localCover=desired.map Sum.inl := of_decide_eq_true hcover
    subst e
    exact ⟨hp,hc,rfl⟩
  · rintro ⟨hp,hc,he⟩
    exact List.mem_map.mpr ⟨e.witness,List.mem_filter.mpr
      ⟨(allPermutations_exact _ _).mpr hp,by simp [hc]⟩,he⟩

theorem actualLocalRow_from_physical {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (h : physicalRow base B X E typeB desired charge prof) :
    ∃ e ∈ actualLocalRow base B X E typeB desired,
      e.signature=profileFlags prof ∧ e.cost=charge := by
  obtain ⟨order,hperm,hcover,hcharge,hprof⟩ := h
  let e := makeLocalEntry base B X E typeB order
  have hm : e ∈ actualLocalRow base B X E typeB desired :=
    (actualLocalRow_membership base B X E typeB desired e).mpr ⟨hperm,hcover,rfl⟩
  exact ⟨e,hm,by simp [e,makeLocalEntry,hprof],by simp [e,makeLocalEntry,hcharge]⟩

theorem actualLocalRow_to_physical {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (desired : List (Fin k)) (e : LocalEntry k m)
    (he : e ∈ actualLocalRow base B X E typeB desired) :
    ∃ prof, e.signature=profileFlags prof ∧
      physicalRow base B X E typeB desired e.cost prof := by
  obtain ⟨hperm,hcover,hmake⟩ := (actualLocalRow_membership base B X E typeB desired e).mp he
  let prof := physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] e.witness
  have hs : (makeLocalEntry base B X E typeB e.witness).signature=e.signature := congrArg ExactMinPlus.Entry.signature hmake
  have hc : (makeLocalEntry base B X E typeB e.witness).cost=e.cost := congrArg ExactMinPlus.Entry.cost hmake
  exact ⟨prof,hs.symm, e.witness,hperm,hcover,hc,rfl⟩

def minimumLocalRow {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (desired : List (Fin k)) : List (LocalEntry k m) :=
  ExactMinPlus.prune (actualLocalRow base B X E typeB desired)

theorem minimumLocalRow_sound {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ x y, x≠y → E x y=D (base x) (base y))
    (typeB : Bool) (desired : List (Fin k)) (e : LocalEntry k m)
    (he : e∈minimumLocalRow base B X E typeB desired) :
    ∃ prof, e.signature=profileFlags prof ∧ rowAcceptance base B X D typeB desired e.cost prof ∧
      e.witness.filter localCover=desired.map Sum.inl ∧ (localVertices k m).Perm e.witness := by
  have hm := ExactMinPlus.prune_subset _ e he
  obtain ⟨prof,hs,hph⟩ := actualLocalRow_to_physical base B X E typeB desired e hm
  obtain ⟨hperm,hcover,_⟩ := (actualLocalRow_membership base B X E typeB desired e).mp hm
  exact ⟨prof,hs,(refined_local_row_iff base B X E D hbase typeB desired e.cost prof).mpr hph,hcover,hperm⟩

theorem minimumLocalRow_dominates {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ x y, x≠y → E x y=D (base x) (base y))
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (h : rowAcceptance base B X D typeB desired charge prof) :
    ∃ e∈minimumLocalRow base B X E typeB desired, e.signature=profileFlags prof ∧ e.cost≤charge := by
  have hP := (refined_local_row_iff base B X E D hbase typeB desired charge prof).mp h
  obtain ⟨x,hx,hs,hc⟩ := actualLocalRow_from_physical base B X E typeB desired charge prof hP
  obtain ⟨e,he,hs',hc'⟩ := ExactMinPlus.prune_dominates _ x hx
  exact ⟨e,he,hs'.trans hs,by rw [← hc]; exact hc'⟩

theorem signature_unique_entry {S W : Type} (xs : List (ExactMinPlus.Entry S W))
    (hn : (xs.map ExactMinPlus.Entry.signature).Nodup)
    (a b : ExactMinPlus.Entry S W) (ha : a∈xs) (hb : b∈xs)
    (he : a.signature=b.signature) : a=b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with ha|ha <;> rcases List.mem_cons.mp hb with hb|hb
    · exact ha.trans hb.symm
    · subst a
      exfalso
      exact hn'.1 (List.mem_map.mpr ⟨b,hb,he.symm⟩)
    · subst b
      exfalso
      exact hn'.1 (List.mem_map.mpr ⟨a,ha,he⟩)
    · exact ih hn'.2 ha hb

theorem minimumLocalRow_optimal {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ x y, x≠y → E x y=D (base x) (base y))
    (typeB : Bool) (desired : List (Fin k)) (e : LocalEntry k m)
    (he : e∈minimumLocalRow base B X E typeB desired)
    (charge : Nat) (prof : CoverProfile)
    (h : rowAcceptance base B X D typeB desired charge prof)
    (hs : e.signature=profileFlags prof) :
    e.cost≤charge := by
  obtain ⟨x,hx,hs',hc⟩ := minimumLocalRow_dominates base B X E D hbase typeB desired charge prof h
  have hu := ExactMinPlus.prune_unique (actualLocalRow base B X E typeB desired)
  have hE := signature_unique_entry _ hu e x he hx (hs.trans hs'.symm)
  exact hE ▸ hc

theorem minimumLocalRow_size {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (desired : List (Fin k)) (hd : desired.length=k) :
    (minimumLocalRow base B X E typeB desired).length ≤ 6^k := by
  let row := minimumLocalRow base B X E typeB desired
  have hn := ExactMinPlus.prune_unique (actualLocalRow base B X E typeB desired)
  have hsub : (row.map ExactMinPlus.Entry.signature) ⊆ SixSignatureDP.allVectors k := by
    intro s hs
    obtain ⟨e,he,hs'⟩ := List.mem_map.mp hs
    have hm := ExactMinPlus.prune_subset _ e he
    obtain ⟨prof,hP,hph⟩ := actualLocalRow_to_physical base B X E typeB desired e hm
    have hlen : prof.length=k := by
      obtain ⟨order,hperm,hcover,hcharge,hprof⟩ := hph
      have h := physical_profile_order (refinedLabel base X) (localAdj B X E) (coverLabel k) [] order
      rw [hprof,refined_cover_filter base X order,hcover] at h
      have hlen := congrArg List.length h
      simpa [hd] using hlen
    subst s
    exact SixSignatureDP.vector_member _ k (by simpa [hP,profileFlags] using hlen)
  have hl := hn.length_le_of_subset hsub
  simpa [row,minimumLocalRow,SixSignatureDP.vectors_length] using hl

#print axioms allPermutations_exact
#print axioms flagFromSignature_exact
#print axioms actualLocalRow_membership
#print axioms actualLocalRow_from_physical
#print axioms actualLocalRow_to_physical
#print axioms minimumLocalRow_sound
#print axioms minimumLocalRow_dominates
#print axioms signature_unique_entry
#print axioms minimumLocalRow_optimal
#print axioms minimumLocalRow_size
end ParityAutomaton
