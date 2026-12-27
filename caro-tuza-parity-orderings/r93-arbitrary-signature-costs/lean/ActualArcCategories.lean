/- SPDX-License-Identifier: MIT -/
import AugmentedTrace
import CategorySlots
namespace ParityAutomaton

def arcFullCategory {n : Nat} (L : Nat→List Nat) (e : TraceArc n) : Nat × Signature :=
  (e.emit.val,transitionSignature (embedState e.src.1) (embedState e.dst.1) (L e.emit.val))

def wordFullCategories (H : Nat→Nat→Bool) (past : List Nat) : List Nat → List (Nat × Signature)
  | []=>[]
  | a::as=>(a,numericSignature (past.countP (H a)) (as.countP (H a)))::wordFullCategories H (past++[a]) as

def physicalFullCategories {V : Type} (lab : V→Nat) (A : V→V→Bool)
    (past : List V) : List V→List (Nat×Signature)
  | []=>[]
  | v::vs=>(lab v,numericSignature (past.countP (A v)) (vs.countP (A v)))::physicalFullCategories lab A (past++[v]) vs

/-- Every physical labeled order has the same full signature sequence
as its type word, including arbitrary vertex-specific category costs. -/
theorem physical_full_categories_exact {V : Type} (lab : V→Nat) (A : V→V→Bool)
    (H : Nat→Nat→Bool) (hh : homogeneous lab A H)
    (past future : List V) (hn : (past++future).Nodup) :
    physicalFullCategories lab A past future=wordFullCategories H (past.map lab) (future.map lab) := by
  induction future generalizing past with
  | nil=>rfl
  | cons v vs ih=>
    have hp := List.nodup_append.mp hn
    have hleft : v∉past := fun h=>hp.2.2 v h v List.mem_cons_self rfl
    have hright : v∉vs := (List.nodup_cons.mp hp.2.1).1
    have hn' : ((past++[v])++vs).Nodup := by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hn
    rw [physicalFullCategories,ih _ hn',List.map_append,List.map_cons,List.map_nil,
      physical_neighbors lab _ _ hh v past hleft,physical_neighbors lab _ _ hh v vs hright,
      List.map_cons,wordFullCategories]

/-- Accepted finite augmented arcs carry exactly the full signatures
of the emitted type word. Both the previous and the later neighbor counts
are checked via the already proved exact trace flag semantics. -/
theorem ArcWalk.full_categories {n : Nat} {s t : AugState n} {es : List (TraceArc n)}
    (hw : ArcWalk s t es) (cover : Nat→Bool) (L K : Nat→List Nat)
    (H : Nat→Nat→Bool) (hL : exactLists H L) (desired : CoverProfile)
    (ha : ∀ e∈es,allowedArc cover K desired e)
    (ht : ∀ a : Fin n,(decodeFlags (t.1 a)).live=false)
    (hc : t.2=desired.length) (past : List Nat)
    (hp : pastExact (embedState s.1) past) :
    es.map (arcFullCategory L)=wordFullCategories H past (emittedWord es) := by
  induction hw generalizing past with
  | nil q=>rfl
  | cons e htail ih=>
    have he := ha e List.mem_cons_self
    have hta := fun f hf=>ha f (List.mem_cons_of_mem _ hf)
    have hft := htail.finiteTrace (fun _=>true) cover false L K desired hta ht hc
    have hs := (finiteStep_iff _ _ _).mp he.1
    have hp' := past_step_exact _ _ past e.emit.val hp hs
    have hg := signature_countP_exact (embedState e.src.1) (embedState e.dst.1)
      past (emittedWord _) (L e.emit.val) hp hft.coverTrace.costTrace.trace
      (hL _).1 (H e.emit.val) (fun a _=>(hL _).2 a) (fun a _=>(hL _).2 a)
    simpa only [List.map_cons,arcFullCategory,emittedWord,wordFullCategories,hg] using
      congrArg ((e.emit.val,numericSignature (past.countP (H e.emit.val))
        ((emittedWord _).countP (H e.emit.val)))::·) (ih hta ht hc (past++[e.emit.val]) hp')

/-- Main exact arc-to-physical category sequence bridge; any physical lift
of an accepted arc word gets precisely its full category labels. -/
theorem arc_physical_full_categories {n : Nat} {V : Type}
    (lab : V→Nat) (A : V→V→Bool) (H : Nat→Nat→Bool) (hh : homogeneous lab A H)
    (cover : Nat→Bool) (L K : Nat→List Nat) (hL : exactLists H L)
    (m : Nat→Nat) (desired : CoverProfile) (es : List (TraceArc n)) (order : List V)
    (hw : ArcWalk (startFinite n m,0) (terminalFinite n m,desired.length) es)
    (ha : ∀ e∈es,allowedArc cover K desired e)
    (hn : order.Nodup) (he : order.map lab=emittedWord es) :
    physicalFullCategories lab A [] order=es.map (arcFullCategory L) := by
  rw [physical_full_categories_exact lab A H hh [] order (by simpa using hn),he]
  exact (hw.full_categories cover L K H hL desired ha (terminalFinite_dead n m) rfl [] (start_fresh n m)).symm

#print axioms physical_full_categories_exact
#print axioms ArcWalk.full_categories
#print axioms arc_physical_full_categories
end ParityAutomaton
