/- SPDX-License-Identifier: MIT -/
import ActualArcCategories

namespace ParityAutomaton
open AssignmentPrices DirectedEuler

def physicalSignatureCharge {V : Type} (cost : V→Signature→Int) (A : V→V→Bool)
    (past : List V) : List V→Int
  | []=>0
  | v::vs=>cost v (numericSignature (past.countP (A v)) (vs.countP (A v)))+
      physicalSignatureCharge cost A (past++[v]) vs

theorem slot_physical_charge {V : Type} (cost : V→Signature→Int)
    (lab : V→Nat) (A : V→V→Bool) (past future : List V) :
    slotCharge (fun v (c : Nat×Signature)=>cost v c.2) future
      (physicalFullCategories lab A past future)=physicalSignatureCharge cost A past future := by
  induction future generalizing past with
  | nil=>rfl
  | cons v vs ih=>simp [slotCharge,physicalFullCategories,physicalSignatureCharge,ih]

theorem arc_category_label {n : Nat} (L : Nat→List Nat) (es : List (TraceArc n)) :
    (es.map (arcFullCategory L)).map Prod.fst=emittedWord es := by
  simp [List.map_map,arcFullCategory,emittedWord,Function.comp_def]

/-- A physical assignment of label-signature pairs to the exact linear
arc category quotas yields an actual physical graph permutation with
precisely its assigned signature cost. The actual accepted trace provides
the slot signatures; neither the labels nor signatures are assumed correct. -/
theorem actual_assignment_lift {n : Nat} {V : Type} [BEq V] [LawfulBEq V]
    (lab : V→Nat) (A : V→V→Bool) (H : Nat→Nat→Bool) (hh : homogeneous lab A H)
    (cost : V→Signature→Int) (assigned : V→Signature)
    (cover : Nat→Bool) (L K : Nat→List Nat) (hL : exactLists H L)
    (m : Nat→Nat) (desired : CoverProfile) (types es : List (TraceArc n))
    (x : TraceArc n→Nat) (vertices : List V) (hn : vertices.Nodup)
    (hw : ArcWalk (startFinite n m,0) (terminalFinite n m,desired.length) es)
    (ha : ∀ e∈es,allowedArc cover K desired e)
    (hp : (expandCounts types x).Perm es)
    (hq : ∀ c,quota (fun v=>(lab v,assigned v)) vertices c=
      linearLabelCount (arcFullCategory L) types x c) :
    ∃ order,vertices.Perm order ∧ order.map lab=emittedWord es ∧
      physicalFullCategories lab A [] order=es.map (arcFullCategory L) ∧
      physicalSignatureCharge cost A [] order=
      charge cost assigned vertices := by
  obtain ⟨ord,hperm,hpair,hcharge⟩ :=
    flow_assignment_lift (fun v (c : Nat×Signature)=>cost v c.2)
      (fun v=>(lab v,assigned v)) (arcFullCategory L) types es x vertices hp hq
  have hlabel := congrArg (List.map Prod.fst) hpair
  simp only [List.map_map,Function.comp_def] at hlabel
  have hlabel' : ord.map lab=emittedWord es := by
    rw [←arc_category_label L es]
    simpa only [List.map_map,Function.comp_def] using hlabel
  have hcat := arc_physical_full_categories lab A H hh cover L K hL m desired es ord hw ha
    (hperm.nodup_iff.mp hn) hlabel'
  refine ⟨ord,hperm,hlabel',hcat,?_⟩
  rw [←slot_physical_charge cost lab A [] ord,hcat]
  exact hcharge

#print axioms slot_physical_charge
#print axioms arc_category_label
#print axioms actual_assignment_lift
end ParityAutomaton
