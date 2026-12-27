/- SPDX-License-Identifier: MIT -/
import ActualSignatureAssignment
import ActualRowMin
namespace ParityAutomaton
open AssignmentPrices

def assignedFromOrder {V : Type} [DecidableEq V] (A : V→V→Bool)
    (past : List V) : List V→V→Signature
  | [],_ => (false,true,true)
  | u::us,v => if v=u then numericSignature (past.countP (A u)) (us.countP (A u))
    else assignedFromOrder A (past++[u]) us v

theorem full_categories_assigned {V : Type} [DecidableEq V] (lab : V→Nat)
    (A : V→V→Bool) (past future : List V) (hn : future.Nodup) :
    physicalFullCategories lab A past future =
      future.map (fun v=>(lab v,assignedFromOrder A past future v)) := by
  induction future generalizing past with
  | nil=>rfl
  | cons u us ih=>
    obtain ⟨hu,hus⟩:=List.nodup_cons.mp hn
    simp only [physicalFullCategories,List.map_cons,assignedFromOrder ]
    rw [ih _ hus]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hne : v≠u := fun h=>hu (h ▸ hv)
    simp [hne]

/-- A given nodup physical order induces a literal per-vertex category
assignment, whose charge equals its full heterogeneous objective. -/
theorem assigned_charge_exact {V : Type} [DecidableEq V]
    (cost : V→Signature→Int) (A : V→V→Bool) (past order : List V)
    (hn : order.Nodup) :
    physicalSignatureCharge cost A past order =
      charge cost (assignedFromOrder A past order) order := by
  rw [←slot_physical_charge cost (fun _=>0) A past order,
    full_categories_assigned (fun _=>0) A past order hn]
  exact slotCharge_map (fun v (c : Nat×Signature)=>cost v c.2)
    (fun v=>(0,assignedFromOrder A past order v)) order

def physical_cost_nat {V : Type} (cost : V→SixSignatureDP.Flag→Nat)
    (A : V→V→Bool) (past : List V) : List V→Nat
  | []=>0
  | v::vs=>cost v (SixSignatureDP.summary (past.countP (A v)) (vs.countP (A v)))+
      physical_cost_nat cost A (past++[v]) vs

theorem physical_cost_int_eq {V : Type} (cost : V→SixSignatureDP.Flag→Nat)
    (A : V→V→Bool) (past order : List V) :
    (physical_cost_nat cost A past order:Int)=
      physicalSignatureCharge (fun v s=>(cost v (flagFromSignature s):Int)) A past order := by
  induction order generalizing past with
  | nil=>rfl
  | cons v vs ih=>
    simp [physical_cost_nat,physicalSignatureCharge,flagFromSignature_exact,ih]

#print axioms full_categories_assigned
#print axioms assigned_charge_exact
#print axioms physical_cost_int_eq
end ParityAutomaton
