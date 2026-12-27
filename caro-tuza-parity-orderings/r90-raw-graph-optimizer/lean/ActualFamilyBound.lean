/- SPDX-License-Identifier: MIT -/
import ActualTypedFamily
import FiniteTwinBound

namespace GraphDeletionBridge
open ComponentOrderCost ParityAutomaton GlobalTypedBridge LinearTwinAnchors
variable {V : Type} [BEq V] [LawfulBEq V]

omit [BEq V] [LawfulBEq V] in
theorem componentMatrix_eq_indexed (G : V→V→Bool) (S : List V) (CS : List (List V))
    (j : Nat) (hj : j<CS.length) :
    componentMatrix G S CS j=indexedAdj G (CS[j]?.getD []) := by
  funext u v
  exact internalAdj_indexed G S CS j hj u v

omit [BEq V] [LawfulBEq V] in
theorem optional_component_mem (CS : List (List V)) (j : Nat) (hj : j<CS.length) :
    CS[j]?.getD []∈CS := by
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  exact List.getElem_mem hj

theorem actualTypedFamily_bound (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (S vs : List V) (j t : Nat) (hn : vs.Nodup) (hg : GoodComponents G t vs)
    (hj : j<(components G vs).length) :
    (actualTypedFamily G S (components G vs) j).t≤t := by
  let CS := components G vs
  have hC := optional_component_mem CS j hj
  let C := CS[j]?.getD []
  have hc : C∈components G vs := hC
  obtain ⟨r,hr,he⟩ := (components_mem G vs C).mp hc
  have hnC : C.Nodup := by
    rw [he]
    exact componentList_nodup G vs r hn
  have hcomp : Component G vs C r := by
    rw [he]
    exact componentList_correct G sym vs r hr
  have hb := finite_rep_bound G C hnC t (hg C r hcomp)
  change (finReps (componentMatrix G S CS j)).length≤t
  rw [componentMatrix_eq_indexed G S CS j hj]
  exact hb

theorem actual_family_label_bound (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (S vs : List V) (j t k : Nat) (hn : vs.Nodup) (hg : GoodComponents G t vs)
    (hj : j<(components G vs).length) (hk : S.length≤k) :
    labelBound S.length (actualTypedFamily G S (components G vs) j).t≤labelBound k t := by
  have hb := actualTypedFamily_bound G sym S vs j t hn hg hj
  unfold labelBound
  exact Nat.add_le_add hk (Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) hk))

#print axioms componentMatrix_eq_indexed
#print axioms optional_component_mem
#print axioms actualTypedFamily_bound
#print axioms actual_family_label_bound
end GraphDeletionBridge
