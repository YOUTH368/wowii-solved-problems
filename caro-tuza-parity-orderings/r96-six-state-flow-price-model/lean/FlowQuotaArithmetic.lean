/- SPDX-License-Identifier: MIT -/
import ArithmeticQuota
import LabelChargePartition
import SignatureFlowRow
namespace AssignmentPrices
open DirectedEuler
variable {E L C : Type} [DecidableEq L] [DecidableEq C]

/-- The full per-label sum of linear category counts is exactly the linear
emission count, with no trace ordering assumptions. -/
theorem linear_category_sum (lab : E→L) (cat : E→C)
    (types : List E) (x : E→Nat) (cs : List C)
    (hn : cs.Nodup) (hall : ∀ c,c∈cs) (l : L) :
    (cs.map (fun c=>linearLabelCount (fun e=>(lab e,cat e)) types x (l,c))).sum =
      linearLabelCount lab types x l := by
  let es := expandCounts types x
  have h (c : C) :
      linearLabelCount (fun e=>(lab e,cat e)) types x (l,c)=
        quota cat (labelClass lab es l) c := by
    rw [←labelCount_expand]
    exact label_pair_quota lab cat es l c
  have hm : cs.map (fun c=>linearLabelCount (fun e=>(lab e,cat e)) types x (l,c)) =
      cs.map (fun c=>quota cat (labelClass lab es l) c) := by
    apply List.map_congr_left
    intro c _
    exact h c
  rw [hm,label_quota_sum lab cat es cs hn (fun e _=>hall (cat e)) l,←labelCount_expand]
  simp [labelClass,labelCount,List.countP_eq_length_filter,es]

end AssignmentPrices

namespace ParityAutomaton
open AssignmentPrices _root_.DirectedEuler

theorem signatureUniverse_nodup : signatureUniverse.Nodup := by decide

theorem arc_category_sum {n : Nat} (L : Nat→List Nat) (types : List (TraceArc n))
    (x : TraceArc n→Nat) (l : Nat) :
    (signatureUniverse.map (fun c=>linearLabelCount (arcFullCategory L) types x (l,c))).sum =
      linearLabelCount (fun e=>e.emit.val) types x l := by
  exact linear_category_sum (fun e=>e.emit.val)
    (fun e=> (arcFullCategory L e).2) types x signatureUniverse signatureUniverse_nodup signatureUniverse_all l

theorem rowLabel_length_class {k m t : Nat}
    (base : Fin m→Fin t) (X : Fin m→Fin k→Bool) (l : Nat) :
    rowLabel base X l=(labelClass (refinedLabel base X) (localVertices k m) l).length := by
  unfold rowLabel count labelClass
  rw [List.countP_map,List.countP_eq_length_filter]
  congr 1

/-- Actual finite graph flow label equations imply the arithmetic row
margins for every label, including out-of-range labels (zero by construction). -/
theorem actual_flow_quota_margins {k m t : Nat}
    (base : Fin m→Fin t) (X : Fin m→Fin k→Bool)
    (L : Nat→List Nat) (types : List (TraceArc (labelBound k t))) (x : TraceArc (labelBound k t)→Nat)
    (hm : ∀ a∈List.range (labelBound k t),linearLabelCount (fun e=>e.emit.val) types x a=rowLabel base X a) :
    ∀ l,(signatureUniverse.map (fun c=>linearLabelCount (arcFullCategory L) types x (l,c))).sum =
      (labelClass (refinedLabel base X) (localVertices k m) l).length := by
  intro l
  rw [arc_category_sum,←rowLabel_length_class]
  exact (finite_labelCount_iff (fun e=>e.emit.val) types x _
    (rowLabel base X) (fun e _=>List.mem_range.mpr e.emit.isLt)
    (fun a ha=>rowLabel_zero_outside base X a (by simpa [List.mem_range] using ha))).mp hm l

/-- Given finite flow label multiplicities, the physical category quota
assignment exists unconditionally. -/
theorem actual_flow_quota_realizable {k m t : Nat}
    (base : Fin m→Fin t) (X : Fin m→Fin k→Bool)
    (L : Nat→List Nat) (types : List (TraceArc (labelBound k t))) (x : TraceArc (labelBound k t)→Nat)
    (hm : ∀ a∈List.range (labelBound k t),linearLabelCount (fun e=>e.emit.val) types x a=rowLabel base X a) :
    ∃ a : LocalVertex k m→Signature,∀ p,
      quota (fun v=>(refinedLabel base X v,a v)) (localVertices k m) p=
        linearLabelCount (arcFullCategory L) types x p := by
  obtain ⟨a,ha⟩ := labeled_quota_feasible (refinedLabel base X) (fun _=>(false,true,true))
    (localVertices k m) signatureUniverse
    (fun l c=>linearLabelCount (arcFullCategory L) types x (l,c))
    (localVertices_nodup k m) signatureUniverse_nodup signatureUniverse_all
    (actual_flow_quota_margins base X L types x hm)
  refine ⟨a,?_⟩
  rintro ⟨l,c⟩
  rw [label_pair_quota]
  exact ha l c

#print axioms AssignmentPrices.linear_category_sum
#print axioms signatureUniverse_nodup
#print axioms arc_category_sum
#print axioms rowLabel_length_class
#print axioms actual_flow_quota_margins
#print axioms actual_flow_quota_realizable
end ParityAutomaton
