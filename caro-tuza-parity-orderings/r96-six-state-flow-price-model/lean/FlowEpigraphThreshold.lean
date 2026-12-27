/- SPDX-License-Identifier: MIT -/
import FlowQuotaArithmetic
import LabelPartitionEpigraph
namespace ParityAutomaton
open AssignmentPrices _root_.DirectedEuler

/-- The finite linear integer-flow and price epigraph system has no
assignment function variable. Each label has one integer charge bound.
The cost profile is arbitrary at each physical vertex. -/
def signatureFlowEpigraph {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (D : Fin t→Fin t→Bool) (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (bound : Nat) (prof : CoverProfile) : Prop :=
  let n := labelBound k t
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  let types := allowedArcs n cover K prof
  let vs := localVertices k m
  let lab := refinedLabel base X
  let costI := fun v s=>(cost v (flagFromSignature s):Int)
  prof.map Prod.fst=desired.map Fin.val ∧
    ∃ P x, ∃ z : Nat→Int,
      finiteFeasibleOnSupport TraceArc.src TraceArc.dst (fun e=>e.emit.val)
        (fun _=>0) types P (cursorStates n prof.length) (List.range n) x
        (startFinite n (rowLabel base X),0)
        (terminalFinite n (rowLabel base X),prof.length) (rowLabel base X) 0 ∧
      ((List.range n).map z).sum≤(bound:Int) ∧
      ∀ l∈List.range n,∀ price∈universalPriceCandidates costI (labelClass lab vs l) signatureUniverse,
        affinePrice costI price signatureUniverse (labelClass lab vs l)
          (fun c=>linearLabelCount (arcFullCategory L) types x (l,c))≤z l

theorem charge_nonnegative {V C : Type} (cost : V→C→Nat) (a : V→C) (vs : List V) :
    0≤charge (fun v c=>(cost v c:Int)) a vs := by
  induction vs with
  | nil=>simp [charge]
  | cons v vs ih=>simp [charge] at ih ⊢; omega

/-- Exact threshold equivalence eliminating the physical assignment from
the feasible finite flow model. No optimum or solver is assumed. -/
theorem signatureFlowEpigraph_iff {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (D : Fin t→Fin t→Bool) (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (bound : Nat) (prof : CoverProfile) :
    signatureFlowEpigraph base B X D cost desired bound prof ↔
    ∃ c≤bound,signatureFlowRow base B X D cost desired c prof := by
  let n := labelBound k t
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  let types := allowedArcs n cover K prof
  let vs := localVertices k m
  let lab := refinedLabel base X
  let costI := fun v s=>(cost v (flagFromSignature s):Int)
  let ls := List.range n
  let sv : AugState n := (startFinite n (rowLabel base X),0)
  let tv : AugState n := (terminalFinite n (rowLabel base X),prof.length)
  have hlabels : ∀ v∈vs,lab v∈ls := fun v _=>List.mem_range.mpr (refined_label_bound base X v)
  constructor
  · rintro ⟨hprof,P,x,z,hflow,hz,hineq⟩
    let q := fun l c=>linearLabelCount (arcFullCategory L) types x (l,c)
    have hm := actual_flow_quota_margins base X L types x hflow.2.2.2.2.1
    obtain ⟨a,ha⟩ := (labelPartition_epigraph lab costI (fun _=>(false,true,true))
      vs ls signatureUniverse q z (localVertices_nodup k m) signatureUniverse_nodup
      signatureUniverse_all (fun l _=>hm l)).mpr hineq
    have hsum : charge costI a vs≤(bound:Int) := by
      rw [label_charge_partition lab costI a vs ls List.nodup_range hlabels]
      exact Int.le_trans (sum_le ls _ z (fun l hl=>(ha l hl).2)) hz
    have hpos : 0≤charge costI a vs := charge_nonnegative (fun v s=>cost v (flagFromSignature s)) a vs
    let c := (charge costI a vs).toNat
    have he : (c:Int)=charge costI a vs := Int.toNat_of_nonneg hpos
    have hc : c≤bound := by omega
    refine ⟨c,hc,hprof,a,he.symm,P,x,?_⟩
    refine ⟨hflow.1,hflow.2.1,hflow.2.2.1,hflow.2.2.2.1,?_,hflow.2.2.2.2.2⟩
    rintro ⟨l,s⟩ hp
    have hlt : l<n := (categoryUniverse_mem n (l,s)).mp hp
    rw [label_pair_quota]
    exact ((ha l (List.mem_range.mpr hlt)).1 s).symm
  · rintro ⟨c,hc,hprof,a,hcharge,P,x,hflow⟩
    let z := fun l=>charge costI a (labelClass lab vs l)
    let q := fun l s=>linearLabelCount (arcFullCategory L) types x (l,s)
    have hpq : ∀ l∈ls,∀ s,q l s=quota a (labelClass lab vs l) s := by
      intro l hl s
      have hp : (l,s)∈categoryUniverse n := (categoryUniverse_mem n _).mpr (List.mem_range.mp hl)
      have he:=hflow.2.2.2.2.1 (l,s) hp
      rw [label_pair_quota] at he
      exact he
    have hm : ∀ l∈ls,linearLabelCount (fun e=>e.emit.val) types x l=rowLabel base X l := by
      intro l hl
      rw [←arc_category_sum L types x l,rowLabel_length_class]
      have he : signatureUniverse.map (fun s=>linearLabelCount (arcFullCategory L) types x (l,s)) =
          signatureUniverse.map (fun s=>quota a (labelClass lab vs l) s) := by
        apply List.map_congr_left
        intro s _
        exact hpq l hl s
      rw [he,label_quota_sum lab a vs signatureUniverse signatureUniverse_nodup
        (fun v _=>signatureUniverse_all (a v)) l]
    refine ⟨hprof,P,x,z,⟨hflow.1,hflow.2.1,hflow.2.2.1,hflow.2.2.2.1,hm,hflow.2.2.2.2.2⟩,?_,?_⟩
    · rw [←label_charge_partition lab costI a vs ls List.nodup_range hlabels,hcharge]
      omega
    · have hsum := actual_flow_quota_margins base X L types x hm
      exact (labelPartition_epigraph lab costI (fun _=>(false,true,true)) vs ls signatureUniverse q z
        (localVertices_nodup k m) signatureUniverse_nodup signatureUniverse_all (fun l _=>hsum l)).mp
        ⟨a,fun l hl=>⟨fun s=>(hpq l hl s).symm,Int.le_refl _⟩⟩

/-- Actual physical optimization threshold exactly equals finite epigraph
feasibility over actual refined graph arcs, states and label counts. -/
theorem physical_signature_threshold_iff {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (E : Fin m→Fin m→Bool) (D : Fin t→Fin t→Bool)
    (hbase : ∀ u v,u≠v→E u v=D (base u) (base v))
    (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (bound : Nat) (prof : CoverProfile) :
    signatureFlowEpigraph base B X D cost desired bound prof ↔
    ∃ ord, (localVertices k m).Perm ord ∧ ord.filter localCover=desired.map Sum.inl ∧
      physical_cost_nat cost (localAdj B X E) [] ord≤bound ∧
      physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord=prof := by
  rw [signatureFlowEpigraph_iff]
  constructor
  · rintro ⟨c,hc,hflow⟩
    obtain ⟨ord,hp,hco,hcost,hprof⟩ :=
      (signatureFlowRow_iff base B X E D hbase cost desired c prof).mp hflow
    exact ⟨ord,hp,hco,hcost ▸ hc,hprof⟩
  · rintro ⟨ord,hp,hco,hcost,hprof⟩
    exact ⟨_,hcost,(signatureFlowRow_iff base B X E D hbase cost desired _ prof).mpr
      ⟨ord,hp,hco,rfl,hprof⟩⟩

#print axioms charge_nonnegative
#print axioms signatureFlowEpigraph_iff
#print axioms physical_signature_threshold_iff
end ParityAutomaton
