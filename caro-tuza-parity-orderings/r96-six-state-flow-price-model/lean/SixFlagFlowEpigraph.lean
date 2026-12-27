/- SPDX-License-Identifier: MIT -/
import FlowEpigraphThreshold
import SixFlowQuotas
namespace ParityAutomaton
open AssignmentPrices _root_.DirectedEuler SixSignatureDP

/-- The finite linear integer-flow and price epigraph system has no
assignment function variable. Each label has one integer charge bound.
The cost profile is arbitrary at each physical vertex. -/
def sixFlagFlowEpigraph {k m t : Nat}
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
  let costI := fun v s=>(cost v s:Int)
  prof.map Prod.fst=desired.map Fin.val ∧
    ∃ P x, ∃ z : Nat→Int,
      finiteFeasibleOnSupport TraceArc.src TraceArc.dst (fun e=>e.emit.val)
        (fun _=>0) types P (cursorStates n prof.length) (List.range n) x
        (startFinite n (rowLabel base X),0)
        (terminalFinite n (rowLabel base X),prof.length) (rowLabel base X) 0 ∧
      ((List.range n).map z).sum≤(bound:Int) ∧
      ∀ l∈List.range n,∀ price∈universalPriceCandidates costI (labelClass lab vs l) flags,
        affinePrice costI price flags (labelClass lab vs l)
          (fun c=>linearLabelCount (arcFlagCategory L) types x (l,c))≤z l

/-- Exact threshold equivalence eliminating the physical assignment from
the feasible finite flow model. No optimum or solver is assumed. -/
theorem sixFlagFlowEpigraph_iff {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (D : Fin t→Fin t→Bool) (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (bound : Nat) (prof : CoverProfile) :
    sixFlagFlowEpigraph base B X D cost desired bound prof ↔
    ∃ c≤bound,signatureFlowRow base B X D cost desired c prof := by
  let n := labelBound k t
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  let types := allowedArcs n cover K prof
  let vs := localVertices k m
  let lab := refinedLabel base X
  let costI := fun v s=>(cost v s:Int)
  let ls := List.range n
  let sv : AugState n := (startFinite n (rowLabel base X),0)
  let tv : AugState n := (terminalFinite n (rowLabel base X),prof.length)
  have hlabels : ∀ v∈vs,lab v∈ls := fun v _=>List.mem_range.mpr (refined_label_bound base X v)
  constructor
  · rintro ⟨hprof,P,x,z,hflow,hz,hineq⟩
    let q := fun l c=>linearLabelCount (arcFlagCategory L) types x (l,c)
    have hm := actual_flag_quota_margins base X L types x hflow.2.2.2.2.1
    obtain ⟨a,ha⟩ := (labelPartition_epigraph lab costI (fun _=>(LeftKind.zero,true))
      vs ls flags q z (localVertices_nodup k m) sixFlag_universe.1
      sixFlag_universe.2.2 (fun l _=>hm l)).mpr hineq
    have hsum : charge costI a vs≤(bound:Int) := by
      rw [label_charge_partition lab costI a vs ls List.nodup_range hlabels]
      exact Int.le_trans (sum_le ls _ z (fun l hl=>(ha l hl).2)) hz
    have hpos : 0≤charge costI a vs := charge_nonnegative (cost) a vs
    let c := (charge costI a vs).toNat
    have he : (c:Int)=charge costI a vs := Int.toNat_of_nonneg hpos
    have hc : c≤bound := by omega
    let raw := fun v=>canonicalRawSignature (a v)
    have hcharge : charge (fun v s=>(cost v (flagFromSignature s):Int)) raw vs=(c:Int) := by
      rw [he]
      simp [charge,raw,fromFlag_inverse,costI]
    refine ⟨c,hc,hprof,raw,hcharge,P,x,?_⟩
    refine ⟨hflow.1,hflow.2.1,hflow.2.2.1,hflow.2.2.2.1,?_,hflow.2.2.2.2.2⟩
    rintro ⟨l,s⟩ hp
    have hlt : l<n := (categoryUniverse_mem n (l,s)).mp hp
    rw [label_pair_quota,flag_assignment_raw_quota]
    by_cases hvalid : canonicalRawSignature (flagFromSignature s)=s
    · rw [if_pos hvalid]
      calc
        linearLabelCount (arcFullCategory L) types x (l,s)=linearLabelCount (arcFlagCategory L) types x (l,flagFromSignature s) := by
          rw [arc_flag_quota_exact,hvalid]
        _=quota a (labelClass lab vs l) (flagFromSignature s) :=
          ((ha l (List.mem_range.mpr hlt)).1 (flagFromSignature s)).symm
    · rw [if_neg hvalid,raw_invalid_quota_zero _ _ _ _ _ hvalid]
  · rintro ⟨c,hc,hprof,raw,hcharge,P,x,hflow⟩
    let a := fun v=>flagFromSignature (raw v)
    let z := fun l=>charge costI a (labelClass lab vs l)
    let q := fun l s=>linearLabelCount (arcFlagCategory L) types x (l,s)
    have hvalid : ∀ v∈vs,canonicalRawSignature (flagFromSignature (raw v))=raw v := by
      intro v hv
      by_cases hgood : canonicalRawSignature (flagFromSignature (raw v))=raw v
      · exact hgood
      · exfalso
        have hm : (lab v,raw v)∈categoryUniverse n :=
          (categoryUniverse_mem n _).mpr (refined_label_bound base X v)
        have hq := hflow.2.2.2.2.1 _ hm
        rw [raw_invalid_quota_zero L types x (lab v) (raw v) hgood] at hq
        unfold quota at hq
        have hf := List.countP_eq_zero.mp hq.symm v hv
        exact hf (by change decide ((lab v,raw v)=(lab v,raw v))=true; simp)
    have hpq : ∀ l∈ls,∀ f,q l f=quota a (labelClass lab vs l) f := by
      intro l hl f
      have hp : (l,canonicalRawSignature f)∈categoryUniverse n := (categoryUniverse_mem n _).mpr (List.mem_range.mp hl)
      have he:=hflow.2.2.2.2.1 (l,canonicalRawSignature f) hp
      rw [label_pair_quota] at he
      change linearLabelCount (arcFlagCategory L) types x (l,f)=quota a (labelClass lab vs l) f
      rw [arc_flag_quota_exact,he,raw_assignment_flag_quota raw _ (fun v hv=>hvalid v ((labelClass_mem lab vs l v).mp hv).1)]
    have hcharge' : charge costI a vs=(c:Int) := hcharge
    have hm : ∀ l∈ls,linearLabelCount (fun e=>e.emit.val) types x l=rowLabel base X l := by
      intro l hl
      rw [←arc_flag_sum L types x l,rowLabel_length_class]
      have he : flags.map (fun s=>linearLabelCount (arcFlagCategory L) types x (l,s)) =
          flags.map (fun s=>quota a (labelClass lab vs l) s) := by
        apply List.map_congr_left
        intro s _
        exact hpq l hl s
      rw [he,label_quota_sum lab a vs flags sixFlag_universe.1
        (fun v _=>sixFlag_universe.2.2 (a v)) l]
    refine ⟨hprof,P,x,z,⟨hflow.1,hflow.2.1,hflow.2.2.1,hflow.2.2.2.1,hm,hflow.2.2.2.2.2⟩,?_,?_⟩
    · rw [←label_charge_partition lab costI a vs ls List.nodup_range hlabels,hcharge']
      omega
    · have hsum := actual_flag_quota_margins base X L types x hm
      exact (labelPartition_epigraph lab costI (fun _=>(LeftKind.zero,true)) vs ls flags q z
        (localVertices_nodup k m) sixFlag_universe.1 sixFlag_universe.2.2 (fun l _=>hsum l)).mp
        ⟨a,fun l hl=>⟨fun s=>(hpq l hl s).symm,Int.le_refl _⟩⟩

/-- Actual physical optimization threshold exactly equals finite epigraph
feasibility over actual refined graph arcs, states and label counts. -/
theorem physical_sixflag_threshold_iff {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool) (X : Fin m→Fin k→Bool)
    (E : Fin m→Fin m→Bool) (D : Fin t→Fin t→Bool)
    (hbase : ∀ u v,u≠v→E u v=D (base u) (base v))
    (cost : LocalVertex k m→SixSignatureDP.Flag→Nat)
    (desired : List (Fin k)) (bound : Nat) (prof : CoverProfile) :
    sixFlagFlowEpigraph base B X D cost desired bound prof ↔
    ∃ ord, (localVertices k m).Perm ord ∧ ord.filter localCover=desired.map Sum.inl ∧
      physical_cost_nat cost (localAdj B X E) [] ord≤bound ∧
      physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord=prof := by
  rw [sixFlagFlowEpigraph_iff]
  constructor
  · rintro ⟨c,hc,hflow⟩
    obtain ⟨ord,hp,hco,hcost,hprof⟩ :=
      (signatureFlowRow_iff base B X E D hbase cost desired c prof).mp hflow
    exact ⟨ord,hp,hco,hcost ▸ hc,hprof⟩
  · rintro ⟨ord,hp,hco,hcost,hprof⟩
    exact ⟨_,hcost,(signatureFlowRow_iff base B X E D hbase cost desired _ prof).mpr
      ⟨ord,hp,hco,rfl,hprof⟩⟩

#print axioms sixFlagFlowEpigraph_iff
#print axioms physical_sixflag_threshold_iff
end ParityAutomaton
