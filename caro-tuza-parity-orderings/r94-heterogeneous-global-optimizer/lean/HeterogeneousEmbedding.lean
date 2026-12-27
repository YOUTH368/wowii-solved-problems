/- SPDX-License-Identifier: MIT -/
import SignatureFlowRow
import HeterogeneousReference
import EmbeddedLocalRows
namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton SixSignatureDP

def embeddedPenalty {V : Type} (emb : V→Vertex) (pen : Vertex→Flag→Nat)
    (j : Nat) (v : V) (s : Flag) : Nat :=
  if inComponent j (emb v) then pen (emb v) s else 0

theorem embedded_signature_cost {V : Type} (emb : V→Vertex)
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool) (pen : Vertex→Flag→Nat)
    (j : Nat) (pre xs : List V) :
    physical_cost_nat (embeddedPenalty emb pen j) (fun u v=>adj B A C (emb u) (emb v)) pre xs =
      selectedSignatureCost B A C pen j (pre.map emb) (xs.map emb) := by
  induction xs generalizing pre with
  | nil=>rfl
  | cons v vs ih=>
    rw [physical_cost_nat,ih,List.map_cons,selectedSignatureCost,List.map_append,List.map_cons,List.map_nil]
    simp only [embeddedPenalty,signatureCost,List.countP_map,Function.comp_def]

theorem embedded_heterogeneous_entry {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (pen : Vertex→Flag→Nat) (emb : LocalVertex k m→Vertex)
    (vertices cv : List Vertex) (j : Nat) (desired : List (Fin k))
    (hN : vertices.Nodup)
    (hV : ((localVertices k m).map emb).Perm (vertices.filter (localView j)))
    (hAdj : ∀ u v, localAdj B X E u v=adj GB GA GC (emb u) (emb v))
    (hCov : ∀ u, isCover (emb u)=localCover u)
    (hDes : (desired.map (Sum.inl : Fin k→LocalVertex k m)).map emb=cv)
    (order : List (LocalVertex k m))
    (hp : (localVertices k m).Perm order)
    (hco : order.filter localCover=desired.map Sum.inl) :
    let w := order.map emb
    let e := heterogeneousEntry GB GA GC pen cv j w
    w∈actualOptions vertices cv j ∧
    e.signature=profileFlags (physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] order) ∧
    e.cost=physical_cost_nat (embeddedPenalty emb pen j) (localAdj B X E) [] order := by
  have hP : (vertices.filter (localView j)).Perm (order.map emb) := hV.symm.trans (hp.map emb)
  have hn := hP.nodup (List.Pairwise.filter _ hN)
  have hl : ∀ u∈order,localView j (emb u)=true := by
    intro u hu
    exact (List.mem_filter.mp (hP.mem_iff.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩))).2
  have hc : ∀ u∈order,coverLabel k (refinedLabel base X u)=isCover (emb u) := by
    intro u _
    rw [hCov]
    exact coverLabel_refined base X u
  have hpred : isCover ∘ emb=(localCover : LocalVertex k m→Bool) := funext hCov
  have hcover : (order.map emb).filter isCover=cv := by
    rw [List.filter_map,hpred,hco,hDes]
  obtain ⟨hs,_⟩ := scoped_embedded_entry emb (refinedLabel base X) GB GA GC (coverLabel k)
    false j order cv hl hc hn hcover
  have hA : (fun u v=>adj GB GA GC (emb u) (emb v))=localAdj B X E := by
    funext u v
    exact (hAdj u v).symm
  rw [hA] at hs
  refine ⟨(actualOptions_exact vertices cv j _).mpr ⟨hP,hcover⟩,?_,?_⟩
  · exact hs
  · dsimp [heterogeneousEntry]
    rw [←hA,embedded_signature_cost]
    rfl

/-- A genuine tagged local row has exactly the same cost and cover signature
as a feasible typed signature-count assignment model; converse as well. -/
theorem tagged_signature_flow_iff {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool) (D : Fin t→Fin t→Bool)
    (hbase : ∀ u v,u≠v→E u v=D (base u) (base v))
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (pen : Vertex→Flag→Nat) (emb : LocalVertex k m→Vertex)
    (vertices cv : List Vertex) (j : Nat) (desired : List (Fin k))
    (hN : vertices.Nodup)
    (hV : ((localVertices k m).map emb).Perm (vertices.filter (localView j)))
    (hAdj : ∀ u v, localAdj B X E u v=adj GB GA GC (emb u) (emb v))
    (hCov : ∀ u, isCover (emb u)=localCover u)
    (hDes : (desired.map (Sum.inl : Fin k→LocalVertex k m)).map emb=cv)
    (hI : ∀ u v,emb u=emb v→u=v)
    (c : Nat) (sig : List Flag) :
    (∃ prof,signatureFlowRow base B X D (embeddedPenalty emb pen j) desired c prof ∧
      profileFlags prof=sig) ↔
    ∃ e∈heterogeneousExhaustiveRow GB GA GC pen vertices cv j,e.cost=c ∧ e.signature=sig := by
  constructor
  · rintro ⟨prof,hflow,hsig⟩
    obtain ⟨ord,hp,hcov,hcost,hprof⟩ :=
      (signatureFlowRow_iff base B X E D hbase (embeddedPenalty emb pen j) desired c prof).mp hflow
    obtain ⟨hm,hs,hc⟩ := embedded_heterogeneous_entry base B X E GB GA GC pen emb
      vertices cv j desired hN hV hAdj hCov hDes ord hp hcov
    let e := heterogeneousEntry GB GA GC pen cv j (ord.map emb)
    exact ⟨e,List.mem_map.mpr ⟨_,hm,rfl⟩,hc.trans hcost,hs.trans (congrArg profileFlags hprof |>.trans hsig)⟩
  · rintro ⟨e,he,hcost,hsig⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    obtain ⟨hp,hcv⟩ := (actualOptions_exact vertices cv j w).mp hw
    obtain ⟨ord,ho,hmap⟩ := lift_map_perm emb (localVertices k m) w (hV.trans hp)
    have hpred : isCover ∘ emb=(localCover : LocalVertex k m→Bool) := funext hCov
    have hcover : ord.filter localCover=desired.map Sum.inl := by
      apply list_map_inj_of_inj emb _ _ hI
      rw [hDes,←hpred,←List.filter_map,hmap,hcv]
    obtain ⟨_,hs,hc⟩ := embedded_heterogeneous_entry base B X E GB GA GC pen emb
      vertices cv j desired hN hV hAdj hCov hDes ord ho hcover
    rw [hmap] at hs hc
    let prof := physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] ord
    refine ⟨prof,?_,hs.symm.trans hsig⟩
    exact (signatureFlowRow_iff base B X E D hbase (embeddedPenalty emb pen j) desired c prof).mpr
      ⟨ord,ho,hcover,hc.symm.trans hcost,rfl⟩

#print axioms embedded_signature_cost
#print axioms embedded_heterogeneous_entry
#print axioms tagged_signature_flow_iff
end GlobalTypedBridge
