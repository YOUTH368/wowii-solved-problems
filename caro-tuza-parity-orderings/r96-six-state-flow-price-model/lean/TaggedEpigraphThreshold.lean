/- SPDX-License-Identifier: MIT -/
import SixFlagFlowEpigraph
import HeterogeneousEmbedding

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton SixSignatureDP

/-- The pure finite linear-flow and six-category affine epigraph system
is exact for the actual tagged row cost threshold and profile flags used
by the global checked min-plus optimizer. No external solver is assumed. -/
theorem tagged_sixflag_threshold_iff {k m t : Nat}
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
    (bound : Nat) (sig : List Flag) :
    (∃ prof,sixFlagFlowEpigraph base B X D (embeddedPenalty emb pen j) desired bound prof ∧
      profileFlags prof=sig) ↔
    ∃ e∈heterogeneousExhaustiveRow GB GA GC pen vertices cv j,e.cost≤bound ∧ e.signature=sig := by
  constructor
  · rintro ⟨prof,hflow,hprof⟩
    obtain ⟨c,hc,hrow⟩ := (sixFlagFlowEpigraph_iff base B X D (embeddedPenalty emb pen j) desired bound prof).mp hflow
    obtain ⟨e,he,hec,hs⟩ := (tagged_signature_flow_iff base B X E D hbase GB GA GC pen emb
      vertices cv j desired hN hV hAdj hCov hDes hI c sig).mp ⟨prof,hrow,hprof⟩
    exact ⟨e,he,hec ▸ hc,hs⟩
  · rintro ⟨e,he,hcost,hs⟩
    obtain ⟨prof,hrow,hprof⟩ := (tagged_signature_flow_iff base B X E D hbase GB GA GC pen emb
      vertices cv j desired hN hV hAdj hCov hDes hI e.cost sig).mpr ⟨e,he,rfl,hs⟩
    exact ⟨prof,(sixFlagFlowEpigraph_iff base B X D (embeddedPenalty emb pen j) desired bound prof).mpr
      ⟨e.cost,hcost,hrow⟩,hprof⟩

#print axioms tagged_sixflag_threshold_iff
end GlobalTypedBridge
