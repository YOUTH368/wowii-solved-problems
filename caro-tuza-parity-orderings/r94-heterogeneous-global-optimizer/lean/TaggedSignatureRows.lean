/- SPDX-License-Identifier: MIT -/
import CertifiedSignatureRows
namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton SixSignatureDP ExactMinPlus

def taggedSignatureRows {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (pen : Vertex→Flag→Nat) (emb : LocalVertex k m→Vertex) (j : Nat)
    (desired : List (Fin k)) (solver : SignatureOracle k m) : List ComponentOrderCost.LocalEntry :=
  (checkedSignatureTable base B X E (embeddedPenalty emb pen j) desired solver).map
    (fun e=>⟨e.signature,e.cost,[e.witness.map emb]⟩)

theorem taggedSignatureRows_certified {k m t : Nat}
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
    (solver : SignatureOracle k m) :
    let rows := taggedSignatureRows base B X E pen emb j desired solver
    rows⊆heterogeneousExhaustiveRow GB GA GC pen vertices cv j ∧
      (SignatureOracleComplete base B X E D (embeddedPenalty emb pen j) desired solver →
        Dominates rows (heterogeneousExhaustiveRow GB GA GC pen vertices cv j)) := by
  constructor
  · intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    obtain ⟨hp,hcov,hs,hc⟩ := checkedSignatureTable_sound base B X E
      (embeddedPenalty emb pen j) desired solver z hz
    obtain ⟨hm,hs',hc'⟩ := embedded_heterogeneous_entry base B X E GB GA GC pen emb
      vertices cv j desired hN hV hAdj hCov hDes z.witness hp hcov
    refine List.mem_map.mpr ⟨_,hm,?_⟩
    cases z
    simp only [heterogeneousEntry] at hs' hc' ⊢
    congr 1
    · exact hs'.trans hs.symm
    · exact hc'.trans hc.symm
  · intro hcomp e he
    obtain ⟨prof,hflow,hprof⟩ :=
      (tagged_signature_flow_iff base B X E D hbase GB GA GC pen emb vertices cv j
        desired hN hV hAdj hCov hDes hI e.cost e.signature).mpr ⟨e,he,rfl,rfl⟩
    obtain ⟨z,hz,hs,hc⟩ := checkedSignatureTable_dominates base B X E D hbase
      (embeddedPenalty emb pen j) desired solver hcomp e.cost prof hflow
    exact ⟨⟨z.signature,z.cost,[z.witness.map emb]⟩,List.mem_map.mpr ⟨z,hz,rfl⟩,hs.trans hprof,hc⟩

#print axioms taggedSignatureRows_certified
end GlobalTypedBridge
