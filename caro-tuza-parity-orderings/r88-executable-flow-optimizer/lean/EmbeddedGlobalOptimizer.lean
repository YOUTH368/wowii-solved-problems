import EmbeddedReferenceTable
import FastGraphDP

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton ExactMinPlus SixSignatureDP

/-- Heterogeneous sized typed components representing a tagged graph.
The supplied inverse cover ordering need only be correct on cover permutations. -/
structure TypedComponent (k : Nat) where
  m : Nat
  t : Nat
  base : Fin m→Fin t
  B : Fin k→Fin k→Bool
  X : Fin m→Fin k→Bool
  E : Fin m→Fin m→Bool
  D : Fin t→Fin t→Bool
  emb : LocalVertex k m→Vertex
  coverOrder : List Vertex→List (Fin k)

def TypedComponent.Valid {k : Nat} (T : TypedComponent k)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (vertices : List Vertex) (j : Nat) : Prop :=
  (∀ u v, u≠v → T.E u v=T.D (T.base u) (T.base v)) ∧
  ((localVertices k T.m).map T.emb).Perm (vertices.filter (localView j)) ∧
  (∀ u v, localAdj T.B T.X T.E u v=adj GB GA GC (T.emb u) (T.emb v)) ∧
  (∀ u, isCover (T.emb u)=localCover u) ∧
  (∀ u v,T.emb u=T.emb v→u=v) ∧
  (∀ cv,(vertices.filter isCover).Perm cv →
    ((T.coverOrder cv).map (Sum.inl : Fin k→LocalVertex k T.m)).map T.emb=cv)

def typedProvider {k : Nat} (family : Nat→TypedComponent k) (typeB : Bool)
    (solver : (j : Nat)→CountOracle (labelBound k (family j).t))
    (cv : List Vertex) (j : Nat) : List ComponentOrderCost.LocalEntry :=
  let T := family j
  embeddedPhysicalTable T.base T.B T.X T.D T.emb typeB (T.coverOrder cv) (solver j)

theorem typedProvider_correct {k : Nat} (family : Nat→TypedComponent k)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (solver : (j : Nat)→CountOracle (labelBound k (family j).t))
    (hN : vertices.Nodup)
    (hv : ∀ j∈ids,(family j).Valid GB GA GC vertices j)
    (hc : ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      OracleComplete (family j).base (family j).B (family j).X (family j).D typeB
        ((family j).coverOrder cv) (solver j)) :
    ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      typedProvider family typeB solver cv j⊆exhaustiveRow GB GA GC typeB vertices cv j ∧
      Dominates (typedProvider family typeB solver cv j) (exhaustiveRow GB GA GC typeB vertices cv j) := by
  intro cv hcv j hj
  let T := family j
  obtain ⟨hb,hu,ha,hc',hi,hd⟩ := hv j hj
  constructor
  · intro z hz
    exact embeddedPhysicalTable_subset T.base T.B T.X T.E T.D hb GB GA GC T.emb vertices cv j
      typeB (T.coverOrder cv) hN hu ha hc' (hd cv hcv) (solver j) z hz
  · exact embeddedPhysicalTable_dominates T.base T.B T.X T.E T.D hb GB GA GC
      T.emb vertices cv j typeB (T.coverOrder cv) hN hu ha hc' (hd cv hcv) hi
      (solver j) (hc cv hcv j hj)

/-- Actual global order returned by typed solver-driven DP, not a
mere signature or optimum score. -/
def typedGlobalOrder {k : Nat} (family : Nat→TypedComponent k)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (solver : (j : Nat)→CountOracle (labelBound k (family j).t)) : Option (List Vertex) :=
  fastFullOrder GB GA GC typeB ids vertices (typedProvider family typeB solver)

theorem typedGlobalOrder_correct {k : Nat} (family : Nat→TypedComponent k)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (solver : (j : Nat)→CountOracle (labelBound k (family j).t))
    (hN : vertices.Nodup) (hI : ids.Nodup)
    (hids : ∀ j u,Vertex.outside j u∈vertices→j∈ids)
    (hv : ∀ j∈ids,(family j).Valid GB GA GC vertices j)
    (hc : ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      OracleComplete (family j).base (family j).B (family j).X (family j).D typeB
        ((family j).coverOrder cv) (solver j)) :
    ∃ order, typedGlobalOrder family GB GA GC typeB ids vertices solver=some order ∧
      vertices.Perm order ∧ ∀ ys, vertices.Perm ys →
      maskCost GB GA GC typeB (fun _=>true) [] order≤maskCost GB GA GC typeB (fun _=>true) [] ys := by
  have hr := typedProvider_correct family GB GA GC typeB ids vertices solver hN hv hc
  obtain ⟨r,he⟩ := fastFullEntry_exists GB GA GC typeB ids vertices _ hN hI hids hr
  obtain ⟨hp,_,ho⟩ := fastFullEntry_correct GB GA GC typeB ids vertices _ hN hI hids hr r he
  exact ⟨reconstructOrder ids r,by simp [typedGlobalOrder,fastFullOrder,he],hp,ho⟩

/-- Fully executable unconditional global optimizer, using the exhaustive
bounded integer-count oracle. No FPT running-time claim. -/
def typedReferenceOrder {k : Nat} (family : Nat→TypedComponent k)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex) : Option (List Vertex) :=
  typedGlobalOrder family GB GA GC typeB ids vertices
    (fun j=>let T:=family j; refinedReferenceOracle T.base T.B T.X T.D typeB)

theorem typedReferenceOrder_correct {k : Nat} (family : Nat→TypedComponent k)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (hN : vertices.Nodup) (hI : ids.Nodup)
    (hids : ∀ j u,Vertex.outside j u∈vertices→j∈ids)
    (hv : ∀ j∈ids,(family j).Valid GB GA GC vertices j) :
    ∃ order, typedReferenceOrder family GB GA GC typeB ids vertices=some order ∧
      vertices.Perm order ∧ ∀ ys, vertices.Perm ys →
      maskCost GB GA GC typeB (fun _=>true) [] order≤maskCost GB GA GC typeB (fun _=>true) [] ys :=
  typedGlobalOrder_correct family GB GA GC typeB ids vertices _ hN hI hids hv
    (fun cv _ j _=>refinedReferenceOracle_complete (family j).base (family j).B (family j).X
      (family j).D typeB ((family j).coverOrder cv))

#print axioms typedProvider_correct
#print axioms typedGlobalOrder_correct
#print axioms typedReferenceOrder_correct
end GlobalTypedBridge
