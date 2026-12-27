import EmbeddedLocalRows
import ExecutablePhysicalTable

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton ExactMinPlus SixSignatureDP

def mapEmbeddedEntry {k m : Nat} (emb : LocalVertex k m→Vertex)
    (e : ParityAutomaton.LocalEntry k m) : ComponentOrderCost.LocalEntry :=
  ⟨e.signature,e.cost,[e.witness.map emb]⟩

/-- A local table entry from real typed permutations becomes exactly a
tagged global row entry, with its actual physical witness, not a synthetic
signature/cost pair. -/
theorem map_local_entry_exact {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (emb : LocalVertex k m→Vertex)
    (vertices cv : List Vertex) (j : Nat) (typeB : Bool) (desired : List (Fin k))
    (hN : vertices.Nodup)
    (hV : ((localVertices k m).map emb).Perm (vertices.filter (localView j)))
    (hAdj : ∀ u v, localAdj B X E u v=adj GB GA GC (emb u) (emb v))
    (hCov : ∀ u, isCover (emb u)=localCover u)
    (hDes : (desired.map (Sum.inl : Fin k→LocalVertex k m)).map emb=cv)
    (e : ParityAutomaton.LocalEntry k m)
    (he : e∈actualLocalRow base B X E typeB desired) :
    e.witness.map emb ∈ actualOptions vertices cv j ∧
      mapEmbeddedEntry emb e =
        ComponentOrderCost.makeLocalEntry GB GA GC typeB cv j (e.witness.map emb) := by
  obtain ⟨hp,hcover,hm⟩ := (actualLocalRow_membership base B X E typeB desired e).mp he
  have hP : (vertices.filter (localView j)).Perm (e.witness.map emb) := hV.symm.trans (hp.map emb)
  have hn := hP.nodup (List.Pairwise.filter _ hN)
  have hl : ∀ u∈e.witness, localView j (emb u)=true := by
    intro u hu
    have H := hP.mem_iff.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    exact (List.mem_filter.mp H).2
  have hc : ∀ u∈e.witness, coverLabel k (refinedLabel base X u)=isCover (emb u) := by
    intro u _
    rw [hCov]
    exact coverLabel_refined base X u
  have hpred : isCover ∘ emb = (localCover : LocalVertex k m→Bool) := funext hCov
  have hcv : (e.witness.map emb).filter isCover=cv := by
    rw [List.filter_map,hpred,hcover,hDes]
  obtain ⟨hs,hcst⟩ := scoped_embedded_entry emb (refinedLabel base X) GB GA GC
    (coverLabel k) typeB j e.witness cv hl hc hn hcv
  have hA : (fun u v=>adj GB GA GC (emb u) (emb v))=localAdj B X E := by
    funext u v
    exact (hAdj u v).symm
  rw [hA] at hs hcst
  have hs' := congrArg Entry.signature hm
  have hc' := congrArg Entry.cost hm
  change profileFlags (physicalCoverProfile (refinedLabel base X) (localAdj B X E)
    (coverLabel k) [] e.witness)=e.signature at hs'
  change physicalObjective (fun a=>!(coverLabel k a)) typeB (localAdj B X E)
    (refinedLabel base X) [] e.witness=e.cost at hc'
  refine ⟨(actualOptions_exact vertices cv j _).mpr ⟨hP,hcv⟩,?_⟩
  cases e
  simp only [mapEmbeddedEntry,ComponentOrderCost.makeLocalEntry,Entry.mk.injEq]
  exact ⟨(hs.trans hs').symm,(hcst.trans hc').symm,True.intro⟩

/-- Sound and dominating replacement row for a complete typed-component
solver, transported into the identical global DP entry model. -/
def embeddedPhysicalTable {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (D : Fin t→Fin t→Bool)
    (emb : LocalVertex k m→Vertex) (typeB : Bool) (desired : List (Fin k))
    (solver : CountOracle (labelBound k t)) : List ComponentOrderCost.LocalEntry :=
  (executablePhysicalTable base B X D typeB desired solver).map (mapEmbeddedEntry emb)

theorem embeddedPhysicalTable_subset {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (D : Fin t→Fin t→Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (emb : LocalVertex k m→Vertex)
    (vertices cv : List Vertex) (j : Nat) (typeB : Bool) (desired : List (Fin k))
    (hN : vertices.Nodup)
    (hV : ((localVertices k m).map emb).Perm (vertices.filter (localView j)))
    (hAdj : ∀ u v, localAdj B X E u v=adj GB GA GC (emb u) (emb v))
    (hCov : ∀ u, isCover (emb u)=localCover u)
    (hDes : (desired.map (Sum.inl : Fin k→LocalVertex k m)).map emb=cv)
    (solver : CountOracle (labelBound k t))
    (z : ComponentOrderCost.LocalEntry)
    (hz : z∈embeddedPhysicalTable base B X D emb typeB desired solver) :
    z∈(actualOptions vertices cv j).map (ComponentOrderCost.makeLocalEntry GB GA GC typeB cv j) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  have he' := executablePhysicalTable_sound base B X E D hbase typeB desired solver e he
  obtain ⟨hw,hm⟩ := map_local_entry_exact base B X E GB GA GC emb vertices cv j typeB desired
    hN hV hAdj hCov hDes e he'
  exact List.mem_map.mpr ⟨e.witness.map emb,hw,hm.symm⟩

theorem embeddedPhysicalTable_dominates {k m t : Nat}
    (base : Fin m→Fin t) (B : Fin k→Fin k→Bool)
    (X : Fin m→Fin k→Bool) (E : Fin m→Fin m→Bool)
    (D : Fin t→Fin t→Bool) (hbase : ∀ u v, u≠v → E u v=D (base u) (base v))
    (GB : Nat→Nat→Bool) (GA GC : Nat→Nat→Nat→Bool)
    (emb : LocalVertex k m→Vertex)
    (vertices cv : List Vertex) (j : Nat) (typeB : Bool) (desired : List (Fin k))
    (hN : vertices.Nodup)
    (hV : ((localVertices k m).map emb).Perm (vertices.filter (localView j)))
    (hAdj : ∀ u v, localAdj B X E u v=adj GB GA GC (emb u) (emb v))
    (hCov : ∀ u, isCover (emb u)=localCover u)
    (hDes : (desired.map (Sum.inl : Fin k→LocalVertex k m)).map emb=cv)
    (hI : ∀ u v, emb u=emb v → u=v)
    (solver : CountOracle (labelBound k t))
    (hcomplete : OracleComplete base B X D typeB desired solver) :
    Dominates (embeddedPhysicalTable base B X D emb typeB desired solver)
      ((actualOptions vertices cv j).map (ComponentOrderCost.makeLocalEntry GB GA GC typeB cv j)) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨prof,hph,hs⟩ := tagged_option_physical base B X E GB GA GC emb vertices cv j typeB desired
    hN hV hAdj hCov hDes hI w hw
  obtain ⟨e,he,heSig,heCost⟩ := actualLocalRow_from_physical base B X E typeB desired _ prof hph
  obtain ⟨y,hy,hs',hc'⟩ := executablePhysicalTable_dominates base B X E D hbase typeB desired solver hcomplete e he
  exact ⟨mapEmbeddedEntry emb y,List.mem_map.mpr ⟨y,hy,rfl⟩,
    hs'.trans (heSig.trans hs.symm),by rw [show (mapEmbeddedEntry emb y).cost=y.cost from rfl,← heCost]; exact hc'⟩

#print axioms map_local_entry_exact
#print axioms embeddedPhysicalTable_subset
#print axioms embeddedPhysicalTable_dominates
end GlobalTypedBridge
