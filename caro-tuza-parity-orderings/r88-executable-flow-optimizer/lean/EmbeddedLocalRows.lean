import ScopedEmbeddingBridge
import ExecutableRefinedRow
import ExhaustiveGraphOptimizer

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton SixSignatureDP

theorem lift_map_perm {α β : Type} (f : α→β) (vs : List α) (w : List β)
    (h : (vs.map f).Perm w) : ∃ order : List α, vs.Perm order ∧ order.map f=w := by
  induction w generalizing vs with
  | nil =>
    have hnil : vs.map f = [] := h.symm.nil_eq.symm
    have hv : vs=[] := List.map_eq_nil_iff.mp hnil
    subst vs
    exact ⟨[],List.Perm.nil,rfl⟩
  | cons a as ih =>
    have ha : a∈vs.map f := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨v,hv,hl⟩ := List.mem_map.mp ha
    obtain ⟨before,after,he⟩ := List.mem_iff_append.mp hv
    subst vs
    have hp : (before++v::after).Perm (v::(before++after)) := List.perm_middle
    have hm := hp.map f
    have h' := hm.symm.trans h
    simp only [List.map_cons,hl] at h'
    obtain ⟨rest,hr,he⟩ := ih _ h'.cons_inv
    exact ⟨v::rest,hp.trans (hr.cons v),by simp [hl,he]⟩

theorem list_map_inj_of_inj {α β : Type} (f : α→β) (xs ys : List α)
    (hi : ∀ u v, f u=f v → u=v) (h : xs.map f=ys.map f) : xs=ys := by
  induction xs generalizing ys with
  | nil => exact (List.map_eq_nil_iff.mp h.symm).symm
  | cons u us ih =>
    cases ys with
    | nil => simp at h
    | cons v vs =>
      have h' : f u=f v ∧ us.map f=vs.map f := by simpa using h
      rw [hi _ _ h'.1,ih _ h'.2]

/-- The actual mapped local physical vertex list of an extracted row is
one of the tagged visible graph permutations, with exact vector and cost. -/
theorem extracted_embedded_entry {k m t : Nat}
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
    (charge : Nat) (prof : CoverProfile) (x : TraceArc (labelBound k t)→Nat)
    (order : List (LocalVertex k m))
    (h : extractLocalOrder base B X D typeB desired charge prof x=some order) :
    let w := order.map emb
    w∈actualOptions vertices cv j ∧
    (ComponentOrderCost.makeLocalEntry GB GA GC typeB cv j w).signature=profileFlags prof ∧
    (ComponentOrderCost.makeLocalEntry GB GA GC typeB cv j w).cost=charge := by
  obtain ⟨hp,hcov,hcost,hprof⟩ := extractLocalOrder_sound base B X E D hbase typeB desired charge prof x order h
  have hP : (vertices.filter (localView j)).Perm (order.map emb) := hV.symm.trans (hp.map emb)
  have hn := hP.nodup (List.Pairwise.filter _ hN)
  have hl : ∀ u∈order, localView j (emb u)=true := by
    intro u hu
    have H := hP.mem_iff.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
    exact (List.mem_filter.mp H).2
  have hc : ∀ u∈order, coverLabel k (refinedLabel base X u)=isCover (emb u) := by
    intro u _
    rw [hCov]
    exact coverLabel_refined base X u
  have hpred : isCover ∘ emb = (localCover : LocalVertex k m→Bool) := funext hCov
  have hcover : (order.map emb).filter isCover=cv := by
    rw [List.filter_map,hpred,hcov,hDes]
  obtain ⟨hs,hcst⟩ := scoped_embedded_entry emb (refinedLabel base X) GB GA GC
    (coverLabel k) typeB j order cv hl hc hn hcover
  have hA : (fun u v=>adj GB GA GC (emb u) (emb v))=localAdj B X E := by
    funext u v
    exact (hAdj u v).symm
  rw [hA,hprof] at hs
  rw [hA,hcost] at hcst
  exact ⟨(actualOptions_exact vertices cv j _).mpr ⟨hP,hcover⟩,hs,hcst⟩

/-- Conversely every legitimate tagged local ordering comes from an actual
typed local ordering under an injective complete embedding of the local universe. -/
theorem tagged_option_physical {k m t : Nat}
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
    (hI : ∀ u v, emb u=emb v → u=v)
    (w : List Vertex) (hw : w∈actualOptions vertices cv j) :
    let e := ComponentOrderCost.makeLocalEntry GB GA GC typeB cv j w
    ∃ prof, physicalRow base B X E typeB desired e.cost prof ∧
      e.signature=profileFlags prof := by
  obtain ⟨hp,hcv⟩ := (actualOptions_exact vertices cv j w).mp hw
  obtain ⟨order,ho,hmap⟩ := lift_map_perm emb (localVertices k m) w (hV.trans hp)
  have hpred : isCover ∘ emb = (localCover : LocalVertex k m→Bool) := funext hCov
  have hcover : order.filter localCover=desired.map Sum.inl := by
    apply list_map_inj_of_inj emb _ _ hI
    rw [hDes,←hpred,←List.filter_map,hmap,hcv]
  have hn : (order.map emb).Nodup := by rw [hmap]; exact hp.nodup (List.Pairwise.filter _ hN)
  have hl : ∀ u∈order, localView j (emb u)=true := by
    intro u hu
    have H : emb u∈w := by rw [←hmap]; exact List.mem_map.mpr ⟨u,hu,rfl⟩
    exact (List.mem_filter.mp (hp.mem_iff.mpr H)).2
  have hc : ∀ u∈order, coverLabel k (refinedLabel base X u)=isCover (emb u) := by
    intro u _
    rw [hCov]
    exact coverLabel_refined base X u
  have hcover' : (order.map emb).filter isCover=cv := by rw [hmap,hcv]
  obtain ⟨hs,hcst⟩ := scoped_embedded_entry emb (refinedLabel base X) GB GA GC
    (coverLabel k) typeB j order cv hl hc hn hcover'
  have hA : (fun u v=>adj GB GA GC (emb u) (emb v))=localAdj B X E := by
    funext u v
    exact (hAdj u v).symm
  rw [hA,hmap] at hs hcst
  refine ⟨physicalCoverProfile (refinedLabel base X) (localAdj B X E) (coverLabel k) [] order,
    ⟨order,ho,hcover,hcst.symm,rfl⟩,hs⟩

#print axioms lift_map_perm
#print axioms list_map_inj_of_inj
#print axioms extracted_embedded_entry
#print axioms tagged_option_physical
end GlobalTypedBridge
