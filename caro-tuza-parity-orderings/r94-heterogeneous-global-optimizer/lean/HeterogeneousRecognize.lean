/- SPDX-License-Identifier: MIT -/
import HeterogeneousRaw
import ExecutableBoundedOracle
namespace GraphDeletionBridge
open ComponentOrderCost SixSignatureDP CertifiedDeletion
variable {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]

def rawHeterogeneousReference (default : V) (G : V→V→Bool)
    (vs S : List V) (pen : V→Flag→Nat) : Option (List V) :=
  let CS := components G (survivors vs S)
  let f := decodeDefault default S CS
  (heterogeneousReferenceOrder (coverAdj G S) (crossAdj G S CS) (internalAdj G S CS)
    (fun v=>pen (f v)) (List.range CS.length) (tags S CS)).map (List.map f)

omit [DecidableEq V] in
theorem rawHeterogeneousReference_correct
    (default : V) (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (vs S : List V) (pen : V→Flag→Nat) (hn : vs.Nodup) (hS : S.Nodup) (hsub : S⊆vs) :
    ∃ order, rawHeterogeneousReference default G vs S pen=some order ∧
      vs.Perm order ∧ ∀ ys,vs.Perm ys → rawSignatureCost G pen [] order≤rawSignatureCost G pen [] ys := by
  let CS := components G (survivors vs S)
  let f := decodeDefault default S CS
  have hids : ∀ j u,Vertex.outside j u∈tags S CS → j∈List.range CS.length :=
    fun j u h=>List.mem_range.mpr ((outside_tag_mem S CS j u).mp h).1
  obtain ⟨order,he,hp,ho⟩ := heterogeneousReferenceOrder_correct
    (coverAdj G S) (crossAdj G S CS) (internalAdj G S CS) (fun v=>pen (f v))
    (List.range CS.length) (tags S CS) (tags_nodup S CS) List.nodup_range hids
  obtain ⟨hraw,hopt⟩ := raw_signature_optimum_from_tags default G sym vs S pen order hn hS hsub hp ho
  exact ⟨order.map f,by simp [rawHeterogeneousReference,CS,f,he],hraw,hopt⟩

def rawHeterogeneousRecognize (default : V) (G : V→V→Bool)
    (vs : List V) (t k : Nat) (pen : V→Flag→Nat) : Option (List V) :=
  (search (fastBoundedOracle G t) k vs).bind (fun S=>rawHeterogeneousReference default G vs S pen)

theorem rawHeterogeneousRecognize_correct (default : V) (G : V→V→Bool)
    (sym : ∀ u v,G u v=G v u) (vs : List V) (t k : Nat) (pen : V→Flag→Nat)
    (hn : vs.Nodup) (order : List V)
    (he : rawHeterogeneousRecognize default G vs t k pen=some order) :
    vs.Perm order ∧ ∀ ys,vs.Perm ys → rawSignatureCost G pen [] order≤rawSignatureCost G pen [] ys := by
  unfold rawHeterogeneousRecognize at he
  cases hs : search (fastBoundedOracle G t) k vs with
  | none=>simp [hs] at he
  | some S=>
    simp only [hs,Option.bind_some] at he
    obtain ⟨hS,hsub,_,_⟩ := fastBounded_search_correct G sym t k vs S hs
    obtain ⟨out,hout,hperm,hopt⟩ := rawHeterogeneousReference_correct default G sym vs S pen hn hS hsub
    rw [hout] at he
    injection he with hEq
    subst out
    exact ⟨hperm,hopt⟩

theorem rawHeterogeneousRecognize_failure_iff (default : V) (G : V→V→Bool)
    (sym : ∀ u v,G u v=G v u) (vs : List V) (t k : Nat) (pen : V→Flag→Nat)
    (hn : vs.Nodup) :
    rawHeterogeneousRecognize default G vs t k pen=none ↔
      ¬∃ S : List V,S.Nodup ∧ S⊆vs ∧ S.length≤k ∧ GoodComponents G t (survivors vs S) := by
  rw [←fastBounded_search_failure_iff G sym t k vs]
  unfold rawHeterogeneousRecognize
  cases hs : search (fastBoundedOracle G t) k vs with
  | none=>simp
  | some S=>
    obtain ⟨hS,hsub,_,_⟩ := fastBounded_search_correct G sym t k vs S hs
    obtain ⟨out,hout,_,_⟩ := rawHeterogeneousReference_correct default G sym vs S pen hn hS hsub
    simp [hout]

#print axioms rawHeterogeneousReference_correct
#print axioms rawHeterogeneousRecognize_correct
#print axioms rawHeterogeneousRecognize_failure_iff
end GraphDeletionBridge
