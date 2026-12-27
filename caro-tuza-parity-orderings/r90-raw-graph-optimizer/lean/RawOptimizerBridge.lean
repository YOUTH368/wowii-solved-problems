/- SPDX-License-Identifier: MIT -/
import RawObjectiveBridge
import EmbeddedGlobalOptimizer
import ExecutableBoundedOracle

namespace GraphDeletionBridge
open ComponentOrderCost GlobalTypedBridge CertifiedDeletion
variable {V : Type} [BEq V] [LawfulBEq V]

def rawOrderWithFamily (default : V) (G : V→V→Bool)
    (vs S : List V) (typeB : Bool) (family : Nat→TypedComponent S.length) : Option (List V) :=
  let CS := components G (survivors vs S)
  (typedReferenceOrder family (coverAdj G S) (crossAdj G S CS) (internalAdj G S CS)
    typeB (List.range CS.length) (tags S CS)).map
    (List.map (decodeDefault default S CS))

theorem rawOrderWithFamily_correct (default : V) (G : V→V→Bool)
    (sym : ∀ u v,G u v=G v u)
    (vs S : List V) (typeB : Bool) (family : Nat→TypedComponent S.length)
    (hn : vs.Nodup) (hS : S.Nodup) (hsub : S⊆vs)
    (hf : let CS := components G (survivors vs S);
      ∀ j∈List.range CS.length,(family j).Valid (coverAdj G S) (crossAdj G S CS)
        (internalAdj G S CS) (tags S CS) j) :
    ∃ order,rawOrderWithFamily default G vs S typeB family=some order ∧
      vs.Perm order ∧ ∀ ys,vs.Perm ys → rawCost G typeB [] order≤rawCost G typeB [] ys := by
  let CS:=components G (survivors vs S)
  have hids : ∀ j u,Vertex.outside j u∈tags S CS → j∈List.range CS.length :=
    fun j u h=>List.mem_range.mpr ((outside_tag_mem S CS j u).mp h).1
  obtain ⟨order,he,hp,ho⟩ := typedReferenceOrder_correct family
    (coverAdj G S) (crossAdj G S CS) (internalAdj G S CS) typeB (List.range CS.length)
    (tags S CS) (tags_nodup S CS) List.nodup_range hids hf
  obtain ⟨hraw,hopt⟩ := raw_optimum_from_tags default G sym vs S typeB order hn hS hsub hp ho
  exact ⟨order.map (decodeDefault default S CS),by simp [rawOrderWithFamily,CS,he],hraw,hopt⟩

/-- Run actual bounded component recognition, then use the complete
typed reference optimizer. The family constructor must correctly
represent each recovered component on successful deletion. -/
def rawRecognizeOptimize [DecidableEq V] (default : V) (G : V→V→Bool)
    (vs : List V) (t k : Nat) (typeB : Bool)
    (family : (S : List V)→Nat→TypedComponent S.length) : Option (List V) :=
  (search (fastBoundedOracle G t) k vs).bind
    (fun S=>rawOrderWithFamily default G vs S typeB (family S))

def FamilyValid (G : V→V→Bool) (vs : List V) (t : Nat)
    (family : (S : List V)→Nat→TypedComponent S.length) : Prop :=
  ∀ S,S.Nodup → S⊆vs → GoodComponents G t (survivors vs S) →
    let CS := components G (survivors vs S)
    ∀ j∈List.range CS.length,(family S j).Valid (coverAdj G S) (crossAdj G S CS)
      (internalAdj G S CS) (tags S CS) j

theorem rawRecognizeOptimize_correct [DecidableEq V] (default : V) (G : V→V→Bool)
    (sym : ∀ u v,G u v=G v u)
    (vs : List V) (t k : Nat) (typeB : Bool)
    (family : (S : List V)→Nat→TypedComponent S.length)
    (hn : vs.Nodup) (hf : FamilyValid G vs t family)
    (order : List V) (he : rawRecognizeOptimize default G vs t k typeB family=some order) :
    vs.Perm order ∧ ∀ ys,vs.Perm ys → rawCost G typeB [] order≤rawCost G typeB [] ys := by
  unfold rawRecognizeOptimize at he
  cases hs : search (fastBoundedOracle G t) k vs with
  | none=>simp [hs] at he
  | some S=>
    simp only [hs,Option.bind_some] at he
    obtain ⟨hS,hsub,hL,hGood⟩ := fastBounded_search_correct G sym t k vs S hs
    obtain ⟨out,hout,hperm,hopt⟩ := rawOrderWithFamily_correct default G sym vs S typeB (family S)
      hn hS hsub (hf S hS hsub hGood)
    rw [hout] at he
    injection he with hEq
    subst out
    exact ⟨hperm,hopt⟩

theorem rawRecognizeOptimize_failure_iff [DecidableEq V] (default : V) (G : V→V→Bool)
    (sym : ∀ u v,G u v=G v u)
    (vs : List V) (t k : Nat) (typeB : Bool)
    (family : (S : List V)→Nat→TypedComponent S.length)
    (hn : vs.Nodup) (hf : FamilyValid G vs t family) :
    rawRecognizeOptimize default G vs t k typeB family=none ↔
      ¬ ∃ S : List V,S.Nodup ∧ S⊆vs ∧ S.length≤k ∧ GoodComponents G t (survivors vs S) := by
  rw [←fastBounded_search_failure_iff G sym t k vs]
  unfold rawRecognizeOptimize
  cases hs : search (fastBoundedOracle G t) k vs with
  | none=>simp
  | some S=>
    obtain ⟨hS,hsub,_,hGood⟩ := fastBounded_search_correct G sym t k vs S hs
    obtain ⟨out,hout,_,_⟩ := rawOrderWithFamily_correct default G sym vs S typeB (family S)
      hn hS hsub (hf S hS hsub hGood)
    simp [hout]

#print axioms rawOrderWithFamily_correct
#print axioms rawRecognizeOptimize_correct
#print axioms rawRecognizeOptimize_failure_iff
end GraphDeletionBridge
