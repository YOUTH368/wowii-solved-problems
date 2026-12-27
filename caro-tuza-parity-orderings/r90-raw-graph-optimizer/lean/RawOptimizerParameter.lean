/- SPDX-License-Identifier: MIT -/
import RawActualOptimizer
import ActualFamilyBound

namespace GraphDeletionBridge
open CertifiedDeletion ParityAutomaton
variable {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]

/-- Every actual local instance used after successful raw modulator search
has the intended base type threshold and refined label bound. -/
theorem recognized_family_bound (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (vs S : List V) (hn : vs.Nodup) (t k : Nat)
    (hs : search (fastBoundedOracle G t) k vs=some S) :
    S.length≤k ∧
    ∀ j∈List.range (components G (survivors vs S)).length,
      (actualFamilyFor G vs S j).t≤t ∧
      labelBound S.length (actualFamilyFor G vs S j).t ≤ labelBound k t := by
  obtain ⟨_,_,hS,hGood⟩ := fastBounded_search_correct G sym t k vs S hs
  have hn' : (survivors vs S).Nodup := List.filter_sublist.nodup hn
  refine ⟨hS,?_⟩
  intro j hj
  exact ⟨actualTypedFamily_bound G sym S (survivors vs S) j t hn' hGood (List.mem_range.mp hj),
    actual_family_label_bound G sym S (survivors vs S) j t k hn' hGood (List.mem_range.mp hj) hS⟩

#print axioms recognized_family_bound
end GraphDeletionBridge
