/- SPDX-License-Identifier: MIT -/
import HeterogeneousFull

namespace ComponentOrderCost
open SixSignatureDP ExactMinPlus

def heterogeneousReferenceRows (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex→Flag→Nat) (vertices cv : List Vertex) (j : Nat) : List LocalEntry :=
  prune (heterogeneousExhaustiveRow B A C pen vertices cv j)

theorem heterogeneousReferenceRows_exact (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex→Flag→Nat) (vertices cv : List Vertex) (j : Nat) :
    heterogeneousReferenceRows B A C pen vertices cv j ⊆ heterogeneousExhaustiveRow B A C pen vertices cv j ∧
    Dominates (heterogeneousReferenceRows B A C pen vertices cv j)
      (heterogeneousExhaustiveRow B A C pen vertices cv j) :=
  ⟨prune_subset _,prune_dominates _⟩

def heterogeneousReferenceOrder (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex→Flag→Nat) (ids : List Nat) (vertices : List Vertex) : Option (List Vertex) :=
  heterogeneousFullOrder B A C pen ids vertices (heterogeneousReferenceRows B A C pen vertices)

theorem heterogeneousReferenceOrder_correct
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool) (pen : Vertex→Flag→Nat)
    (ids : List Nat) (vertices : List Vertex)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids) :
    ∃ order, heterogeneousReferenceOrder B A C pen ids vertices=some order ∧
      vertices.Perm order ∧ ∀ ys, vertices.Perm ys →
        signatureMaskCost B A C pen (fun _=>true) [] order≤
          signatureMaskCost B A C pen (fun _=>true) [] ys := by
  let rows := heterogeneousReferenceRows B A C pen vertices
  have hr : ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      rows cv j⊆heterogeneousExhaustiveRow B A C pen vertices cv j ∧
      Dominates (rows cv j) (heterogeneousExhaustiveRow B A C pen vertices cv j) :=
    fun cv _ j _ => heterogeneousReferenceRows_exact B A C pen vertices cv j
  obtain ⟨r,hr'⟩ := heterogeneousFullEntry_exists B A C pen ids vertices rows hn hi hids hr
  obtain ⟨hp,_,ho⟩ := heterogeneousFullEntry_correct B A C pen ids vertices rows hn hi hids hr r hr'
  exact ⟨reconstructOrder ids r,by simp [heterogeneousReferenceOrder,heterogeneousFullOrder,rows,hr'],hp,ho⟩

#print axioms heterogeneousReferenceRows_exact
#print axioms heterogeneousReferenceOrder_correct
end ComponentOrderCost
