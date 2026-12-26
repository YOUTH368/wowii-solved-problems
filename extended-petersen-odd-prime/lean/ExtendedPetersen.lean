/- SPDX-License-Identifier: MIT -/
import CyclicLengthCover
import JoinedSym2Cover
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic
set_option warningAsError true

namespace EPGLayer
open Finset EPGOrbit
variable {V : Type*} [DecidableEq V]

/-- The horizontal edge image contains exactly the unordered edges in its own
layer whose projected edge is in the original set. -/
theorem layerEdge_image_mem_iff (L : Finset (Sym2 V)) (b c e : Bool) (x y : V) :
    s((c,x),(e,y)) ∈ L.image (layerEdge b) ↔
      c=b ∧ e=b ∧ s(x,y) ∈ L := by
  constructor
  · rintro h
    obtain ⟨q,hq,hEq⟩ := mem_image.mp h
    revert hq hEq
    refine Sym2.ind ?_ q
    intro a z hq hEq
    simp only [layerEdge,Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨hbc,hax⟩,⟨hbe,hzy⟩⟩|⟨⟨hbe,hay⟩,⟨hbc,hzx⟩⟩
    · exact ⟨hbc.symm,hbe.symm,by simpa [hax,hzy] using hq⟩
    · have hs : s(x,y)=s(y,x) := Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
      exact ⟨hbc.symm,hbe.symm,by rw [hs]; simpa [hay,hzx] using hq⟩
  · rintro ⟨rfl,rfl,h⟩
    exact mem_image.mpr ⟨s(x,y),h,rfl⟩

/-- A spoke edge has opposite layer coordinates and its common residue
is in the prescribed spoke-label set. -/
theorem spokeEdge_image_mem_iff (S : Finset V) (b c : Bool) (x y : V) :
    s((b,x),(c,y)) ∈ S.image spokeEdge ↔ b≠c ∧ x=y ∧ x∈S := by
  cases b <;> cases c <;>
    simp [spokeEdge,Finset.mem_image,Prod.mk.injEq,eq_comm,and_comm]

end EPGLayer

namespace EPGGraph
open Finset EPGOrbit EPGLayer
variable {n : ℕ} [NeZero n]

/-- Complementary positive length set in the other layer. -/
def otherLengths (R : Finset (ZMod n)) : Finset (ZMod n) :=
  positiveLengths n \ R

/-- False is the R layer; true is the complementary length layer. -/
def sideLengths (R : Finset (ZMod n)) : Bool → Finset (ZMod n)
  | false => R
  | true => otherLengths R

/-- Actual undirected edge set of an extended Petersen graph, prior to the
SimpleGraph construction. All matching spokes are present. -/
def epgEdges (R : Finset (ZMod n)) : Finset (Sym2 (Bool×ZMod n)) :=
  prismCover (edgeCover R) (edgeCover (otherLengths R)) univ

/-- The actual extended Petersen simple graph. The next theorem characterizes
adjacency by the two complementary sets of cyclic lengths and all spokes. -/
def extendedPetersen (R : Finset (ZMod n)) : SimpleGraph (Bool×ZMod n) :=
  SimpleGraph.fromEdgeSet (epgEdges R : Set (Sym2 (Bool×ZMod n)))

omit [NeZero n] in
theorem sideLengths_subset {R : Finset (ZMod n)} (hR : R ⊆ positiveLengths n)
    (b : Bool) : sideLengths R b ⊆ positiveLengths n := by
  cases b
  · exact hR
  · exact sdiff_subset

theorem sideLengths_noOpposite {R : Finset (ZMod n)} (hR : R ⊆ positiveLengths n)
    (b : Bool) : NoOpposite (sideLengths R b) := by
  intro d hd hneg
  exact positiveLengths_noOpposite d (sideLengths_subset hR b hd)
    (sideLengths_subset hR b hneg)

/-- Exact edge membership, with no graph-theoretic abstraction hidden: same
layer uses its assigned cyclic differences, opposite layers use a spoke. -/
theorem epgEdges_mem_iff (R : Finset (ZMod n)) (b c : Bool) (x y : ZMod n) :
    s((b,x),(c,y)) ∈ epgEdges R ↔
      (b=c ∧ (y-x ∈ sideLengths R b ∨ x-y ∈ sideLengths R b)) ∨ (b≠c ∧ x=y) := by
  unfold epgEdges prismCover
  simp only [mem_union,layerEdge_image_mem_iff,spokeEdge_image_mem_iff,
    edgeCover_mem_iff,mem_univ,and_true]
  cases b <;> cases c <;> simp [sideLengths]

theorem epgEdges_no_loop {R : Finset (ZMod n)} (hR : R ⊆ positiveLengths n)
    (v : Bool×ZMod n) : s(v,v) ∉ epgEdges R := by
  rcases v with ⟨b,x⟩
  rw [epgEdges_mem_iff]
  simp only [sub_self,or_self,ne_eq,not_true_eq_false,true_and,false_and,or_false]
  intro h
  exact sideLengths_noOpposite hR b 0 h (by simpa using h)

/-- Constructing the SimpleGraph removes no intended edge: no loops were
present in the actual prism edge cover. -/
theorem extendedPetersen_edgeSet {R : Finset (ZMod n)} (hR : R ⊆ positiveLengths n) :
    (extendedPetersen R).edgeSet = (epgEdges R : Set (Sym2 (Bool×ZMod n))) := by
  rw [extendedPetersen,SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  refine Sym2.ind ?_ e
  intro x y
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    intro hd
    have hxy : x=y := by simpa using hd
    subst y
    exact epgEdges_no_loop hR x h

/-- SimpleGraph adjacency literally agrees with the extended Petersen
connection sets and matching spokes. -/
theorem extendedPetersen_adj_iff {R : Finset (ZMod n)} (hR : R ⊆ positiveLengths n)
    (b c : Bool) (x y : ZMod n) :
    (extendedPetersen R).Adj (b,x) (c,y) ↔
      (b=c ∧ (y-x ∈ sideLengths R b ∨ x-y ∈ sideLengths R b)) ∨ (b≠c ∧ x=y) := by
  rw [← SimpleGraph.mem_edgeSet,extendedPetersen_edgeSet hR]
  exact epgEdges_mem_iff R b c x y

/-- Exact graph edge-set identification for any already assembled joined
directed lists, when the two unordered component edge covers and spokes are
the intended ones. -/
theorem joined_cover_is_edgeSet {R : Finset (ZMod n)} (hR : R ⊆ positiveLengths n)
    (xs ys : List (ZMod n × ZMod n)) (ss : List (ZMod n))
    (hL : (unorderedList xs).toFinset = edgeCover R)
    (hQ : (unorderedList ys).toFinset = edgeCover (otherLengths R))
    (hS : ss.toFinset = univ) :
    ((unorderedList (joinedDir xs ys ss)).toFinset : Set (Sym2 (Bool×ZMod n))) =
      (extendedPetersen R).edgeSet := by
  rw [extendedPetersen_edgeSet hR,joined_unordered_cover,hL,hQ,hS]
  rfl

#print axioms EPGLayer.layerEdge_image_mem_iff
#print axioms EPGLayer.spokeEdge_image_mem_iff
#print axioms sideLengths_subset
#print axioms sideLengths_noOpposite
#print axioms epgEdges_mem_iff
#print axioms epgEdges_no_loop
#print axioms extendedPetersen_edgeSet
#print axioms extendedPetersen_adj_iff
#print axioms joined_cover_is_edgeSet
end EPGGraph
