/- SPDX-License-Identifier: MIT -/
import ActualOneSumOrder
set_option warningAsError true
set_option maxHeartbeats 0
namespace ParityBlock
variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each piece carries an actual graph order given by integer ranks. -/
structure OrderedPiece (V : Type*) where
  vertices : Finset V
  rank : V → ℤ

def pieceUnion : List (OrderedPiece V) → Finset V
  | [] => ∅
  | p::ps => pieceUnion ps ∪ p.vertices

def pieceContribution (p : OrderedPiece V) (v : V) : Sig :=
  if v ∈ p.vertices then orderSignature G p.vertices p.rank v else zero

def aggregateSignature : List (OrderedPiece V) → V → Sig
  | [],_ => zero
  | p::ps,v => merge (aggregateSignature ps v) (pieceContribution G p v)

/-- A constructive certificate for a graph assembled from pieces in
reverse attachment order. Every new piece meets the previous union in
one root, and all edges of the new induced union lie in one of the two
pieces. This includes an incidence-tree ordering of actual blocks;
the existence of such an ordering from a general graph's decomposition
is separate. -/
inductive PieceAssembly : List (OrderedPiece V) → Prop
  | singleton (p : OrderedPiece V) (h : RankDistinct p.vertices p.rank) :
      PieceAssembly [p]
  | attach {ps : List (OrderedPiece V)} (p : OrderedPiece V) (r : V)
      (old : PieceAssembly ps)
      (hrOld : r ∈ pieceUnion ps) (hrNew : r ∈ p.vertices)
      (hover : ∀ u ∈ pieceUnion ps, u ∈ p.vertices → u = r)
      (hedge : EdgesWithinPieces G (pieceUnion ps) p.vertices)
      (hRank : RankDistinct p.vertices p.rank) :
      PieceAssembly (p::ps)

theorem aggregateSignature_not_mem (ps : List (OrderedPiece V)) (v : V)
    (hv : v ∉ pieceUnion ps) : aggregateSignature G ps v = zero := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hOld : v ∉ pieceUnion ps := fun h => hv (Finset.mem_union.mpr (Or.inl h))
    have hNew : v ∉ p.vertices := fun h => hv (Finset.mem_union.mpr (Or.inr h))
    rw [aggregateSignature,ih hOld,pieceContribution,if_neg hNew,zero_merge]

/-- All locally chosen actual vertex orders in a certified one-sum
assembly can be realized simultaneously in one actual global order.
The resulting actual signature at every vertex equals the merge of
its local signatures, with no assumption on graph order or degrees. -/
theorem actual_piece_assembly (ps : List (OrderedPiece V)) (h : PieceAssembly G ps) :
    ∃ F : V → ℤ, RankDistinct (pieceUnion ps) F ∧
      ∀ v ∈ pieceUnion ps, orderSignature G (pieceUnion ps) F v =
        aggregateSignature G ps v := by
  induction h with
  | singleton p hp =>
    refine ⟨p.rank,?_,?_⟩
    · simpa [pieceUnion] using hp
    · intro v hv
      have hv' : v ∈ p.vertices := by simpa [pieceUnion] using hv
      simp [pieceUnion,aggregateSignature,pieceContribution,hv',zero_merge]
  | @attach ps p r old hrOld hrNew hover hedge hRank ih =>
    obtain ⟨f,hf,hAgg⟩ := ih
    obtain ⟨F,hF,hRoot,hL,hR⟩ :=
      actual_one_sum_order G f p.rank hrOld hrNew hover hf hRank hedge
    refine ⟨F,by simpa only [pieceUnion] using hF,?_⟩
    intro v hv
    have hvU : v ∈ pieceUnion ps ∪ p.vertices := by simpa only [pieceUnion] using hv
    by_cases hvR : v = r
    · subst v
      simpa only [pieceUnion,aggregateSignature,pieceContribution,if_pos hrNew,hAgg r hrOld] using hRoot
    · rcases Finset.mem_union.mp hvU with hvOld | hvNew
      · have hNew : v ∉ p.vertices := fun h => hvR (hover v hvOld h)
        rw [pieceUnion,hL v hvOld hvR,aggregateSignature,hAgg v hvOld,pieceContribution,if_neg hNew,
          merge_comm (aggregateSignature G ps v) zero,zero_merge]
      · have hOld : v ∉ pieceUnion ps := fun h => hvR (hover v h hvNew)
        rw [pieceUnion,hR v hvNew hvR,aggregateSignature,aggregateSignature_not_mem G ps v hOld,
          pieceContribution,if_pos hvNew,zero_merge]

#print axioms aggregateSignature_not_mem
#print axioms actual_piece_assembly
end ParityBlock
