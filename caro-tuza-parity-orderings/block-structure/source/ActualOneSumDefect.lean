/- SPDX-License-Identifier: MIT -/
import ActualOneSumOrder
set_option warningAsError true
set_option maxHeartbeats 0
namespace ParityBlock
variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def chosenPenalty (B : Bool) (s : Sig) : ℕ :=
  if B then penaltyB s else penaltyA s

def rankDefect (B : Bool) (S : Finset V) (f : V → ℤ) : ℕ :=
  ∑ v ∈ S, chosenPenalty B (orderSignature G S f v)

def oneSumCost (B : Bool) (S T : Finset V) (r : V) (f g : V → ℤ) : ℕ :=
  (∑ v ∈ S.erase r, chosenPenalty B (orderSignature G S f v)) +
  (∑ v ∈ T.erase r, chosenPenalty B (orderSignature G T g v)) +
  chosenPenalty B (merge (orderSignature G S f r) (orderSignature G T g r))

/-- The shared-vertex penalty is evaluated after merging the actual
signatures, and every other vertex contributes exactly once. -/
theorem rankDefect_eq_oneSumCost {S T : Finset V} {r : V}
    (B : Bool) (f g F : V → ℤ) (hr : r ∈ S)
    (hover : ∀ v ∈ S, v ∈ T → v = r)
    (hRoot : orderSignature G (S ∪ T) F r =
      merge (orderSignature G S f r) (orderSignature G T g r))
    (hL : ∀ v ∈ S, v ≠ r → orderSignature G (S ∪ T) F v = orderSignature G S f v)
    (hT : ∀ v ∈ T, v ≠ r → orderSignature G (S ∪ T) F v = orderSignature G T g v) :
    rankDefect G B (S ∪ T) F = oneSumCost G B S T r f g := by
  have hR : r ∈ S ∪ T := Finset.mem_union.mpr (Or.inl hr)
  have hd : Disjoint (S.erase r) (T.erase r) := by
    apply Finset.disjoint_left.mpr
    intro v hv ht
    exact (Finset.mem_erase.mp hv).1
      (hover v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp ht).2)
  have hSumL : (∑ v ∈ S.erase r, chosenPenalty B (orderSignature G (S ∪ T) F v)) =
      ∑ v ∈ S.erase r, chosenPenalty B (orderSignature G S f v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [hL v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1]
  have hSumT : (∑ v ∈ T.erase r, chosenPenalty B (orderSignature G (S ∪ T) F v)) =
      ∑ v ∈ T.erase r, chosenPenalty B (orderSignature G T g v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [hT v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1]
  unfold rankDefect oneSumCost
  rw [←(S ∪ T).sum_erase_add
    (fun v => chosenPenalty B (orderSignature G (S ∪ T) F v)) hR,
    Finset.erase_union_distrib,Finset.sum_union hd,hSumL,hSumT,hRoot]

/-- Actual attainable whole-graph defect costs equal the costs from
arbitrary pairs of local orders with their shared vertex merged.
This is the exact optimization bridge, not merely a feasibility lemma. -/
theorem actual_one_sum_defect_iff {S T : Finset V} {r : V} (B : Bool) (c : ℕ)
    (hrS : r ∈ S) (hrT : r ∈ T) (hover : ∀ v ∈ S, v ∈ T → v = r)
    (hE : EdgesWithinPieces G S T) :
    (∃ F : V → ℤ, RankDistinct (S ∪ T) F ∧ rankDefect G B (S ∪ T) F = c) ↔
    (∃ f g : V → ℤ, RankDistinct S f ∧ RankDistinct T g ∧
      oneSumCost G B S T r f g = c) := by
  constructor
  · rintro ⟨F,hF,hc⟩
    refine ⟨F,F,?_,?_,?_⟩
    · intro x hx y hy hxy
      exact hF x (Finset.mem_union.mpr (Or.inl hx)) y
        (Finset.mem_union.mpr (Or.inl hy)) hxy
    · intro x hx y hy hxy
      exact hF x (Finset.mem_union.mpr (Or.inr hx)) y
        (Finset.mem_union.mpr (Or.inr hy)) hxy
    · have h := rankDefect_eq_oneSumCost G B F F F hrS hover
        (orderSignature_restrict_root G F hover)
        (fun v hv hn => orderSignature_restrict_left G F hv (fun ht => hn (hover v hv ht)) hE)
        (fun v hv hn => orderSignature_restrict_right G F hv (fun hs => hn (hover v hs hv)) hE)
      exact h.symm.trans hc
  · rintro ⟨f,g,hf,hg,hc⟩
    obtain ⟨F,hF,hRoot,hL,hT⟩ := actual_one_sum_order G f g hrS hrT hover hf hg hE
    exact ⟨F,hF,(rankDefect_eq_oneSumCost G B f g F hrS hover hRoot hL hT).trans hc⟩

#print axioms rankDefect_eq_oneSumCost
#print axioms actual_one_sum_defect_iff
end ParityBlock
