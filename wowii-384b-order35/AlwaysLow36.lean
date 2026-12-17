import Single37Local

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem alwaysLow_marginal (P C L : Finset V) (N : V → Finset V)
    (k bound : ℕ) (w : V) (hwL : w∈L) (hwP : w∉P)
    (hNC : Disjoint (N w) C) (hN2 : 2≤(N w).card) (hN : (P∩N w).card≤bound) :
    (P.card-bound).choose k ≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
  classical
  have h := low_nominal_lower P L N w k bound hwL hN2 hN
  apply h.trans
  apply card_le_card
  intro K hK
  obtain ⟨hK,hwO⟩ := mem_filter.mp hK
  have hNot : w∉K := fun h => hwP ((mem_powersetCard.mp hK).1 h)
  have hwLow : w∈omitLow N L K :=
    (mem_union.mp hwO).resolve_left (fun hw => hNot (omitMarked_subset _ _ hw))
  obtain ⟨hwL,hd,hD2⟩ := mem_filter.mp hwLow
  have hwLow' : w∈omitLow N L (K∪C) :=
    mem_filter.mpr ⟨hwL,Finset.disjoint_union_right.mpr ⟨hd,hNC⟩,hD2⟩
  exact mem_filter.mpr ⟨hK,augment_subset_withCapOmissions N L C (K∪C) (mem_union_right _ hwLow')⟩

theorem alwaysLow_sum_formula (P L1 L2 : Finset V) (k : ℕ)
    (score : V → ℕ) (h12 : Disjoint L1 L2)
    (h1 : ∀ v∈L1, score v=(P.card-2).choose k)
    (h2 : ∀ v∈L2, score v=(P.card-1).choose k) :
    (∑ w∈L1∪L2,score w)=L1.card*(P.card-2).choose k+L2.card*(P.card-1).choose k := by
  rw [sum_union h12,sum_congr rfl h1,sum_congr rfl h2]
  simp

#print axioms alwaysLow_marginal
end Wowii384b.Marking
