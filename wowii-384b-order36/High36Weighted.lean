import Near37MixedApply

namespace Wowii384b.Kernel
open Finset Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weighted_high_omission (G : SimpleGraph V) (P C : Finset V) (d X : V → ℕ)
    (k b : ℕ) (hPC : Disjoint P C)
    (hD : ∀ v ∈ P, 1 ≤ d v ∧ d v ≤ P.card-1 ∧ d v ≤ (cutNbrs G v).card)
    (hGain : ∀ v ∈ P, X v ≤ oneFixedNumerator P.card (d v) k - nominalNumerator P.card (d v) k)
    (hX : ∀ v ∈ P, 0 < X v → ∃ a ∈ cutNbrs G v, a ∉ P)
    (hN : ∀ v ∈ C, cutNbrs G v ⊆ P)
    (hLink : ∀ w c, c ∈ C → c ∈ cutNbrs G w → cutNbrs G c ⊆ insert w (cutNbrs G w))
    (hScore : P.card.choose k*b <
       ((∑ v ∈ P, nominalNumerator P.card (d v) k) +
        ∑ v ∈ C, alwaysCenterNumerator P.card (cutNbrs G v).card k) + ∑ v ∈ P,X v) :
    ∃ T : Finset V, CanOmit G T ∧ b < T.card := by
  classical
  let N := cutNbrs G
  let H (v : V) := nominalNumerator P.card (d v) k
  let A (v : V) := oneFixedNumerator P.card (d v) k
  let B (v : V) := if v∈P then H v+X v else alwaysCenterNumerator P.card (N v).card k
  have hTransfer v : ((P.powersetCard k).filter (fun K => v ∈ omitMarked N K)).card ≤
      ((P.powersetCard k).filter (fun K => v ∈ alwaysOmit N ∅ C K)).card := by
    apply omission_incidence_mono _ _ _ (fun K hK => ?_) v
    intro _ hv
    apply augmentOmit_subset_alwaysOmit N ∅ C K
      (Finset.disjoint_left.mpr fun _ hk hc => (Finset.disjoint_left.mp hPC) ((mem_powersetCard.mp hK).1 hk) hc)
      hLink (by simp)
    exact mem_union_left _ hv
  have hMargP (v : V) (hv : v∈P) :
      H v+X v ≤ ((P.powersetCard k).filter (fun K => v ∈ alwaysOmit N ∅ C K)).card := by
    have hD' := hD v hv
    have hSelf : v∉N v := fun h => G.irrefl (mem_cutNbrs.mp h)
    have hBase : H v ≤ ((P.powersetCard k).filter (fun K => v ∈ omitMarked N K)).card :=
      actual_degree_baseline P N v (d v) k hv hSelf hD'.2.2 hD'.2.1
    apply le_trans ?_ (hTransfer v)
    by_cases hx : 0 < X v
    · obtain ⟨a,ha,hap⟩ := hX v hv hx
      have hd := hGain v hv
      change X v ≤ A v-H v at hd
      have hB : H v+X v ≤ A v := by omega
      have hCap : d v ≤ P.card := by omega
      exact hB.trans (actual_degree_one_fixed P N v a (d v) k hv hSelf ha hap hD'.1 hD'.2.2 hCap)
    · have h0 : X v=0 := by omega
      simpa only [h0,Nat.add_zero] using hBase
  apply mixed_always_apply_marginals G P C ∅ k b B (by simp)
  · intro v hv
    rw [union_empty] at hv
    rcases mem_union.mp hv with h | h
    · simpa only [B,if_pos h] using hMargP v h
    · have hp : v∉P := fun he => (Finset.disjoint_left.mp hPC) he h
      simpa only [B,if_neg hp] using alwaysCenter_lower P ∅ C N v k h (hN v h) hPC
  · rw [union_empty,sum_union hPC]
    have hP : ∑ v ∈ P,B v = (∑ v ∈ P,H v)+∑ v ∈ P,X v := by
      rw [show (∑ v ∈ P,B v) = ∑ v ∈ P,(H v+X v) from sum_congr rfl (fun _ h => if_pos h),
        sum_add_distrib]
    have hC : ∑ v ∈ C,B v = ∑ v ∈ C,alwaysCenterNumerator P.card (N v).card k :=
      sum_congr rfl (fun _ h => if_neg (fun he => (Finset.disjoint_left.mp hPC) he h))
    rw [hP,hC]
    change P.card.choose k*b < ((∑ v ∈ P,H v)+∑ v ∈ P,X v)+∑ v ∈ C,alwaysCenterNumerator P.card (N v).card k
    change P.card.choose k*b < ((∑ v ∈ P,H v)+∑ v ∈ C,alwaysCenterNumerator P.card (N v).card k)+∑ v ∈ P,X v at hScore
    rw [add_right_comm]
    exact hScore

#print axioms weighted_high_omission
end Wowii384b.Kernel
