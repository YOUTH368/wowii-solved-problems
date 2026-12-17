
import Near37MixedDual

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mixed_always_apply_marginals (G : SimpleGraph V)
    (P C L : Finset V) (k b : ℕ) (w : V → ℕ)
    (hInd : ∀ a ∈ L, ∀ b ∈ L, a ∉ cutNbrs G b)
    (hMarg : ∀ v ∈ P∪C∪L, w v ≤
      ((P.powersetCard k).filter (fun K => v ∈ alwaysOmit (cutNbrs G) L C K)).card)
    (hScore : P.card.choose k*b < ∑ v ∈ P∪C∪L, w v) :
    ∃ T : Finset V, CanOmit G T ∧ b < T.card := by
  let N := cutNbrs G
  have hSub (K : Finset V) (hK : K ∈ P.powersetCard k) :
      alwaysOmit N L C K ⊆ P∪C∪L :=
    withCapOmissions_subset (P∪C) L C (K∪C) N
      (union_subset_union (mem_powersetCard.mp hK).1 Subset.rfl)
  obtain ⟨K,_,h⟩ := exists_omission_gt_of_lower_bounds (P∪C∪L) (P.powersetCard k)
    (alwaysOmit N L C) hSub b w hMarg (by rw [card_powersetCard]; exact hScore)
  refine ⟨alwaysOmit N L C K,?_,h⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound N L C (K∪C)
    (fun _ _ h => mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm) hInd v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.mp ha,mem_cutNbrs.mp hb⟩

omit [Fintype V] in
theorem mixed_always_local_role (P C L : Finset V) (N D : V → Finset V) (v : V)
    (hP : P.card=33) (hp : v ∈ P) (hPC : Disjoint P C)
    (hSub : ∀ w, D w ⊆ N w)
    (hLink : ∀ w c, c ∈ C → c ∈ D w → N c ⊆ insert w (N w))
    (hSelf : v ∉ D v) (i : Fin 35) (s : Fin 3) (b : Bool)
    (hD : roleEffectiveDegree i.val s ≤ (D v).card)
    (cA cB : V) (hab : cA ≠ cB)
    (hcA : s=1 → cA ∈ D v ∧ cA ∉ P)
    (hcB : b=true → cB ∈ D v ∧ cB ∉ P) :
    role37Score i.val s b ≤ ((P.powersetCard 20).filter (fun K => v ∈ alwaysOmit N L C K)).card := by
  classical
  let d := roleEffectiveDegree i.val s
  have hdc := near37_effective_bounds i s
  have hD1 : 1 ≤ d := by change 2≤d ∧ d≤10 at hdc; omega
  have hDcap : d ≤ P.card-1 := by change 2≤d ∧ d≤10 at hdc; omega
  have hTransfer : ((P.powersetCard 20).filter (fun K => v ∈ omitMarked D K)).card ≤
      ((P.powersetCard 20).filter (fun K => v ∈ alwaysOmit N L C K)).card := by
    apply omission_incidence_mono _ _ _ (fun K hK => ?_) v
    exact omitMarked_available_subset_always N D L C K
      (Finset.disjoint_left.mpr fun _ hk hc => (Finset.disjoint_left.mp hPC) ((mem_powersetCard.mp hK).1 hk) hc)
      hSub hLink
  by_cases h1 : s=1
  · by_cases h2 : b=true
    · have hh := actual_degree_two_fixed P D v cA cB 20 hp (hcA h1).1 (hcB h2).1 hab (hcA h1).2 (hcB h2).2
      rw [hP] at hh
      rw [role37Score,if_pos ⟨h1,h2⟩]
      exact hh.trans hTransfer
    · have hh := actual_degree_one_fixed P D v cA d 20 hp hSelf (hcA h1).1 (hcA h1).2 hD1 hD (by omega)
      rw [hP] at hh
      rw [role37Score,if_neg (fun h => h2 h.2),if_pos (Or.inl h1)]
      exact hh.trans hTransfer
  · by_cases h2 : b=true
    · have hh := actual_degree_one_fixed P D v cB d 20 hp hSelf (hcB h2).1 (hcB h2).2 hD1 hD (by omega)
      rw [hP] at hh
      rw [role37Score,if_neg (fun h => h1 h.1),if_pos (Or.inr h2)]
      exact hh.trans hTransfer
    · have hh := actual_degree_baseline P D v d 20 hp hSelf hD hDcap
      rw [hP] at hh
      rw [role37Score,if_neg (fun h => h1 h.1),if_neg (fun h => h.elim h1 h2)]
      exact hh.trans hTransfer

#print axioms mixed_always_apply_marginals
#print axioms mixed_always_local_role
end Wowii384b.Kernel
