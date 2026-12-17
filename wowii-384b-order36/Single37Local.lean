import Near37Profile

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem alwaysSingleCenter_lower (P L : Finset V) (N : V → Finset V) (c : V) (k : ℕ)
    (hc : c∉N c) (hSize : (N c).card < P.card) :
    alwaysCenterNumerator P.card (N c).card k ≤
      ((P.powersetCard k).filter (fun K => c∈alwaysOmit N L {c} K)).card := by
  classical
  have hDiff : 0 < (P\N c).card := by
    have hd := card_sdiff_add_card_inter P (N c)
    have hi : (P∩N c).card ≤ (N c).card := card_le_card inter_subset_right
    omega
  obtain ⟨w,hw⟩ := card_pos.mp hDiff
  obtain ⟨Q,hQP,_,hcQ,hNet⟩ := exists_nominal_neighbor_slots P (N c) w
    (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 (by omega)
  rw [← hcQ,← alwaysCenterNumerator_card P Q k hQP]
  apply card_le_card
  intro K hK
  obtain ⟨hK,hN⟩ := mem_filter.mp hK
  have hnsize := hN.trans (hNet K (mem_powersetCard.mp hK).1)
  have hEq : N c\(K∪{c}) = N c\K := by
    ext a
    simp only [mem_sdiff,mem_union,mem_singleton,not_or]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun he => hc (he ▸ h.1)⟩⟩
  have hGood : c ∈ omitMarked N (K∪{c}) := by
    exact mem_filter.mpr ⟨mem_union_right _ (mem_singleton_self _), hEq.symm ▸ hnsize⟩
  exact mem_filter.mpr ⟨hK,augment_subset_withCapOmissions N L {c} (K∪{c}) (mem_union_left _ hGood)⟩

theorem one_center_local_roles (P C L : Finset V) (N D : V → Finset V) (w c z : V)
    (k d : ℕ) (good leaf : Bool) (hwP : w∈P) (hPC : Disjoint P C)
    (hSub : ∀ v, D v ⊆ N v)
    (hLink : ∀ w c, c∈C → c∈D w → N c ⊆ insert w (N w))
    (hSelf : w∉D w) (hd : 1≤d) (hD : d≤(D w).card) (hCap : d≤P.card-1)
    (hc : good=true → c∈D w ∧ c∉P)
    (hz : leaf=true → z∈D w ∧ z∉P) (hcz : c≠z) :
    (if good && leaf then guardedChoose (P.card-1) k 1
      else if good || leaf then oneFixedNumerator P.card d k
      else nominalNumerator P.card d k) ≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
  classical
  have hTransfer : ((P.powersetCard k).filter (fun K => w∈omitMarked D K)).card ≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
    apply omission_incidence_mono _ _ _ (fun K hK => ?_) w
    exact omitMarked_available_subset_always N D L C K
      (Finset.disjoint_left.mpr fun _ hk he => (Finset.disjoint_left.mp hPC) ((mem_powersetCard.mp hK).1 hk) he)
      hSub hLink
  apply le_trans ?_ hTransfer
  have hCap' : d ≤ P.card := by omega
  cases good <;> cases leaf
  · exact actual_degree_baseline P D w d k hwP hSelf hD hCap
  · exact actual_degree_one_fixed P D w z d k hwP hSelf (hz rfl).1 (hz rfl).2 hd hD hCap'
  · exact actual_degree_one_fixed P D w c d k hwP hSelf (hc rfl).1 (hc rfl).2 hd hD hCap'
  · exact actual_degree_two_fixed P D w c z k hwP (hc rfl).1 (hz rfl).1 hcz (hc rfl).2 (hz rfl).2

#print axioms alwaysSingleCenter_lower
#print axioms one_center_local_roles
end Wowii384b.Marking
