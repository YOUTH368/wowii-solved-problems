import ConditionalCapSecond35

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem conditional_cap_exact_blocker (P C L U : Finset V) (N : V → Finset V)
    (w c f : V) (k d : ℕ) (hw : w∈P) (hc : c∈C) (hPC : Disjoint P C)
    (hcN : c∈N w) (hLink : N c⊆insert w ({f}∪N w))
    (hfP : f∈P) (hfw : f≠w) (hfN : f∉N w) (hwN : w∉N w)
    (hCover : N w⊆P∪insert c U) (hU : U⊆N w) (hcU : c∉U)
    (hSafe : ∀ a∈U, ∀ K⊆P, w∈K → (N w\(K∪C)).card≤1 → capSafe N C (K∪C) a)
    (hCard : d≤((N w).erase c).card) (hd : 1≤d) :
    (if U.card=0 then nominalNumerator P.card d k+conditionalCapBonus P.card d 1 k
      else if U.card=1 then oneFixedNumerator P.card d k+conditionalCapSecondBonus P.card d 1 k
      else 0)≤((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
  classical
  split
  · rename_i h0
    have hU0 := card_eq_zero.mp h0
    have hR : N w\C⊆P := by
      intro v hv
      rcases mem_union.mp (hCover (mem_sdiff.mp hv).1) with hp | h
      · exact hp
      · have he : v=c := by simpa only [hU0,insert_empty_eq,mem_singleton] using h
        exact ((mem_sdiff.mp hv).2 (he ▸ hc)).elim
    have hRC : (N w).erase c⊆N w\C := by
      intro v hv
      have h := mem_erase.mp hv
      have hvP : v∈P := by
        rcases mem_union.mp (hCover h.2) with hp | hp
        · exact hp
        · simp [hU0,h.1] at hp
      exact mem_sdiff.mpr ⟨h.2,fun hh => Finset.disjoint_left.mp hPC hvP hh⟩
    obtain ⟨Q,hQ,hQcard⟩ := exists_subset_card_eq (hCard.trans (card_le_card hRC))
    have hn : Q⊆N w := hQ.trans sdiff_subset
    have hDis : Disjoint ({f}:Finset V) Q := Finset.disjoint_left.mpr (by
      intro v hv hvQ
      rw [mem_singleton.mp hv] at hvQ
      exact hfN (hn hvQ))
    have h := conditional_cap_marginal P C L {f} Q N w c k hw hc hPC hcN hLink
      (singleton_subset_iff.mpr hfP) (hQ.trans hR) (fun h => hwN (hn h))
      (by simpa only [mem_singleton] using hfw.symm)
      hDis (fun K _ => card_le_card (sdiff_subset_sdiff_left K hQ))
    simpa only [hQcard,card_singleton] using h
  · split
    · rename_i h1
      obtain ⟨a,ha⟩ := card_eq_one.mp h1
      have haU : a∈U := ha.symm ▸ mem_singleton_self _
      have hac : a≠c := fun he => hcU (he ▸ haU)
      have hR : ((N w).erase a)\C⊆P := by
        intro v hv
        have h := mem_erase.mp (mem_sdiff.mp hv).1
        rcases mem_union.mp (hCover h.2) with hp | hp
        · exact hp
        · rcases mem_insert.mp hp with he | hu
          · exact ((mem_sdiff.mp hv).2 (he ▸ hc)).elim
          · exact (h.1 (mem_singleton.mp (ha ▸ hu))).elim
      have hRC : ((N w).erase c).erase a⊆((N w).erase a)\C := by
        intro v hv
        obtain ⟨hna,h⟩ := mem_erase.mp hv
        obtain ⟨hnc,hn⟩ := mem_erase.mp h
        have hvP : v∈P := by
          rcases mem_union.mp (hCover hn) with hp | hp
          · exact hp
          · simp [ha,hna,hnc] at hp
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hna,hn⟩,fun hh => Finset.disjoint_left.mp hPC hvP hh⟩
      have haR : a∈(N w).erase c := mem_erase.mpr ⟨hac,hU haU⟩
      have hSz : d-1≤(((N w).erase c).erase a).card := by
        rw [card_erase_of_mem haR]
        omega
      obtain ⟨Q,hQ,hQcard⟩ := exists_subset_card_eq (hSz.trans (card_le_card hRC))
      have hn : Q⊆N w := (hQ.trans sdiff_subset).trans (erase_subset _ _)
      have hDis : Disjoint ({f}:Finset V) Q := Finset.disjoint_left.mpr (by
        intro v hv hvQ
        rw [mem_singleton.mp hv] at hvQ
        exact hfN (hn hvQ))
      have h := conditional_cap_second_marginal P C L {f} Q N w c a k hw hc hPC hcN
        (hU haU) hac hLink (hSafe a haU) (singleton_subset_iff.mpr hfP) (hQ.trans hR)
        (fun h => hwN (hn h)) (by simpa only [mem_singleton] using hfw.symm)
        hDis (fun K _ => card_le_card (sdiff_subset_sdiff_left K hQ))
      have hn' : Q.card+1=d := by omega
      simpa only [hn',card_singleton] using h
    · exact Nat.zero_le _

#print axioms conditional_cap_exact_blocker
end Wowii384b.Marking

