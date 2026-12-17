import LowNeighborRank35

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem incidentPairs_through_neighbor_card (G : SimpleGraph V) (v z : V)
    (h : z∈cutNbrs G v) :
    ((incidentPairImage G v).filter (fun A => z∈A)).card≤(cutNbrs G z).card-1 := by
  classical
  have hvz := mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm
  have hR : ((incidentPairImage G v).filter (fun A => z∈A)).card≤
      (((cutNbrs G z).erase v).powersetCard 1).card := by
    apply card_le_card_of_injOn (fun A => A.erase z)
    · intro A hA
      obtain ⟨hI,hzA⟩ := mem_filter.mp hA
      have hAc := (mem_powersetCard.mp (incidentPairImage_sub G v hI)).2
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hzA,hAc]⟩
      intro w hw
      obtain ⟨T,hT,he⟩ := mem_image.mp hI
      have hTCl := (mem_triangleFamily.mp hT).1.isClique
      have hwA := (mem_erase.mp hw).2
      have hwt := mem_erase.mp (he.symm ▸ hwA)
      have hzt := mem_erase.mp (he.symm ▸ hzA)
      exact mem_erase.mpr ⟨hwt.1,mem_cutNbrs.mpr
        (hTCl hzt.2 hwt.2 (Ne.symm (mem_erase.mp hw).1))⟩
    · intro A hA B hB he
      calc
        A = insert z (A.erase z) := (insert_erase (mem_filter.mp hA).2).symm
        _ = insert z (B.erase z) := congrArg (insert z) he
        _ = B := insert_erase (mem_filter.mp hB).2
  simpa only [card_powersetCard,card_erase_of_mem hvz,Nat.choose_one_right] using hR

/-- Simultaneous low-neighbor degree constraint for genuine stable supports.
A zero leaf contributes no incident triangle; any two-valent support
contributes at most one, and each is removed from the ordinary-pair pool. -/
theorem triangle_count_le_of_low_neighbors (G : SimpleGraph V) (v : V) (L : Finset V)
    (hL : L⊆cutNbrs G v) :
    triangleCount G v≤((cutNbrs G v).card-L.card).choose 2+∑ z∈L,((cutNbrs G z).card-1) := by
  classical
  let I := incidentPairImage G v
  let Q := I.filter (fun A => Disjoint A L)
  let R := I.filter (fun A => ¬ Disjoint A L)
  have hQ : Q⊆((cutNbrs G v)\L).powersetCard 2 := by
    intro A hA
    obtain ⟨hI,hD⟩ := mem_filter.mp hA
    have h := mem_powersetCard.mp (incidentPairImage_sub G v hI)
    exact mem_powersetCard.mpr ⟨fun w hw=>mem_sdiff.mpr
      ⟨h.1 hw,fun hLw=>Finset.disjoint_left.mp hD hw hLw⟩,h.2⟩
  have hR : R⊆L.biUnion (fun z=>I.filter (fun A=>z∈A)) := by
    intro A hA
    obtain ⟨hI,hD⟩ := mem_filter.mp hA
    have h : ∃ z, z∈A ∧ z∈L := by
      by_contra hn
      exact hD (Finset.disjoint_left.mpr (fun z hz hz' => hn ⟨z,hz,hz'⟩))
    obtain ⟨z,hzA,hzL⟩ := h
    exact mem_biUnion.mpr ⟨z,hzL,mem_filter.mpr ⟨hI,hzA⟩⟩
  have hRs : R.card≤∑ z∈L,((cutNbrs G z).card-1) := by
    exact (card_le_card hR).trans (card_biUnion_le.trans
      (sum_le_sum (fun z hz=>incidentPairs_through_neighbor_card G v z (hL hz))))
  have hQs := card_le_card hQ
  rw [card_powersetCard,card_sdiff_of_subset hL] at hQs
  have hC := card_filter_add_card_filter_not (s:=I) (p:=fun A => Disjoint A L)
  change Q.card+R.card=I.card at hC
  have hInt : I.card=triangleCount G v := incidentPairImage_card G v
  omega

#print axioms triangle_count_le_of_low_neighbors
end Wowii384b.Kernel

