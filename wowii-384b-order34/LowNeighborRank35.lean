import CapSponsorRank35

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A fixed adjacent low vertex supports only a bounded number of the
triangles counted at a high vertex. This turns real fixed support into
a stronger nominal degree for the same marking witness. -/
theorem triangle_count_le_of_low_neighbor (G : SimpleGraph V) (v z : V)
    (hz : G.Adj v z) :
    triangleCount G v ≤ ((cutNbrs G v).card-1).choose 2+((cutNbrs G z).card-1) := by
  classical
  let I := incidentPairImage G v
  let Q := I.filter (fun A => z∉A)
  let R := I.filter (fun A => z∈A)
  have hzv : z∈cutNbrs G v := mem_cutNbrs.mpr hz
  have hvz : v∈cutNbrs G z := mem_cutNbrs.mpr hz.symm
  have hQ : Q⊆((cutNbrs G v).erase z).powersetCard 2 := by
    intro A hA
    have h := mem_powersetCard.mp (incidentPairImage_sub G v (mem_filter.mp hA).1)
    exact mem_powersetCard.mpr ⟨fun w hw => mem_erase.mpr ⟨fun he => (mem_filter.mp hA).2 (he ▸ hw),h.1 hw⟩,h.2⟩
  have hR : R.card≤(((cutNbrs G z).erase v).powersetCard 1).card := by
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
      exact mem_erase.mpr ⟨hwt.1,mem_cutNbrs.mpr (hTCl hzt.2 hwt.2 (Ne.symm (mem_erase.mp hw).1))⟩
    · intro A hA B hB he
      calc
        A = insert z (A.erase z) := (insert_erase (mem_filter.mp hA).2).symm
        _ = insert z (B.erase z) := congrArg (insert z) he
        _ = B := insert_erase (mem_filter.mp hB).2
  have hC := card_filter_add_card_filter_not (s := I) (p := fun A => z∈A)
  change R.card+Q.card=I.card at hC
  have hInt : I.card=triangleCount G v := incidentPairImage_card G v
  have hQ' := card_le_card hQ
  rw [card_powersetCard,card_erase_of_mem hzv] at hQ'
  rw [card_powersetCard,card_erase_of_mem hvz,Nat.choose_one_right] at hR
  omega

#print axioms triangle_count_le_of_low_neighbor
end Wowii384b.Kernel
