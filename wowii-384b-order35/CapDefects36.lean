import Near37Structural

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def capMissingPairs (G : SimpleGraph V) (c : V) : Finset (Finset V) :=
  (cutNbrs G c).powersetCard 2\incidentPairImage G c

noncomputable def capBadVertices (G : SimpleGraph V) (c : V) : Finset V :=
  (capMissingPairs G c).biUnion id

theorem capMissingPairs_card (G : SimpleGraph V) (c : V) :
    (capMissingPairs G c).card=(cutNbrs G c).card.choose 2-triangleCount G c := by
  rw [capMissingPairs,card_sdiff_of_subset (incidentPairImage_sub G c),card_powersetCard,incidentPairImage_card]

theorem capBadVertices_card_le (G : SimpleGraph V) (c : V) :
    (capBadVertices G c).card≤2*(capMissingPairs G c).card := by
  classical
  unfold capBadVertices
  refine card_biUnion_le.trans ?_
  have h : ∑ A ∈ capMissingPairs G c,A.card = ∑ _A ∈ capMissingPairs G c,(2 : ℕ) := by
    apply sum_congr rfl
    intro A hA
    exact (mem_powersetCard.mp (mem_sdiff.mp hA).1).2
  change (∑ A ∈ capMissingPairs G c,A.card)≤_
  rw [h]
  simp [Nat.mul_comm]

theorem capBadVertices_subset (G : SimpleGraph V) (c : V) :
    capBadVertices G c⊆cutNbrs G c := by
  intro w hw
  obtain ⟨A,hA,hwA⟩ := mem_biUnion.mp hw
  exact (mem_powersetCard.mp (mem_sdiff.mp hA).1).1 hwA

theorem pair_mem_capMissingPairs (G : SimpleGraph V) (c : V) {w z : V}
    (hw : w∈cutNbrs G c) (hz : z∈cutNbrs G c) (hne : w≠z) (hNo : ¬G.Adj w z) :
    ({w,z} : Finset V)∈capMissingPairs G c := by
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hw (singleton_subset_iff.mpr hz),?_⟩,
    nonadj_pair_not_incidentImage G c w z hNo hne⟩
  simp [hne]

theorem capGoodNeighbors_link (G : SimpleGraph V) (c w : V)
    (hw : w∈cutNbrs G c) (hg : w∉capBadVertices G c) :
    cutNbrs G c⊆insert w (cutNbrs G w) := by
  intro z hz
  by_cases he : z=w
  · exact mem_insert.mpr (Or.inl he)
  · apply mem_insert_of_mem
    apply mem_cutNbrs.mpr
    by_contra hn
    exact hg (mem_biUnion.mpr ⟨{w,z},pair_mem_capMissingPairs G c hw hz (Ne.symm he) hn,mem_insert_self _ _⟩)

theorem capNeighbor_degree (G : SimpleGraph V) (c w : V) (hw : w∈cutNbrs G c) :
    (cutNbrs G c).card-(capMissingPairs G c).card≤(cutNbrs G w).card := by
  classical
  let N := cutNbrs G c
  let A := (N.erase w).filter (fun z => ¬G.Adj w z)
  have hAc : A.card≤(capMissingPairs G c).card := by
    apply card_le_card_of_injOn (fun z => ({w,z} : Finset V))
    · intro z hz
      have hz' := mem_filter.mp hz
      have hv := mem_erase.mp hz'.1
      exact pair_mem_capMissingPairs G c hw hv.2 hv.1.symm hz'.2
    · intro z hz x hx he
      have hne := (mem_erase.mp (mem_filter.mp hz).1).1
      change ({w,z} : Finset V)={w,x} at he
      have hz' : z∈({w,z}:Finset V) := mem_insert_of_mem (mem_singleton_self z)
      exact mem_singleton.mp ((mem_insert.mp (he ▸ hz')).resolve_left hne)
  have hSub : insert c ((N.erase w)\A)⊆cutNbrs G w := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
    · exact mem_cutNbrs.mpr (Classical.byContradiction (fun h => (mem_sdiff.mp hz).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)))
  have hc : c∉(N.erase w)\A := fun h => G.irrefl (mem_cutNbrs.mp (mem_erase.mp (mem_sdiff.mp h).1).2)
  have hn : A⊆N.erase w := filter_subset _ _
  have hle := card_le_card hSub
  rw [card_insert_of_notMem hc,card_sdiff_of_subset hn,card_erase_of_mem hw] at hle
  change N.card-1-A.card+1≤(cutNbrs G w).card at hle
  change N.card-(capMissingPairs G c).card≤_
  omega

theorem capGoodNeighbor_degree (G : SimpleGraph V) (c w : V)
    (hw : w∈cutNbrs G c) (hg : w∉capBadVertices G c) :
    (cutNbrs G c).card≤(cutNbrs G w).card := by
  classical
  have hc : c∉(cutNbrs G c).erase w := fun h => G.irrefl (mem_cutNbrs.mp (mem_erase.mp h).2)
  have hSub : insert c ((cutNbrs G c).erase w)⊆cutNbrs G w := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
    · exact (mem_insert.mp (capGoodNeighbors_link G c w hw hg (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
  have hle := card_le_card hSub
  rw [card_insert_of_notMem hc,card_erase_of_mem hw] at hle
  omega

#print axioms capBadVertices_card_le
#print axioms capNeighbor_degree
#print axioms capGoodNeighbor_degree
end Wowii384b.Kernel
