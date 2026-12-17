import CapBadRank35

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem adj_pair_incident (G : SimpleGraph V) (c a b : V)
    (ha : a∈cutNbrs G c) (hb : b∈cutNbrs G c) (he : G.Adj a b) :
    ({a,b} : Finset V)∈incidentPairImage G c := by
  classical
  have hca := mem_cutNbrs.mp ha
  have hcb := mem_cutNbrs.mp hb
  have hcl : G.IsClique (↑(insert c ({a,b}:Finset V)) : Set V) := by
    intro u hu v hv hne
    change u∈insert c ({a,b}:Finset V) at hu
    change v∈insert c ({a,b}:Finset V) at hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    all_goals subst u; subst v
    all_goals first | exact (hne rfl).elim | exact hca | exact hcb | exact he | exact hca.symm | exact hcb.symm | exact he.symm
  have hnc : c∉({a,b}:Finset V) := by simp [hca.ne,hcb.ne]
  have ht : insert c ({a,b}:Finset V)∈triangleFamily G c := by
    refine mem_triangleFamily.mpr ⟨⟨hcl,?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem hnc]
    simp [he.ne]
  exact mem_image.mpr ⟨_,ht,erase_insert hnc⟩

theorem oneDefect_bad_partner (G : SimpleGraph V) (c w : V)
    (hQ : (capMissingPairs G c).card≤1) (hw : w∈capBadVertices G c) :
    ∃ u∈cutNbrs G c, u≠w ∧ u∉cutNbrs G w ∧
      cutNbrs G c⊆insert w ({u}∪cutNbrs G w) := by
  classical
  obtain ⟨B,hB,hwB⟩ := mem_biUnion.mp hw
  change w∈B at hwB
  have hB0 := mem_powersetCard.mp (mem_sdiff.mp hB).1
  have hB2 : (B.erase w).card=1 := by rw [card_erase_of_mem hwB,hB0.2]
  obtain ⟨u,hu⟩ := card_eq_one.mp hB2
  have hU := mem_erase.mp (hu.symm ▸ mem_singleton_self u)
  have he : B={w,u} := by rw [←insert_erase hwB,hu]
  have hBOnly : capMissingPairs G c={B} := by
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hB)
      (by simpa only [card_singleton] using hQ)).symm
  have hwc := hB0.1 hwB
  have huc := hB0.1 hU.2
  have hun : u∉cutNbrs G w := by
    intro h
    exact (mem_sdiff.mp hB).2 (he.symm ▸ adj_pair_incident G c w u hwc huc (mem_cutNbrs.mp h))
  refine ⟨u,huc,hU.1,hun,?_⟩
  intro v hv
  by_cases hvw : v=w
  · exact mem_insert.mpr (Or.inl hvw)
  · by_cases hvu : v=u
    · exact mem_insert_of_mem (mem_union_left _ (mem_singleton.mpr hvu))
    · apply mem_insert_of_mem
      apply mem_union_right
      apply mem_cutNbrs.mpr
      by_contra hno
      have h := pair_mem_capMissingPairs G c hwc hv (Ne.symm hvw) hno
      rw [hBOnly] at h
      have h' := mem_singleton.mp h
      have hvtmp : v∈({w,v}:Finset V) := mem_insert_of_mem (mem_singleton_self _)
      have hvB : v∈B := h' ▸ hvtmp
      rw [he] at hvB
      have hh : v=w ∨ v=u := by simpa only [mem_insert,mem_singleton] using hvB
      exact hh.elim hvw hvu

#print axioms oneDefect_bad_partner
end Wowii384b.Kernel

