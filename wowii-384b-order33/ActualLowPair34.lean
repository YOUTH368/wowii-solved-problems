import LowNeighborsBudget34

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the triangle-edge kernel, adjacent two-valent vertices have one
and the same genuinely high neighbor. -/
theorem low_pair_exact_high_support (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3<Fintype.card V) (hshape : CanonicalShape G)
    (a b : V) (ha : a∈lowTwo G) (hb : b∈lowTwo G) (hab : G.Adj a b) :
    ∃! c : V, c∈highVertices G ∧ cutNbrs G a={b,c} ∧ cutNbrs G b={a,c} := by
  classical
  have hbN : b∈cutNbrs G a := mem_cutNbrs.mpr hab
  have hC : ((cutNbrs G a).erase b).card=1 := by rw [card_erase_of_mem hbN,mem_lowTwo.mp ha]
  obtain ⟨c,hcN⟩ := card_eq_one.mp hC
  have hhC := mem_erase.mp (hcN.symm ▸ mem_singleton_self c)
  have hca : c≠a := fun he => G.irrefl (mem_cutNbrs.mp (he ▸ hhC.2))
  have hBC : G.Adj b c := adjacent_of_two_neighbors_in_low_triangle G ha
    (lowTwo_pos_of_canonical G hshape ha) hab (mem_cutNbrs.mp hhC.2) (Ne.symm hhC.1)
  have hcn : c∈highVertices G := by
    have hp : 0<triangleCount G c := by
      apply (triangleCount_pos_iff G c).mpr
      refine ⟨{a,b,c},is3Clique_triple_iff.mpr ⟨hab,mem_cutNbrs.mp hhC.2,hBC⟩,?_⟩
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
    have hD := pos_triangle_degree_ge_two G c hp
    apply mem_highVertices.mpr
    by_contra hh
    have hCL : c∈lowTwo G := mem_lowTwo.mpr (by omega)
    have he := lowTwo_at_most_one_low_neighbor G hc hn hshape a ha b hb c hCL hbN hhC.2
    exact hhC.1 he.symm
  have hAN : cutNbrs G a={b,c} := by rw [←insert_erase hbN,hcN]
  have hBN : cutNbrs G b={a,c} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (mem_cutNbrs.mpr hab.symm)
      (singleton_subset_iff.mpr (mem_cutNbrs.mpr hBC)))
    rw [mem_lowTwo.mp hb]
    simp [Ne.symm hca]
  refine ⟨c,⟨hcn,hAN,hBN⟩,?_⟩
  intro d hd
  have hE : ({b,d}:Finset V)={b,c} := hd.2.1.symm.trans hAN
  have hdB : d≠b := by
    intro he
    have hh := mem_highVertices.mp hd.1
    rw [he,mem_lowTwo.mp hb] at hh
    omega
  have hd' : d∈({b,d}:Finset V) := mem_insert_of_mem (mem_singleton_self d)
  exact mem_singleton.mp ((mem_insert.mp (hE ▸ hd')).resolve_left hdB)

#print axioms low_pair_exact_high_support
end Wowii384b.Kernel

