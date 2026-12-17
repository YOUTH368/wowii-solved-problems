import Order35Final

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A canonical high vertex lying on just one triangle has two triangle
neighbors and the unique leaf neighbor, hence degree exactly three. -/
theorem canonical_high_count_one_degree (G : SimpleGraph V) (hshape : CanonicalShape G)
    {v : V} (hv : v∈highVertices G) (hOne : triangleCount G v=1) :
    (cutNbrs G v).card=3 := by
  classical
  have hC : (triangleFamily G v).card=1 := (triangleFamily_card G v).trans hOne
  obtain ⟨T,hT⟩ := card_eq_one.mp hC
  have hTmem : T∈triangleFamily G v := hT.symm ▸ mem_singleton_self _
  have hIn : v∈T := (mem_triangleFamily.mp hTmem).2
  have hTc := (mem_triangleFamily.mp hTmem).1.card_eq
  have hF {w : V} (hw : (triangleKernel G).Adj v w) : w∈T.erase v := by
    obtain ⟨U,hU,hvU,hwU⟩ := hw.2
    have hu : U∈triangleFamily G v := mem_triangleFamily.mpr ⟨hU,hvU⟩
    have he := mem_singleton.mp (hT ▸ hu)
    exact mem_erase.mpr ⟨hw.1.ne.symm,he ▸ hwU⟩
  have hD : 3≤(cutNbrs G v).card := mem_highVertices.mp hv
  rcases hshape with ⟨he,_⟩ | ⟨z,w,hz,_,_,he,_,_⟩
  · have hSub : cutNbrs G v⊆T.erase v := by
      intro u hu
      have h := mem_cutNbrs.mp hu
      rw [←he] at hF
      exact hF h
    have hc := card_le_card hSub
    rw [card_erase_of_mem hIn,hTc] at hc
    omega
  · have hvz : v≠z := fun h => by
      have he : triangleCount G v=0 := h.symm ▸ hz
      omega
    have hSub : cutNbrs G v⊆insert z (T.erase v) := by
      intro u hu
      have h := mem_cutNbrs.mp hu
      rw [he,SimpleGraph.sup_adj] at h
      rcases h with hK | hl
      · exact mem_insert_of_mem (hF hK)
      · rw [SimpleGraph.edge_adj] at hl
        rcases hl.1 with ⟨hvz',_⟩ | ⟨_,huz⟩
        · exact (hvz hvz').elim
        · exact mem_insert.mpr (Or.inl huz)
    have hU := (card_le_card hSub).trans (card_insert_le _ _)
    rw [card_erase_of_mem hIn,hTc] at hU
    omega

#print axioms canonical_high_count_one_degree
end Wowii384b.Kernel
