import Order33Final

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem high_count_one_has_degree_one_leaf (G : SimpleGraph V) (h : CanonicalShape G)
    {v : V} (hv : v ∈ highVertices G) (hcnt : triangleCount G v = 1) :
    ∃ z : V, cutNbrs G z={v} := by
  classical
  have hC : (triangleFamily G v).card = 1 := (triangleFamily_card _ _).trans hcnt
  obtain ⟨T,hT⟩ := Finset.card_eq_one.mp hC
  have hsv : v ∈ T := (mem_triangleFamily.1 (hT.symm ▸ mem_singleton_self T)).2
  have htcard : T.card = 3 :=
    ((mem_triangleFamily.1 (hT.symm ▸ mem_singleton_self T)).1).card_eq
  have hKer {x : V} (e : (triangleKernel G).Adj v x) : x ∈ T.erase v := by
    obtain ⟨A,hA,ha,hx⟩ := e.2
    have hmem : A ∈ triangleFamily G v := mem_triangleFamily.2 ⟨hA,ha⟩
    rw [hT,mem_singleton] at hmem
    exact mem_erase.mpr ⟨e.1.ne.symm,hmem ▸ hx⟩
  have hNoKer : ¬ cutNbrs G v ⊆ T.erase v := by
    intro hsub
    have hle := card_le_card hsub
    rw [card_erase_of_mem hsv,htcard] at hle
    have h3 := mem_highVertices.1 hv
    omega
  rcases h with ⟨he,_⟩ | ⟨z,w,_,_,ezw,he,_,hNbr⟩
  · exfalso
    apply hNoKer
    intro x hx
    apply hKer
    rw [← he]
    exact mem_cutNbrs.1 hx
  · have hzP : z ∉ highVertices G := by
      intro hP
      have hSet : cutNbrs G z = {w} := by
        ext u
        rw [mem_cutNbrs,mem_singleton,hNbr]
      have hzC := mem_highVertices.1 hP
      rw [hSet,card_singleton] at hzC
      omega
    have hzN : z∈cutNbrs G v := by
      by_contra hNo
      apply hNoKer
      intro x hx
      have edge := mem_cutNbrs.1 hx
      rw [he,SimpleGraph.sup_adj] at edge
      rcases edge with hk | hl
      · exact hKer hk
      · exfalso
        rw [SimpleGraph.edge_adj] at hl
        rcases hl.1 with ⟨hvz,_⟩ | ⟨_,hxz⟩
        · exact hzP (hvz ▸ hv)
        · exact hNo (hxz ▸ hx)



    have hvw : v=w := (hNbr v).mp (mem_cutNbrs.mp hzN).symm
    refine ⟨z,?_⟩
    ext u
    rw [mem_cutNbrs,mem_singleton,hNbr,hvw]

theorem nonleaf_supported_degree_three_count_two_or_three (G : SimpleGraph V) (hshape : CanonicalShape G)
    (v : V) (hv : v∈highVertices G) (hD : (cutNbrs G v).card=3)
    (hLeaf : ¬∃ z : V,cutNbrs G z={v}) : triangleCount G v=2 ∨ triangleCount G v=3 := by
  have hP := high_pos_of_canonical G hshape hv
  have hT := triangleCount_le_choose_cutNbrs G v
  rw [hD,show (3:ℕ).choose 2=3 by decide] at hT
  have hN : triangleCount G v≠1 := fun h=>hLeaf (high_count_one_has_degree_one_leaf G hshape hv h)
  omega

#print axioms high_count_one_has_degree_one_leaf
#print axioms nonleaf_supported_degree_three_count_two_or_three
end Wowii384b.Kernel

