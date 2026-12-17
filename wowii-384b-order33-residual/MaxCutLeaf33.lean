import MaxCutTriangle33

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem no_failure_even_high_degree_three_at_leaf (G : SimpleGraph V) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1)
    (hSize : m/2+Fintype.card V-(2*m)+1<m)
    (q z : V) (hq : q∈highVertices G) (hz : cutNbrs G z={q})
    (hDeg : ∀ v∈highVertices G,v≠q → 4≤(cutNbrs G v).card) : ¬ Fails G := by
  apply no_failure_even_high_cross_three G m hH hT hSize
  intro c hMax hF v hv
  have hC (w : V) (hw : w∈highVertices G) (hn : w≠q) : 3≤(crossNbrs G c w).card := by
    have hStrict := maximal_cut_strict_high G c hMax m hH hT hF w hw
    have h4 := hDeg w hw hn
    omega
  by_cases he : v=q
  · subst v
    have hzLow : z∉highVertices G := by
      rw [mem_highVertices,hz,card_singleton]
      decide
    have hqN : q∈cutNbrs G z := by simp [hz]
    have hzN : z∈cutNbrs G q := mem_cutNbrs.mpr (mem_cutNbrs.mp hqN).symm
    have hzCross : c z≠c q := by
      have hSt := maximal_cut_stable G c hMax z
      rw [hz,card_singleton] at hSt
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<(crossNbrs G c z).card by omega)
      have hA := mem_crossNbrs.mp hx
      have hqE : x=q := by
        have := mem_cutNbrs.mpr hA.1
        rwa [hz,mem_singleton] at this
      exact hqE ▸ hA.2
    have hOpp (w : V) (hw : w∈highSide G c (!c q)) : 3≤(crossNbrs G c w).card := by
      apply hC w (highSide_mem.mp hw).1
      intro he
      subst w
      have hq' := (highSide_mem.mp hw).2
      exact (show ∀ b : Bool, b≠!b by decide) (c q) hq'
    have hb := highOutsideNbr_card_le_one G c hMax m hH hT hF (c q) hOpp q
      (highSide_mem.mpr ⟨hq,rfl⟩)
    have hzD : z∈cutNbrs G q\highSide G c (!c q) :=
      mem_sdiff.mpr ⟨hzN,fun h=>hzLow (highSide_mem.mp h).1⟩
    have hS : cutNbrs G q⊆crossNbrs G c q := by
      intro x hx
      refine mem_crossNbrs.mpr ⟨mem_cutNbrs.mp hx,fun hn=>?_⟩
      have hxD : x∈cutNbrs G q\highSide G c (!c q) := by
        refine mem_sdiff.mpr ⟨hx,fun hh=>?_⟩
        have hq' := hn.trans (highSide_mem.mp hh).2
        exact (show ∀ b : Bool, b≠!b by decide) (c q) hq'
      have he := card_le_one.mp hb x hxD z hzD
      exact hzCross (he ▸ hn.symm)
    exact (mem_highVertices.mp hq).trans (card_le_card hS)
  · exact hC v hv he

#print axioms no_failure_even_high_degree_three_at_leaf
end Wowii384b.Kernel

