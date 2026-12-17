import Pos32Close

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem all_positive_high32_omission (G : SimpleGraph V)
    (hn : 32<Fintype.card V) (hPos : ∀ w, 0<triangleCount G w) (ht : (countSet G).card=33) (hh : (highVertices G).card=32) :
    ∃ T : Finset V, CanOmit G T ∧ 17≤T.card := by
  classical
  let H := highVertices G
  let I := H.image (triangleCount G)
  have hSub : countSet G ⊆ insert 1 I := by
    intro a ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    by_cases hH : w∈H
    · exact mem_insert_of_mem (mem_image.mpr ⟨w,hH,rfl⟩)
    · exact mem_insert.mpr (Or.inl (positive_nonhigh_count_one G w (hPos w) hH))
  have hB := card_le_card hSub
  have hIupper : I.card≤32 := card_image_le.trans_eq hh
  rw [ht] at hB
  have h1 : 1∉I := by
    intro h
    rw [insert_eq_of_mem h] at hB
    omega
  have hIE : I.card=H.card := by
    rw [card_insert_of_notMem h1] at hB
    rw [show H.card=32 from hh]
    omega
  have hLarge (w : V) (hw : w∈H) : 2≤triangleCount G w := by
    have hnon : triangleCount G w≠1 := fun h => h1 (mem_image.mpr ⟨w,hw,h⟩)
    have hp := hPos w
    omega
  obtain ⟨r⟩ := exists_pos32_data G hh hLarge (injOn_of_card_image_eq hIE)
  obtain ⟨x,hx⟩ : ∃ x : V, x∉H := by
    by_contra h
    have hU : (Finset.univ : Finset V)⊆H := fun v _ => Classical.byContradiction (fun hv => h ⟨v,hv⟩)
    have hc := card_le_card hU
    rw [card_univ,show H.card=32 from hh] at hc
    omega
  have hx2 : (cutNbrs G x).card=2 := by
    have hp := pos_triangle_degree_ge_two G x (hPos x)
    have h' : ¬3≤(cutNbrs G x).card := fun h => hx (mem_highVertices.mpr h)
    omega
  exact r.omission hh x hx hx2

#print axioms all_positive_high32_omission
end Wowii384b.Kernel

