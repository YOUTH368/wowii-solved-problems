import Rank30SaturatedImpossible34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem near_rank25_h32_degree8_extra (G : SimpleGraph V)
    (e : Fin 32 ≃ (highVertices G:Set V)) (i j : Fin 32) (hi : i.val=25) (hj : j.val=31)
    (hr : 27≤triangleCount G (e i).val) (hd : (cutNbrs G (e i).val).card=8)
    (hOrder : ∀ a b : Fin 32, a<b → b.val<31 → triangleCount G (e a).val<triangleCount G (e b).val) :
    (e j).val∈cutNbrs G (e i).val\capBadVertices G (e i).val ∧ 8≤(cutNbrs G (e j).val).card := by
  classical
  let c := (e i).val
  let A := cutNbrs G c\capBadVertices G c
  have hq : (capMissingPairs G c).card≤1 := by
    rw [capMissingPairs_card]
    change 27≤triangleCount G c at hr
    rw [show (cutNbrs G c).card=8 from hd]
    change 28-triangleCount G c≤1
    omega
  have hB := capBadVertices_card_le G c
  have hA6 : 6≤A.card := by
    change 6≤(cutNbrs G c\capBadVertices G c).card
    rw [card_sdiff_of_subset (capBadVertices_subset G c),hd]
    omega
  have hH : cutNbrs G c⊆highVertices G := ranked_actual_cap_high G c (by rw [hd]; omega)
  let f (w : V) : Fin 32 := if hw : w∈highVertices G then e.symm ⟨w,hw⟩ else i
  have hf (w : V) (hw : w∈A) : (e (f w)).val=w := by
    simp only [f,dif_pos (hH (mem_sdiff.mp hw).1),Equiv.apply_symm_apply]
  have hMap : A.image f⊆Ioi i := by
    intro k hk
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    have hh := capGoodNeighbor_count_ge_center G c w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
    rw [mem_Ioi]
    rcases lt_trichotomy i (f w) with h | h | h
    · exact h
    · have he : c=w := by change (e i).val=w; rw [h,hf w hw]
      exact (G.irrefl (mem_cutNbrs.mp (he.symm ▸ (mem_sdiff.mp hw).1))).elim
    · have he := hOrder (f w) i h (by omega)
      rw [hf w hw] at he
      exact (not_lt_of_ge hh he).elim
  have hInj : Set.InjOn f (A:Set V) := by
    intro a ha b hb he
    rw [←hf a ha,←hf b hb,he]
  have hI : (Ioi i).card=6 := by rw [Fin.card_Ioi,hi]
  have hEq := eq_of_subset_of_card_le hMap (by rw [card_image_of_injOn hInj,hI]; exact hA6)
  have hjI : j∈Ioi i := by rw [mem_Ioi,Fin.lt_def,hi,hj]; decide
  obtain ⟨w,hw,he⟩ := mem_image.mp (hEq.symm ▸ hjI)
  have hW : (e j).val=w := by rw [←he,hf w hw]
  refine ⟨hW.symm ▸ hw,?_⟩
  rw [hW,←hd]
  exact capGoodNeighbor_degree G c w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2

#print axioms near_rank25_h32_degree8_extra
end Wowii384b.Kernel

