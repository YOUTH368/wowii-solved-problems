import CapSharpRanks34

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem capGood_neighbors_fit_later (G : SimpleGraph V) {h t : ℕ} (H : Finset V)
    (e : Fin h ≃ (H:Set V)) (i : Fin h) (hi : i.val<t)
    (hOrder : ∀ a b : Fin h, a<b → b.val<t → triangleCount G (e a).val<triangleCount G (e b).val)
    (hH : cutNbrs G (e i).val⊆H) :
    (cutNbrs G (e i).val\capBadVertices G (e i).val).card≤h-1-i.val := by
  classical
  let A := cutNbrs G (e i).val\capBadVertices G (e i).val
  let f (w : V) : Fin h := if hw : w∈H then e.symm ⟨w,hw⟩ else i
  have hf (w : V) (hw : w∈A) : (e (f w)).val=w := by
    simp only [f,dif_pos (hH (mem_sdiff.mp hw).1),Equiv.apply_symm_apply]
  have hMap (w : V) (hw : w∈A) : f w∈Ioi i := by
    have hh := capGoodNeighbor_count_ge_center G (e i).val w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
    rw [mem_Ioi]
    rcases lt_trichotomy i (f w) with h' | h' | h'
    · exact h'
    · have hE : (e i).val=w := by rw [h',hf w hw]
      exact (G.irrefl (mem_cutNbrs.mp (hE.symm ▸ (mem_sdiff.mp hw).1))).elim
    · have ht := hOrder (f w) i h' hi
      rw [hf w hw] at ht
      exact (not_lt_of_ge hh ht).elim
  have hC := card_le_card_of_injOn f (s:=A) (t:=Ioi i) hMap (by
    intro a ha b hb he
    rw [←hf a ha,←hf b hb,he])
  rwa [Fin.card_Ioi] at hC

theorem cap_defect_degree_fits_later (G : SimpleGraph V) {h t : ℕ} (H : Finset V)
    (e : Fin h ≃ (H:Set V)) (i : Fin h) (hi : i.val<t)
    (hOrder : ∀ a b : Fin h, a<b → b.val<t → triangleCount G (e a).val<triangleCount G (e b).val)
    (hH : cutNbrs G (e i).val⊆H) :
    (cutNbrs G (e i).val).card-2*(capMissingPairs G (e i).val).card≤h-1-i.val := by
  have h := capGood_neighbors_fit_later G H e i hi hOrder hH
  rw [card_sdiff_of_subset (capBadVertices_subset G _)] at h
  exact (Nat.sub_le_sub_left (capBadVertices_card_le G _) _).trans h

theorem cap_last_good_extra (G : SimpleGraph V) {h : ℕ} (H : Finset V)
    (e : Fin h ≃ (H:Set V)) (i j : Fin h) (hi : i.val+2=h) (hj : j.val+1=h)
    (hOrder : ∀ a b : Fin h, a<b → b.val ≤ i.val → triangleCount G (e a).val<triangleCount G (e b).val)
    (hH : cutNbrs G (e i).val⊆H)
    (hGood : 2*(capMissingPairs G (e i).val).card<(cutNbrs G (e i).val).card) :
    (e j).val∈cutNbrs G (e i).val\capBadVertices G (e i).val ∧
      (cutNbrs G (e i).val).card≤(cutNbrs G (e j).val).card := by
  classical
  let A := cutNbrs G (e i).val\capBadVertices G (e i).val
  have hh := card_sdiff_of_subset (capBadVertices_subset G (e i).val)
  have hp := capBadVertices_card_le G (e i).val
  have hA : A.Nonempty := card_pos.mp (by
    change 0<(cutNbrs G (e i).val\capBadVertices G (e i).val).card
    rw [hh]
    omega)
  obtain ⟨w,hw⟩ := hA
  let k := e.symm ⟨w,hH (mem_sdiff.mp hw).1⟩
  have he : (e k).val=w := congrArg Subtype.val (e.apply_symm_apply _)
  have hL := capGoodNeighbor_count_ge_center G (e i).val w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
  have hk : i<k := by
    rcases lt_trichotomy i k with h | h | h
    · exact h
    · have hE : (e i).val=w := by rw [h,he]
      exact (G.irrefl (mem_cutNbrs.mp (hE.symm ▸ (mem_sdiff.mp hw).1))).elim
    · have h' := hOrder k i h le_rfl
      rw [he] at h'
      exact (not_lt_of_ge hL h').elim
  have hEq : k=j := Fin.ext (by
    have hk' : i.val<k.val := Fin.lt_def.mp hk
    have := k.isLt
    omega)
  rw [hEq] at he
  refine ⟨he.symm ▸ hw,?_⟩
  rw [he]
  exact capGoodNeighbor_degree G (e i).val w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2

#print axioms cap_defect_degree_fits_later
#print axioms cap_last_good_extra
end Wowii384b.Kernel

