import Near33Profile
import CapDefects36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Single33Choice (G : SimpleGraph V) {extra : Bool} (r : Near33Profile G extra) (j : Fin 9) where
  c : V
  high : c∈highVertices G
  index : j≠0 → ∃ i : Fin (near33H extra), i.val=near33PickRank j ∧ c=(r.e i).val
  degree : j≠0 → (cutNbrs G c).card=nearPickD j
  defect : j≠0 → (capMissingPairs G c).card≤near33Defect j

theorem exists_single33_choice (G : SimpleGraph V) {extra : Bool} (r : Near33Profile G extra)
    (j : Fin 9) (hj : nearPickAllowed r.upper r.near j) : Nonempty (Single33Choice G r j) := by
  classical
  rcases hj with h | ⟨he,hu⟩ | ⟨i,hi,hm⟩
  · subst j
    exact ⟨⟨(r.e (near33One extra)).val,(r.e (near33One extra)).prop,
      fun h => (h rfl).elim,fun h => (h rfl).elim,fun h => (h rfl).elim⟩⟩
  · subst j
    let c := (r.e (near33One extra)).val
    have hD : (cutNbrs G c).card=3 := (r.cap hu).1
    have hC := (r.cap hu).2
    refine ⟨⟨c,(r.e (near33One extra)).prop,fun _ => ⟨near33One extra,rfl,rfl⟩,
      fun _ => hD,?_⟩⟩
    intro _
    have hL := clique_triangle_lower G (insert c (cutNbrs G c)) c (mem_insert_self _ _) hC
    rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)),Nat.add_sub_cancel] at hL
    rw [capMissingPairs_card]
    exact (Nat.sub_eq_zero_of_le hL).symm ▸ Nat.zero_le _
  · obtain ⟨slot,hSlot,hD,hN⟩ := r.nearCenters i hm
    let c := (r.e slot).val
    have h0 : j≠0 := fun h => by rw [h] at hi; have : (0:Fin 9).val=0 := rfl; omega
    have h1 : j≠1 := fun h => by rw [h] at hi; have : (1:Fin 9).val=1 := rfl; omega
    have hI : (⟨j.val-2,by have := j.isLt; omega⟩ : Fin 7)=i :=
      Fin.ext (by change j.val-2=i.val; omega)
    have hR : near33PickRank j=near33Rank i := by simp only [near33PickRank,h0,h1,if_false,hI]
    have hJ : j=8 ↔ i=6 := by
      constructor
      · intro he
        apply Fin.ext
        have h := congrArg Fin.val he
        change j.val=8 at h
        change i.val=6
        omega
      · intro he
        apply Fin.ext
        change j.val=8
        rw [he] at hi
        exact hi
    have hF : near33Defect j=(if i=6 then 4 else 1) := by
      unfold near33Defect
      by_cases h : i=6
      · rw [if_pos h,if_pos (hJ.mpr h)]
      · rw [if_neg h,if_neg (fun he => h (hJ.mp he)),if_pos (by omega)]
    have hd : nearPickD j=i.val+3 := by rw [nearPickD,if_neg h0,if_neg h1,hi]
    refine ⟨⟨c,(r.e slot).prop,fun _ => ⟨slot,hSlot.trans hR.symm,rfl⟩,
      fun _ => hD.trans hd.symm,?_⟩⟩
    intro _
    rw [capMissingPairs_card,hF]
    change (cutNbrs G c).card.choose 2≤triangleCount G c+(if i=6 then 4 else 1) at hN
    omega

theorem Single33Choice.nonweak_neighbors_high {G : SimpleGraph V} {extra : Bool}
    {r : Near33Profile G extra} {j : Fin 9} (q : Single33Choice G r j)
    (h0 : j≠0) (hW : nearPickWeak j=false) :
    cutNbrs G q.c⊆highVertices G := by
  intro w hw
  apply mem_highVertices.mpr
  have hGeo := capNeighbor_degree G q.c w hw
  rw [q.degree h0] at hGeo
  have hQ := q.defect h0
  have hAll : ∀ j : Fin 9, j≠0 → nearPickWeak j=false → 3≤nearPickD j-near33Defect j := by
    decide +kernel
  have hh := hAll j h0 hW
  omega


#print axioms exists_single33_choice
end Wowii384b.Kernel
