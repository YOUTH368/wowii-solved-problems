import Near33Numeric

namespace Wowii384b.Marking
open Finset

theorem alwaysMask33_eq (m : Caps39) : alwaysMask 33 m=m := by
  funext j
  have h : ∀ j : Fin 6, caps39Rank j<31 := by decide +kernel
  simp [alwaysMask,h j]

set_option maxRecDepth 18000 in
theorem near33Rank_base :
    ∀ (u : Bool) (j : Fin 7), caps39Degree (nearCapMask u) (near33Rank j)=j.val+3 := by
  decide +kernel

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

def near33One (extra : Bool) : Fin (near33H extra) := ⟨1,by cases extra <;> decide⟩

structure Near33Profile (G : SimpleGraph V) (extra : Bool) where
  e : Fin (near33H extra) ≃ (highVertices G : Set V)
  upper : Bool
  near : NearMask
  degree : ∀ i : Fin (near33H extra), near33DNom upper near i.val ≤ (cutNbrs G (e i).val).card
  cap : upper=false → (cutNbrs G (e (near33One extra)).val).card=3 ∧
    G.IsClique (↑(insert (e (near33One extra)).val (cutNbrs G (e (near33One extra)).val)) : Set V)
  nearCenters : ∀ j : Fin 7, near j=false →
    ∃ i : Fin (near33H extra), i.val=near33Rank j ∧ (cutNbrs G (e i).val).card=j.val+3 ∧
      (cutNbrs G (e i).val).card.choose 2≤triangleCount G (e i).val+(if j=6 then 4 else 1)

theorem exists_near33_profile (G : SimpleGraph V) (r : AlwaysRanked G) (extra : Bool)
    (ht : (countSet G).card=33) (hh : (highVertices G).card=near33H extra)
    (hm : caps39Code (alwaysMask 33 r.mask)=62 ∨ caps39Code (alwaysMask 33 r.mask)=63)
    (hRank : ∀ i : Fin (highVertices G).card, i.val < (countSet G).card-2 →
      i.val+2≤triangleCount G (r.e i).val) :
    Nonempty (Near33Profile G extra) := by
  classical
  let e : Fin (near33H extra) ≃ (highVertices G : Set V) := (finCongr hh.symm).trans r.e
  have hHs : 31≤near33H extra := by cases extra <;> decide
  have hr (i : Fin (near33H extra)) (hi : i.val<31) : i.val+2≤triangleCount G (e i).val := by
    exact hRank ((finCongr hh.symm) i) (by change i.val < (countSet G).card-2; omega)
  let N := cutNbrs G
  have hCode : caps39Code r.mask=62 ∨ caps39Code r.mask=63 := by
    simpa only [alwaysMask33_eq] using hm
  obtain ⟨u,hEq⟩ : ∃ u : Bool, r.mask=nearCapMask u := by
    rcases hCode with h | h
    · exact ⟨false,(nearCapMask_of_code r.mask).1 h⟩
    · exact ⟨true,(nearCapMask_of_code r.mask).2 h⟩
  have hD0 (i : Fin (near33H extra)) :
      (if i.val<31 then caps39Degree (nearCapMask u) i.val else 3)≤(N (e i).val).card := by
    have h := r.degree ((finCongr hh.symm) i)
    change alwaysDegree (countSet G).card r.mask i.val≤(N (e i).val).card at h
    simpa only [ht,hEq,alwaysDegree] using h
  let slot (j : Fin 7) : Fin (near33H extra) := ⟨near33Rank j,(near33_rank_info j).1.trans_le hHs⟩
  let m : NearMask := fun j => decide (j.val+3<(N (e (slot j)).val).card)
  have hS (j : Fin 7) : j.val+3≤(N (e (slot j)).val).card := by
    have h := hD0 (slot j)
    change (if near33Rank j<31 then caps39Degree (nearCapMask u) (near33Rank j) else 3)≤_ at h
    rwa [if_pos (near33_rank_info j).1,near33Rank_base] at h
  refine ⟨⟨e,u,m,?_,?_,?_⟩⟩
  · intro i
    unfold near33DNom
    by_cases hAny : (List.finRange 7).any (fun j => decide (near33Rank j=i.val) && m j)=true
    · rw [if_pos hAny]
      obtain ⟨j,_,hej⟩ := List.any_eq_true.mp hAny
      have hBits : decide (near33Rank j=i.val)=true ∧ m j=true := by
        simpa only [Bool.and_eq_true] using hej
      have hR : near33Rank j=i.val := of_decide_eq_true hBits.1
      have hmJ : j.val+3<(N (e (slot j)).val).card := of_decide_eq_true hBits.2
      have hEqI : slot j=i := Fin.ext hR
      rw [hEqI] at hmJ
      rw [←hR,if_pos (near33_rank_info j).1,near33Rank_base]
      exact hmJ
    · rw [if_neg hAny,Nat.add_zero]
      exact hD0 i
  · intro hu
    have hJ : (0 : Fin 6)∈alwaysIndices (countSet G).card r.mask := by
      rw [ht]
      change (0 : Fin 6)∈caps39Alive (alwaysMask 33 r.mask)
      rw [alwaysMask33_eq,hEq,hu]
      decide
    obtain ⟨i,hi,he⟩ := r.centerIndex 0 hJ
    have hI : i=(finCongr hh.symm) (near33One extra) := by
      apply Fin.ext
      rw [hi]
      rfl
    have h := r.cap 0 hJ
    rw [he,hI] at h
    exact ⟨h.1,h.2.1⟩
  · intro j hj
    have hUp : ¬ j.val+3<(N (e (slot j)).val).card := of_decide_eq_false hj
    have he : (N (e (slot j)).val).card=j.val+3 := by have := hS j; omega
    have h := hr (slot j) (near33_rank_info j).1
    change near33Rank j+2≤triangleCount G (e (slot j)).val at h
    rw [(near33_rank_info j).2.1] at h
    refine ⟨slot j,rfl,he,?_⟩
    rw [he]
    have hAll : ∀ j : Fin 7, (if j=6 then 4 else 1)≤(j.val+3).choose 2 := by decide +kernel
    have hBig := hAll j
    omega

#print axioms exists_near33_profile
end Wowii384b.Kernel
