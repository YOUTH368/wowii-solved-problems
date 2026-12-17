import Pos34Geometry

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pos30_slot_lt : ∀ j : Fin 6, high36Slot false j<30 := by decide +kernel

structure Pos30Data (G : SimpleGraph V) where
  e : Fin 30 ≃ (highVertices G : Set V)
  mask : Caps39
  d : ∀ i : Fin 30, high36Degree false mask i.val ≤ (cutNbrs G (e i).val).card
  center : Fin 6 → V
  index : ∀ j, ∃ i : Fin 30, i.val = high36Slot false j ∧ center j = (e i).val
  cap : ∀ j ∈ caps39Alive mask,
    (cutNbrs G (center j)).card = j.val+3 ∧
    G.IsClique (↑(insert (center j) (cutNbrs G (center j))) : Set V) ∧
    cutNbrs G (center j) ⊆ highVertices G

theorem exists_pos30_data (G : SimpleGraph V) (hh : (highVertices G).card=30)
    (hLarge : ∀ w∈highVertices G, 2≤triangleCount G w)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V)) :
    Nonempty (Pos30Data G) := by
  classical
  let N := cutNbrs G
  obtain ⟨e0,hMono⟩ := exists_sorted_high_counts_on G hInj
  let e : Fin 30 ≃ (highVertices G : Set V) := (finCongr hh.symm).trans e0
  have hm : StrictMono (fun i : Fin 30 => triangleCount G (e i).val) :=
    fun a b h => hMono (show (finCongr hh.symm) a < (finCongr hh.symm) b from h)
  have hR (i : Fin 30) : high36Count false i.val ≤ triangleCount G (e i).val := by
    have h := strictMono_fin_lower _ hm 2 (fun i => hLarge _ (e i).prop) i
    simp only [high36Count, Bool.false_eq_true, if_false]
    omega
  let slot (j : Fin 6) : Fin 30 := ⟨high36Slot false j,pos30_slot_lt j⟩
  let c (j : Fin 6) : V := (e (slot j)).val
  let m : Caps39 := fun j => decide (j.val+3 < (N (c j)).card)
  have hD (i : Fin 30) : rankDegree (high36Count false i.val) ≤ (N (e i).val).card :=
    rank_degree_lower _ _ (by have := i.isLt; simp only [high36Count,Bool.false_eq_true,if_false]; omega)
      (mem_highVertices.mp (e i).prop) ((hR i).trans (triangleCount_le_choose_cutNbrs G _))
  have hC (j : Fin 6) (hj : j∈caps39Alive m) :
      (N (c j)).card = j.val+3 ∧ G.IsClique (↑(insert (c j) (N (c j))) : Set V) ∧
        N (c j) ⊆ highVertices G := by
    have hb : m j=false := (mem_filter.mp hj).2
    have hUp : ¬ j.val+3 < (N (c j)).card := of_decide_eq_false hb
    have hLo := hD (slot j)
    change rankDegree (high36Count false (high36Slot false j)) ≤ (N (c j)).card at hLo
    rw [(high36_slot_info false j).2.2] at hLo
    have hEqD : (N (c j)).card = j.val+3 := by omega
    have hLoT := hR (slot j)
    change high36Count false (high36Slot false j) ≤ triangleCount G (c j) at hLoT
    rw [(high36_slot_info false j).2.1,←hEqD] at hLoT
    have hcl := closed_clique_of_triangle_cap G (c j)
      (le_antisymm (triangleCount_le_choose_cutNbrs G _) hLoT)
    refine ⟨hEqD,hcl,?_⟩
    intro v hv
    apply two_triangle_count_is_high G
    have ht := clique_triangle_lower G _ v (mem_insert_of_mem hv) hcl
    rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)), hEqD,
      show j.val+3+1-1=j.val+3 by omega] at ht
    exact (show 2 ≤ (3:ℕ).choose 2 by decide).trans ((Nat.choose_le_choose 2 (by omega)).trans ht)
  refine ⟨⟨e,m,?_,c,fun j => ⟨slot j,rfl,rfl⟩,hC⟩⟩
  intro i
  unfold high36Degree
  dsimp only
  split
  · rename_i hd
    let d := rankDegree (high36Count false i.val)
    let j : Fin 6 := ⟨d-3,by omega⟩
    have hj : j.val+3=d := by change d-3+3=d; omega
    have hI : high36Slot false j=i.val := by
      have h := (high36_slot_info false j).2.1
      rw [hj,hd.2.2] at h
      unfold high36Count at h
      omega
    have hci : c j = (e i).val := congrArg (fun v => (e v).val) (Fin.ext hI)
    change d+(if m j then 1 else 0) ≤ (N (e i).val).card
    by_cases hb : m j=true
    · have hu : j.val+3 < (N (c j)).card := of_decide_eq_true hb
      rw [hj,hci] at hu
      simp only [hb,if_true]
      omega
    · have hb' : m j=false := Bool.eq_false_iff.mpr hb
      simpa only [hb',Bool.false_eq_true,if_false,Nat.add_zero] using hD i
  · exact (min_le_right _ _).trans (hD i)

#print axioms exists_pos30_data
end Wowii384b.Kernel
