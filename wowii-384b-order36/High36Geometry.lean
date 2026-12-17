import High36Numeric

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure High36Data (G : SimpleGraph V) where
  e : Fin 36 ≃ (highVertices G : Set V)
  one : Bool
  mask : Caps39
  d : ∀ i : Fin 36, high36Degree one mask i.val ≤ (cutNbrs G (e i).val).card
  center : Fin 6 → V
  index : ∀ j, ∃ i : Fin 36, i.val = high36Slot one j ∧ center j = (e i).val
  cap : ∀ j ∈ caps39Alive mask,
    (cutNbrs G (center j)).card = j.val+3 ∧
    G.IsClique (↑(insert (center j) (cutNbrs G (center j))) : Set V) ∧
    cutNbrs G (center j) ⊆ highVertices G
  lowOne : one=true → triangleCount G (e 0).val=1

theorem exists_high36_data (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hh : (highVertices G).card=36) (hInj : Function.Injective (triangleCount G)) :
    Nonempty (High36Data G) := by
  classical
  let N := cutNbrs G
  obtain ⟨e0,hMono⟩ := exists_sorted_high_counts G hInj
  let e : Fin 36 ≃ (highVertices G : Set V) := (finCongr hh.symm).trans e0
  have hm : StrictMono (fun i : Fin 36 => triangleCount G (e i).val) :=
    fun a b h => hMono (show (finCongr hh.symm) a < (finCongr hh.symm) b from h)
  let one : Bool := decide (triangleCount G (e 0).val=1)
  have hR (i : Fin 36) : high36Count one i.val ≤ triangleCount G (e i).val := by
    unfold high36Count
    by_cases hb : one=true
    · rw [if_pos (by simpa only using hb)]
      have hx := strictMono_fin_lower _ hm 1 (fun a => high_pos_of_canonical G hshape (e a).prop) i
      omega
    · rw [if_neg (by simpa only using hb)]
      have hOne : ¬ triangleCount G (e 0).val=1 := fun h => hb (decide_eq_true h)
      have hMin : 2 ≤ triangleCount G (e 0).val := by
        have hp := high_pos_of_canonical G hshape (e 0).prop
        omega
      have hx := strictMono_fin_lower _ hm 2 (fun a =>
        hMin.trans (hm.monotone (Fin.zero_le a))) i
      omega
  let slot (j : Fin 6) : Fin 36 := ⟨high36Slot one j,(high36_slot_info one j).1⟩
  let c (j : Fin 6) : V := (e (slot j)).val
  let m : Caps39 := fun j => decide (j.val+3 < (N (c j)).card)
  have hD (i : Fin 36) : rankDegree (high36Count one i.val) ≤ (N (e i).val).card :=
    rank_degree_lower _ _ (by have := i.isLt; cases one <;> simp [high36Count] <;> omega)
      (mem_highVertices.mp (e i).prop) ((hR i).trans (triangleCount_le_choose_cutNbrs G _))
  have hC (j : Fin 6) (hj : j∈caps39Alive m) :
      (N (c j)).card = j.val+3 ∧ G.IsClique (↑(insert (c j) (N (c j))) : Set V) ∧
        N (c j) ⊆ highVertices G := by
    have hb : m j=false := (mem_filter.mp hj).2
    have hUp : ¬ j.val+3 < (N (c j)).card := of_decide_eq_false hb
    have hLo := hD (slot j)
    change rankDegree (high36Count one (high36Slot one j)) ≤ (N (c j)).card at hLo
    rw [(high36_slot_info one j).2.2] at hLo
    have hEqD : (N (c j)).card = j.val+3 := by omega
    have hLoT := hR (slot j)
    change high36Count one (high36Slot one j) ≤ triangleCount G (c j) at hLoT
    rw [(high36_slot_info one j).2.1,←hEqD] at hLoT
    have hcl := closed_clique_of_triangle_cap G (c j)
      (le_antisymm (triangleCount_le_choose_cutNbrs G _) hLoT)
    refine ⟨hEqD,hcl,?_⟩
    intro v hv
    apply two_triangle_count_is_high G
    have ht := clique_triangle_lower G _ v (mem_insert_of_mem hv) hcl
    rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)), hEqD,
      show j.val+3+1-1=j.val+3 by omega] at ht
    exact (show 2 ≤ (3:ℕ).choose 2 by decide).trans ((Nat.choose_le_choose 2 (by omega)).trans ht)
  refine ⟨⟨e,one,m,?_,c,fun j => ⟨slot j,rfl,rfl⟩,hC,fun h => of_decide_eq_true h⟩⟩
  intro i
  unfold high36Degree
  dsimp only
  split
  · rename_i hd
    let d := rankDegree (high36Count one i.val)
    let j : Fin 6 := ⟨d-3,by omega⟩
    have hj : j.val+3=d := by change d-3+3=d; omega
    have hI : high36Slot one j=i.val := by
      have h := (high36_slot_info one j).2.1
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

#print axioms exists_high36_data
end Wowii384b.Kernel
