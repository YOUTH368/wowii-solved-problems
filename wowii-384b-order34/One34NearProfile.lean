import One34NearNumeric
import CapDefects36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure One34NearData (G : SimpleGraph V) (r : One34Data G) where
  m : NearMask
  degree : ∀ i : Fin 34, one34NearNom m i.val≤(cutNbrs G (r.e i).val).card
  center : ∀ j : Fin 7, m j=false →
    ∃ i : Fin 34, i.val=one34NearRank j ∧ (cutNbrs G (r.e i).val).card=j.val+3 ∧
      (capMissingPairs G (r.e i).val).card≤(if j=6 then 2 else 1)

theorem exists_one34_near_data (G : SimpleGraph V) (r : One34Data G) (hm : caps39Code r.mask=63) :
    Nonempty (One34NearData G r) := by
  classical
  let N := cutNbrs G
  have he : r.mask=fun _=>true := by
    rw [(nearCapMask_of_code r.mask).2 hm]
    funext j
    simp [nearCapMask]
  have hD (i : Fin 34) : high36Degree true (fun _=>true) i.val≤(N (r.e i).val).card := by
    simpa only [he] using r.d i
  let slot (j : Fin 7) : Fin 34 := ⟨one34NearRank j,(one34_near_rank_info j).1⟩
  let m : NearMask := fun j => decide (j.val+3<(N (r.e (slot j)).val).card)
  have hP (j : Fin 7) : j.val+3≤(N (r.e (slot j)).val).card := by
    have h := hD (slot j)
    change high36Degree true (fun _=>true) (one34NearRank j)≤_ at h
    rwa [(one34_near_rank_info j).2.2] at h
  refine ⟨⟨m,?_,?_⟩⟩
  · intro i
    unfold one34NearNom
    split
    · rename_i hd
      obtain ⟨j,_,hej⟩ := List.any_eq_true.mp hd
      have hBits : decide (one34NearRank j=i.val)=true ∧ m j=true := by
        simpa only [Bool.and_eq_true] using hej
      have hR : one34NearRank j=i.val := of_decide_eq_true hBits.1
      have hUp : j.val+3<(N (r.e (slot j)).val).card := of_decide_eq_true hBits.2
      have hs : slot j=i := Fin.ext hR
      rw [hs] at hUp
      rw [←hR,(one34_near_rank_info j).2.2]
      exact hUp
    · exact (Nat.add_zero _).symm ▸ hD i
  · intro j hj
    have hUp : ¬ j.val+3<(N (r.e (slot j)).val).card := of_decide_eq_false hj
    have hE : (N (r.e (slot j)).val).card=j.val+3 := by have := hP j; omega
    have h := r.rank (slot j)
    change one34NearRank j+1≤triangleCount G (r.e (slot j)).val at h
    rw [(one34_near_rank_info j).2.1] at h
    refine ⟨slot j,rfl,hE,?_⟩
    rw [capMissingPairs_card,hE]
    omega

structure One34NearChoice (G : SimpleGraph V) (r : One34Data G) (j : Fin 9) where
  c : V
  high : c∈highVertices G
  index : j≠0 → ∃ i : Fin 34, i.val=one34NearPickRank j ∧ c=(r.e i).val
  degree : j≠0 → (cutNbrs G c).card=nearPickD j
  defect : j≠0 → (capMissingPairs G c).card≤near36Defect j

theorem exists_one34_near_choice {G : SimpleGraph V} {r : One34Data G}
    (a : One34NearData G r) (j : Fin 9) (hj : nearPickAllowed true a.m j) :
    Nonempty (One34NearChoice G r j) := by
  classical
  rcases hj with h | ⟨_,hu⟩ | ⟨i,hi,hm⟩
  · subst j
    exact ⟨⟨(r.e 0).val,(r.e 0).prop,
      fun h => (h rfl).elim,fun h => (h rfl).elim,fun h => (h rfl).elim⟩⟩
  · contradiction
  · obtain ⟨slot,hSlot,hD,hN⟩ := a.center i hm
    let c := (r.e slot).val
    have h0 : j≠0 := fun h => by rw [h] at hi; have : (0:Fin 9).val=0 := rfl; omega
    have h1 : j≠1 := fun h => by rw [h] at hi; have : (1:Fin 9).val=1 := rfl; omega
    have hI : (⟨j.val-2,by have := j.isLt; omega⟩ : Fin 7)=i :=
      Fin.ext (by change j.val-2=i.val; omega)
    have hR : one34NearPickRank j=one34NearRank i := by simp only [one34NearPickRank,h0,if_false,hI]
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
    have hF : near36Defect j=(if i=6 then 2 else 1) := by
      unfold near36Defect
      by_cases h : i=6
      · rw [if_pos h,if_pos (hJ.mpr h)]
      · rw [if_neg h,if_neg (fun he => h (hJ.mp he)),if_pos (by omega)]
    have hd : nearPickD j=i.val+3 := by rw [nearPickD,if_neg h0,if_neg h1,hi]
    exact ⟨⟨c,(r.e slot).prop,fun _ => ⟨slot,hSlot.trans hR.symm,rfl⟩,
      fun _ => hD.trans hd.symm,fun _ => hF.symm ▸ hN⟩⟩

#print axioms exists_one34_near_data
#print axioms exists_one34_near_choice
end Wowii384b.Kernel
