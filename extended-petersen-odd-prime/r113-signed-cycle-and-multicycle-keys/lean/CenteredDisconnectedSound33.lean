/- SPDX-License-Identifier: MIT -/
import CenteredDisconnected33

namespace CenteredDisconnectedSound33
open Finset SymmetricSupportCapacity CenteredDisconnected33
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def EdgeOK (d : ℕ) (e : Edge) : Prop := e.1∈H ∧ e.2∈H ∧ e.1<e.2 ∧ dist 33 e.1 e.2=d
instance (d : ℕ) (e : Edge) : Decidable (EdgeOK d e) := by unfold EdgeOK; infer_instance

theorem all_opts_sound : labels.all (fun d=>(options d).all (fun e=>decide (EdgeOK d e)))=true := by decide

theorem options_sound (d : ℕ) (hd:d∈labels) (e : Edge) (he:e∈options d) : EdgeOK d e :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all_opts_sound d hd) e he)

theorem search_sound (U : Finset V) (ds : List ℕ) (P : List Edge)
    (h : P∈search U ds) (hds : ∀ d∈ds,d∈labels) : Valid U ds P := by
  induction ds generalizing U P with
  | nil =>
    have he : P=[] := by simpa [search] using h
    subst P
    exact Valid.nil U
  | cons d ds ih =>
    obtain ⟨⟨a,b⟩,he,hm⟩:=List.mem_flatMap.mp h
    have hd:=hds d List.mem_cons_self
    have hp:=options_sound d hd (a,b) he
    change P∈(if a∉U ∧ b∉U then (search (insert a (insert b U)) ds).map ((a,b)::·) else []) at hm
    by_cases hU : a∉U ∧ b∉U
    · rw [if_pos hU] at hm
      obtain ⟨Q,hQ,rfl⟩:=List.mem_map.mp hm
      exact Valid.cons U d ds a b Q hd hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hU.1 hU.2
        (ih _ _ hQ (fun x hx=>hds x (List.mem_cons_of_mem _ hx)))
    · simp [hU] at hm

theorem search_iff (P : List Edge) : P∈search ∅ labels ↔ Valid ∅ labels P := by
  constructor
  · intro h
    exact search_sound ∅ labels P h (fun _ hd=>hd)
  · exact search_complete

theorem search_distinct : (search ∅ labels).Nodup := by decide

theorem exactly_eight_valid : ∃ L : List (List Edge),L.Nodup ∧ L.length=8 ∧
    ∀ P,P∈L ↔ Valid ∅ labels P := ⟨search ∅ labels,search_distinct,exact_count,search_iff⟩

theorem exists_valid : ∃ P,Valid ∅ labels P := by
  have hn := exact_count
  cases h : search ∅ labels with
  | nil => rw [h] at hn; contradiction
  | cons P Ps =>
    exact ⟨P,search_iff P |>.mp (by rw [h];exact List.mem_cons_self)⟩

#print axioms all_opts_sound
#print axioms search_sound
#print axioms search_distinct
#print axioms exactly_eight_valid
#print axioms exists_valid
end CenteredDisconnectedSound33
