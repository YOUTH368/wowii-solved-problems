/- SPDX-License-Identifier: MIT -/
import HolePairing
set_option warningAsError true
namespace EPGHole
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def allSpokes (V : Type*) [Fintype V] : List V := (Finset.univ : Finset V).toList

noncomputable def complementSpokes (H : List V) : List V :=
  (allSpokes V).filter (fun v => decide (v ∉ H))

omit [DecidableEq V] in
theorem allSpokes_nodup : (allSpokes V).Nodup := Finset.nodup_toList _

theorem allSpokes_count (v : V) : (allSpokes V).count v=1 := by
  rw [allSpokes_nodup.count]
  simp [allSpokes]

theorem complementSpokes_count (H : List V) (v : V) :
    (complementSpokes H).count v = if v ∈ H then 0 else 1 := by
  have hn : (complementSpokes H).Nodup := List.filter_sublist.nodup allSpokes_nodup
  rw [hn.count]
  simp [complementSpokes,allSpokes,List.mem_filter]

theorem spoke_complement_perm (H : List V) (hH : H.Nodup) :
    (complementSpokes H ++ H).Perm (allSpokes V) := by
  apply List.perm_iff_count.mpr
  intro v
  rw [List.count_append,complementSpokes_count,hH.count,allSpokes_count]
  split <;> simp_all

theorem key_with_complement_degree (K : List (Edge V)) (H : List V)
    (hK : ∀ v, deg K v=if v∈H then 1 else 0) :
    ∀ v, deg K v+(complementSpokes H).count v=1 := by
  intro v
  rw [hK,complementSpokes_count]
  split <;> simp_all

#print axioms allSpokes_count
#print axioms complementSpokes_count
#print axioms spoke_complement_perm
#print axioms key_with_complement_degree
end EPGHole
