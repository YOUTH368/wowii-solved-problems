/- SPDX-License-Identifier: MIT -/
import JoinedPartition
set_option warningAsError true
namespace EPGHole
variable {V : Type*} [DecidableEq V]

/-- Each horizontal degree plus spoke incidence equals one; the generic
partition then provides both perfect factors and exact unordered edge cover. -/
theorem joined_partition_of_key (bs : List (Block V)) (L R : List (Edge V)) (S : List V)
    (hL : (leftAggregate bs).Perm L) (hR : (rightAggregate bs).Perm R)
    (hS : (spokeAggregate bs).Perm S)
    (hKey : ∀ b∈bs, (∀ v, deg b.1 v+b.2.2.count v=1) ∧
      (∀ v, deg b.2.1 v+b.2.2.count v=1))
    (hNodup : ((joined L R S).map (fun e=>s(e.1,e.2))).Nodup) :
    ((bs.flatMap joinedBlock).map (fun e=>s(e.1,e.2))).Perm
      ((joined L R S).map (fun e=>s(e.1,e.2))) ∧
    ((bs.flatMap joinedBlock).map (fun e=>s(e.1,e.2))).Nodup ∧
    (∀ b∈bs, Perfect (joinedBlock b)) := by
  apply joined_partition bs L R S hL hR hS _ hNodup
  intro b hb
  exact key_perfect _ _ _ (hKey b hb).1 (hKey b hb).2

omit [DecidableEq V] in
/-- Each factor itself contains no repeated unordered edge as soon as the
entire flattened partition has no repeated unordered edge. -/
theorem joined_partition_block_nodup (bs : List (Block V))
    (hNodup : ((bs.flatMap joinedBlock).map (fun e=>s(e.1,e.2))).Nodup)
    (b : Block V) (hb : b∈bs) : ((joinedBlock b).map (fun e=>s(e.1,e.2))).Nodup := by
  obtain ⟨l,r,hSplit,_⟩ := List.eq_append_cons_of_mem hb
  subst bs
  simp only [List.flatMap_append,List.flatMap_cons,List.map_append,List.nodup_append] at hNodup
  exact hNodup.2.1.1

#print axioms joined_partition_of_key
#print axioms joined_partition_block_nodup
end EPGHole
