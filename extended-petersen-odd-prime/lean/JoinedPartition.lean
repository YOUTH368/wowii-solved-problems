/- SPDX-License-Identifier: MIT -/
import HolePairing
set_option warningAsError true
namespace EPGHole
variable {V : Type*} [DecidableEq V]

abbrev Block (V : Type*) := List (Edge V) × List (Edge V) × List V

def joinedBlock (b : Block V) : List (Edge (Bool × V)) := joined b.1 b.2.1 b.2.2

def leftAggregate (bs : List (Block V)) : List (Edge V) := bs.flatMap Prod.fst

def rightAggregate (bs : List (Block V)) : List (Edge V) := bs.flatMap (fun b=>b.2.1)

def spokeAggregate (bs : List (Block V)) : List V := bs.flatMap (fun b=>b.2.2)

/-- A permutation regroups the interleaved layer blocks into one left,
one right, and one spoke aggregate, without reversing any directed edge. -/
theorem joined_append_perm (x y x' y' : List (Edge V)) (s s' : List V) :
    (joined x y s ++ joined x' y' s').Perm (joined (x++x') (y++y') (s++s')) := by
  apply List.perm_iff_count.mpr
  intro e
  simp only [joined,liftEdges,spokes,List.map_append,List.count_append]
  omega

theorem joined_flatMap_perm (bs : List (Block V)) :
    (bs.flatMap joinedBlock).Perm (joined (leftAggregate bs) (rightAggregate bs) (spokeAggregate bs)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (joinedBlock b ++ bs.flatMap joinedBlock).Perm
      (joined (b.1++leftAggregate bs) (b.2.1++rightAggregate bs) (b.2.2++spokeAggregate bs))
    exact (ih.append_left (joinedBlock b)).trans (joined_append_perm _ _ _ _ _ _)

/-- Exact component permutations assemble into an exact global directed
edge-list cover. -/
theorem joined_target_perm (bs : List (Block V)) (L R : List (Edge V)) (S : List V)
    (hL : (leftAggregate bs).Perm L) (hR : (rightAggregate bs).Perm R)
    (hS : (spokeAggregate bs).Perm S) : (bs.flatMap joinedBlock).Perm (joined L R S) := by
  apply (joined_flatMap_perm bs).trans
  unfold joined liftEdges spokes
  exact ((hL.map _).append (hR.map _)).append (hS.map _)

/-- The resulting unordered edge partition has no duplicate physical edge
if the exact target unordered edge list is duplicate-free. Every block's
perfectness is retained, with no assumption on its index or labels. -/
theorem joined_partition (bs : List (Block V)) (L R : List (Edge V)) (S : List V)
    (hL : (leftAggregate bs).Perm L) (hR : (rightAggregate bs).Perm R)
    (hS : (spokeAggregate bs).Perm S)
    (hPerfect : ∀ b∈bs, Perfect (joinedBlock b))
    (hNodup : ((joined L R S).map (fun e=>s(e.1,e.2))).Nodup) :
    ((bs.flatMap joinedBlock).map (fun e=>s(e.1,e.2))).Perm
      ((joined L R S).map (fun e=>s(e.1,e.2))) ∧
    ((bs.flatMap joinedBlock).map (fun e=>s(e.1,e.2))).Nodup ∧
    (∀ b∈bs, Perfect (joinedBlock b)) := by
  have hp := (joined_target_perm bs L R S hL hR hS).map (fun e=>s(e.1,e.2))
  exact ⟨hp,hp.nodup_iff.mpr hNodup,hPerfect⟩

#print axioms joined_append_perm
#print axioms joined_flatMap_perm
#print axioms joined_target_perm
#print axioms joined_partition
end EPGHole
