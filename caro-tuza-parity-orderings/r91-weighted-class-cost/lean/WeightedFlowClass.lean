/- SPDX-License-Identifier: MIT -/
import WeightedSlotAssignment
import CountFlow

namespace ParityWeights
open DirectedEuler
variable {E T V : Type} [DecidableEq T]

/-- Actual violating-slot pattern of a single emitted label in the
reconstructed transition sequence. -/
def classFlags (label : E→T) (bad : E→Bool) (a : T) (trace : List E) : List Bool :=
  (trace.filter (fun e=>decide (label e=a))).map bad

def linearBadCount (label : E→T) (bad : E→Bool) (types : List E) (x : E→Nat) (a : T) : Nat :=
  (types.map (fun e=>if decide (label e=a) && bad e then x e else 0)).sum

theorem classFlags_length (label : E→T) (bad : E→Bool) (a : T) (trace : List E) :
    (classFlags label bad a trace).length=labelCount label a trace := by
  simp [classFlags,labelCount,List.countP_eq_length_filter]

theorem classFlags_badCount (label : E→T) (bad : E→Bool) (a : T) (trace : List E) :
    badCount (classFlags label bad a trace)=trace.countP (fun e=>decide (label e=a) && bad e) := by
  simp only [badCount,classFlags,List.countP_map,List.countP_filter,Function.comp_def,id_eq]
  exact List.countP_congr (fun e _=>by rw [Bool.and_comm])

/-- The per-label violation count is a linear functional of the integer
arc multiplicities; no dependence on Euler trail ordering remains. -/
theorem badCount_linear (label : E→T) (bad : E→Bool) (a : T)
    (types trace : List E) (x : E→Nat) (hp : (expandCounts types x).Perm trace) :
    badCount (classFlags label bad a trace)=linearBadCount label bad types x a := by
  rw [classFlags_badCount,←hp.countP_eq _,countP_expand]
  rfl

theorem linearBadCount_bound (label : E→T) (bad : E→Bool) (a : T)
    (types : List E) (x : E→Nat) :
    linearBadCount label bad types x a≤linearLabelCount label types x a := by
  rw [←badCount_linear label bad a types (expandCounts types x) x (List.Perm.refl _),
    ←labelCount_expand,←classFlags_length label bad a]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (count_total _))

/-- Exact per-label epigraph bridge: the ILP's linear violation count
combined with supporting inequalities is equivalent to a physical
assignment of actual label vertices with weighted charge at most z.
The actual trace has the demanded multiplicity, not merely an inferred
frequency without a walk. -/
theorem weightedFlowClass_exact [BEq V] [LawfulBEq V]
    (label : E→T) (bad : E→Bool) (a : T)
    (types trace : List E) (x : E→Nat)
    (hp : (expandCounts types x).Perm trace)
    (w : V→Int) (verts : List V) (hn : verts.Nodup)
    (hs : (verts.map w).Pairwise (·≤·)) (hpos : ∀ v∈verts,0≤w v)
    (hm : linearLabelCount label types x a=verts.length)
    (z : Int) :
    (∃ order,verts.Perm order ∧ weightedSlots w (classFlags label bad a trace) order≤z) ↔
      0≤z ∧ ∀ r (hr : r<(verts.map w).length),
        prefixCost (verts.map w) r+((linearBadCount label bad types x a : Int)-(r:Int))*(verts.map w)[r]≤z := by
  have hlen : (classFlags label bad a trace).length=verts.length := by
    rw [classFlags_length,←labelCount_perm label a hp,labelCount_expand,hm]
  have hq : linearBadCount label bad types x a≤(verts.map w).length := by
    rw [List.length_map,←hm]
    exact linearBadCount_bound label bad a types x
  have hpos' : ∀ y∈verts.map w,0≤y := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact hpos v hv
  rw [←prefix_epigraph (verts.map w) hs hpos' _ hq]
  have hbad := badCount_linear label bad a types trace x hp
  rw [←hbad]
  constructor
  · rintro ⟨order,ho,hc⟩
    exact Int.le_trans (weightedSlots_lower w verts order _ hn hs ho hlen) hc
  · intro h
    obtain ⟨order,ho,he,_⟩ := weightedSlots_minimum w verts _ hn hs hlen
    exact ⟨order,ho,he ▸ h⟩

#print axioms classFlags_length
#print axioms classFlags_badCount
#print axioms badCount_linear
#print axioms linearBadCount_bound
#print axioms weightedFlowClass_exact
end ParityWeights
