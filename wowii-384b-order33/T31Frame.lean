import T31Cone
import Near37MixedApply
import AlwaysLow36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {extra : Bool} {d : T31Profile G extra} {r : H31Case}

structure T31Frame (u : T31Cone G d r.a) where
  z : V
  ell : V
  zLow : z∉highVertices G
  ellHigh : ell∈highVertices G
  zNbrs : cutNbrs G z={ell}
  L1 : Finset V
  L2 : Finset V
  L_disj : Disjoint L1 L2
  lowCover : Disjoint (highVertices G) (L1∪L2)
  L_ind : ∀ v∈L1∪L2, ∀ w∈L1∪L2, v∉cutNbrs G w
  L_deg : ∀ w∈L1∪L2, 2≤(cutNbrs G w).card
  L1_bound : ∀ w∈L1,((highVertices G)∩cutNbrs G w).card≤2
  L2_bound : ∀ w∈L2,((highVertices G)∩cutNbrs G w).card≤1
  L_card_weighted : 33-t31H extra≤L1.card+2*L2.card

namespace T31Frame
variable {u : T31Cone G d r.a}
noncomputable def C (_ : T31Frame u) := u.marks
noncomputable def P (F : T31Frame u) := highVertices G\F.C
def L (F : T31Frame u) := F.L1∪F.L2
noncomputable def leaf (F : T31Frame u) (w : V) := decide (w∈cutNbrs G F.z)

theorem L_low (F : T31Frame u) (w : V) (hw : w∈F.L) : w∉highVertices G :=
  fun h=>Finset.disjoint_left.mp F.lowCover h hw

theorem C_high (F : T31Frame u) : F.C⊆highVertices G := u.mark_high
theorem PC (F : T31Frame u) : Disjoint F.P F.C :=
  Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'

theorem mark_mem (F : T31Frame u) {v : V} (h : v∈F.C) : r.a≠0 ∧ v=u.c := by
  by_cases ha : r.a=0
  · simp [C,T31Cone.marks,ha] at h
  · exact ⟨ha,by simpa [C,T31Cone.marks,ha] using h⟩

theorem mark_present (F : T31Frame u) (ha : r.a≠0) : u.c∈F.C := by
  simp [C,T31Cone.marks,ha]

theorem Pcard (F : T31Frame u) : F.P.card=t31P extra r := by
  have h := Fintype.card_congr d.e
  rw [Fintype.card_fin] at h
  change t31H extra=Fintype.card (highVertices G) at h
  rw [Fintype.card_coe] at h
  rw [P,card_sdiff_of_subset F.C_high,←h]
  by_cases ha : r.a=0 <;> simp [C,T31Cone.marks,t31P,ha]

theorem center_neighbors (F : T31Frame u) {c : V} (hc : c∈F.C) : cutNbrs G c⊆F.P := by
  obtain ⟨ha,rfl⟩ := F.mark_mem hc
  intro w hw
  exact mem_sdiff.mpr ⟨u.adjacent_high ha hw, fun h=>G.irrefl (mem_cutNbrs.mp ((F.mark_mem h).2 ▸ hw))⟩

theorem not_low_neighbor (F : T31Frame u) {w c : V} (hw : w∉highVertices G) (hc : c∈F.C) :
    c∉cutNbrs G w := by
  intro h
  exact hw (mem_sdiff.mp (F.center_neighbors hc (mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm))).1

theorem leafRole_sub (F : T31Frame u) : cutNbrs G F.z⊆F.P := by
  intro w hw
  refine mem_sdiff.mpr ⟨?_,fun h=>F.not_low_neighbor F.zLow h hw⟩
  rw [F.zNbrs] at hw
  exact (mem_singleton.mp hw).symm ▸ F.ellHigh

end T31Frame
end Wowii384b.Kernel

