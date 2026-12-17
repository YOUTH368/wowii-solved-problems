import H32ExactRank

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H32Profile G} {r : H31Case}
variable {u : H32Cone G d r.a} {v : H32Cone G d r.b}

namespace H32Cone
variable {a : Fin 8}

noncomputable def activeNbrs (s : H32Cone G d a) : Finset V :=
  if a=0 then ∅ else cutNbrs G s.c

theorem activeNbrs_card (s : H32Cone G d a) : s.activeNbrs.card=max35Deg a := by
  by_cases ha : a=0
  · subst a; simp [activeNbrs,max35Deg]
  · simp [activeNbrs,ha,s.degree ha]

theorem activeNbrs_iff (s : H32Cone G d a) (w : V) : s.status w≠0 ↔ w∈s.activeNbrs := by
  by_cases ha : a=0
  · simp [activeNbrs,ha,s.dormant ha]
  · rw [activeNbrs,if_neg ha]
    constructor
    · intro hw
      by_cases hG : w∈s.good
      · exact (s.good_neighbor hG).2.1
      · by_cases hB : w∈s.bad
        · exact (s.bad_neighbor hB).2.1
        · exact (hw (by simp [status,hG,hB])).elim
    · intro hw
      rcases s.status_neighbor ha hw with h | h <;> simp [h]

theorem activeNbrs_pool (F : H32Frame u v) (s : H32Cone G d a)
    (hMark : s.marks⊆F.C) : s.activeNbrs⊆F.P := by
  by_cases ha : a=0
  · simp [activeNbrs,ha]
  · rw [activeNbrs,if_neg ha]
    exact F.center_neighbors (hMark (s.present ha))

theorem bad_pool (F : H32Frame u v) (s : H32Cone G d a) (hMark : s.marks⊆F.C) :
    s.bad⊆F.P := by
  intro w hw
  have hW := s.bad_neighbor hw
  exact F.center_neighbors (hMark (s.present hW.1)) hW.2.1

end H32Cone

namespace H32Frame

theorem singletonRoleX_sub (F : H32Frame u v) : cutNbrs G F.low.x⊆F.P :=
  fun _ hN => F.high_low_neighbors F.low.xLow (F.low.xNbrs hN) hN

theorem leafRole_sub (F : H32Frame u v) : cutNbrs G F.low.z⊆F.P :=
  fun _ hN => F.high_low_neighbors F.low.zLow (singleton_subset_iff.mpr F.low.lHigh (F.low.zNbrs ▸ hN)) hN

end H32Frame
end Wowii384b.Kernel

