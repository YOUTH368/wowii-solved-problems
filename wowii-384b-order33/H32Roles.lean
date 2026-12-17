import H32Cone

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H32Profile G} {a b : Fin 8}
namespace H32Cone

theorem dormant (u : H32Cone G d a) (h : a=0) (w : V) : u.status w=0 := by
  simp [status,good,bad,h]

theorem present (u : H32Cone G d a) (h : a≠0) : u.c∈u.marks := by simp [marks,h]

theorem mark_mem (u : H32Cone G d a) {w : V} (h : w∈u.marks) : a≠0 ∧ w=u.c := by
  by_cases h0 : a=0 <;> simp_all [marks]

theorem center_not_neighbor_self (u : H32Cone G d a) : u.c∉cutNbrs G u.c :=
  fun h => G.irrefl (mem_cutNbrs.mp h)

theorem incompatible_neighbor (u : H32Cone G d a) (v : H32Cone G d b)
    (ha : a≠0) (hb : b≠0) (h : max35Deg a<max35Deg b-max35Defect b) :
    u.c≠v.c ∧ u.c∉cutNbrs G v.c := by
  refine ⟨?_,?_⟩
  · intro he
    have hu := u.degree ha
    rw [he,v.degree hb] at hu
    omega
  · intro hn
    have hD := capNeighbor_degree G v.c u.c hn
    rw [u.degree ha,v.degree hb] at hD
    have := v.defect hb
    omega

theorem zero_bad (u : H32Cone G d a) (h : max35Defect a=0) (w : V) :
    u.status w≠2 := by
  intro hs
  have hp := card_pos.mpr ⟨w,(u.bad_iff w).mp hs⟩
  have hB := u.bad_bound
  omega

theorem good_neighbor (u : H32Cone G d a) {w : V} (h : w∈u.good) :
    a≠0 ∧ w∈cutNbrs G u.c ∧ w∉capBadVertices G u.c := by
  by_cases ha : a=0
  · simp [good,ha] at h
  · rw [good,if_neg ha] at h
    exact ⟨ha,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

theorem bad_neighbor (u : H32Cone G d a) {w : V} (h : w∈u.bad) :
    a≠0 ∧ w∈cutNbrs G u.c ∧ w∈capBadVertices G u.c := by
  by_cases ha : a=0
  · simp [bad,ha] at h
  · rw [bad,if_neg ha] at h
    exact ⟨ha,capBadVertices_subset G _ h,h⟩

theorem status_neighbor (u : H32Cone G d a) {w : V} (ha : a≠0) (h : w∈cutNbrs G u.c) :
    u.status w=1 ∨ u.status w=2 := by
  by_cases hf : w∈capBadVertices G u.c
  · exact Or.inr ((u.bad_iff _).mpr (by simp [bad,ha,hf]))
  · exact Or.inl ((u.good_iff _).mpr (by simp [good,ha,h,hf]))

theorem role_degree (u : H32Cone G d a) (w : V) :
    h32RoleDeg a (u.status w)≤(cutNbrs G w).card := by
  unfold h32RoleDeg
  split
  · exact u.good_degree w ((u.good_iff w).mp ‹_›)
  · split
    · have h := u.bad_degree w ((u.bad_iff w).mp ‹_›)
      have hQ : ∀ a : Fin 8, max35Defect a≤1 := by decide +kernel
      have hf : max35Deg a-1≤max35Deg a-max35Defect a := Nat.sub_le_sub_left (hQ a) _
      exact hf.trans h
    · exact Nat.zero_le _

theorem bad_exclusive (u : H32Cone G d a) (v : H32Cone G d b) (h : max35Compatible a b) (w : V) :
    ¬ (u.status w=2 ∧ v.status w=2) := by
  rintro ⟨ha,hb⟩
  rcases h with h0 | h0 | h0
  · rw [u.dormant h0] at ha
    contradiction
  · rw [v.dormant h0] at hb
    contradiction
  · exact u.zero_bad h0.1 w ha

end H32Cone
end Wowii384b.Kernel

