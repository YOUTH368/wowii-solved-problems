import Max35Roles

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : Max35Profile G} {a b : Fin 8}

structure Max35Frame (u : Max35Cone G d a) (v : Max35Cone G d b) where
  compat : max35Compatible a b
  z : V
  x : V
  zx : z≠x
  zLow : z∉highVertices G
  xLow : x∉highVertices G
  low : (highVertices G)ᶜ={z,x}
  zdeg : (cutNbrs G z).card=1
  xdeg : (cutNbrs G x).card=2
  zxHigh : cutNbrs G z⊆highVertices G ∧ cutNbrs G x⊆highVertices G

namespace Max35Frame
variable {u : Max35Cone G d a} {v : Max35Cone G d b}
noncomputable def C (_ : Max35Frame u v) := u.marks∪v.marks
noncomputable def P (F : Max35Frame u v) := highVertices G\F.C
noncomputable def L (F : Max35Frame u v) := ({F.x}:Finset V)

theorem C_high (F : Max35Frame u v) : F.C⊆highVertices G :=
  union_subset u.mark_high v.mark_high

theorem PC (F : Max35Frame u v) : Disjoint F.P F.C :=
  Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'

theorem nxC (F : Max35Frame u v) : F.x∉F.C := fun h => F.xLow (F.C_high h)

theorem nzC (F : Max35Frame u v) : F.z∉F.C := fun h => F.zLow (F.C_high h)

theorem mem_C (F : Max35Frame u v) {c : V} : c∈F.C ↔ c∈u.marks ∨ c∈v.marks :=
  mem_union

theorem centers_disjoint (F : Max35Frame u v) : Disjoint u.marks v.marks := by
  refine Finset.disjoint_left.mpr fun w hU hV => ?_
  obtain ⟨ha,heu⟩ := u.mark_mem hU
  obtain ⟨hb,hev⟩ := v.mark_mem hV
  have he := ((F.compat.resolve_left ha).resolve_left hb).2
  exact (u.incompatible_neighbor v ha hb he).1 (heu.symm.trans hev)

theorem Ccard (F : Max35Frame u v) :
    F.C.card=(if a=0 then 0 else 1)+(if b=0 then 0 else 1) := by
  rw [C,card_union_of_disjoint F.centers_disjoint]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [Max35Cone.marks,ha,hb]

theorem Pcard (F : Max35Frame u v) (r : Max35Case) (ha : a=r.a) (hb : b=r.b) :
    F.P.card=max35P r := by
  rw [P,card_sdiff_of_subset F.C_high,F.Ccard,ha,hb]
  have h := Fintype.card_congr d.e
  rw [Fintype.card_fin] at h
  change 33=Fintype.card (highVertices G) at h
  rw [Fintype.card_coe] at h
  rw [←h]
  unfold max35P
  omega

theorem center_neighbors (F : Max35Frame u v) {c : V} (hc : c∈F.C) :
    cutNbrs G c⊆F.P := by
  intro w hw
  rcases F.mem_C.mp hc with hU | hV
  · obtain ⟨ha,hcu⟩ := u.mark_mem hU
    subst c
    refine mem_sdiff.mpr ⟨u.adjacent_high ha hw,fun h => ?_⟩
    rcases F.mem_C.mp h with h1 | h2
    · exact u.center_not_neighbor_self ((u.mark_mem h1).2 ▸ hw)
    · obtain ⟨hb,hwv⟩ := v.mark_mem h2
      have he := ((F.compat.resolve_left ha).resolve_left hb).2
      exact (u.incompatible_neighbor v ha hb he).2
        (mem_cutNbrs.mpr (mem_cutNbrs.mp (hwv ▸ hw)).symm)
  · obtain ⟨hb,hcv⟩ := v.mark_mem hV
    subst c
    refine mem_sdiff.mpr ⟨v.adjacent_high hb hw,fun h => ?_⟩
    rcases F.mem_C.mp h with h1 | h2
    · obtain ⟨ha,hwu⟩ := u.mark_mem h1
      have he := ((F.compat.resolve_left ha).resolve_left hb).2
      exact (u.incompatible_neighbor v ha hb he).2 (hwu ▸ hw)
    · exact v.center_not_neighbor_self ((v.mark_mem h2).2 ▸ hw)

theorem low_neighbors (F : Max35Frame u v) (w : V) (h : w=F.x ∨ w=F.z) : cutNbrs G w⊆F.P := by
  intro c hc
  refine mem_sdiff.mpr ⟨h.elim (fun he => F.zxHigh.2 (he ▸ hc))
      (fun he => F.zxHigh.1 (he ▸ hc)),?_⟩
  intro hC
  have hw := F.center_neighbors hC (mem_cutNbrs.mpr (mem_cutNbrs.mp hc).symm)
  exact h.elim (fun he=>F.xLow (he ▸ (mem_sdiff.mp hw).1))
    (fun he=>F.zLow (he ▸ (mem_sdiff.mp hw).1))

theorem outside_pool (F : Max35Frame u v) {w : V} (h : w∉F.P) :
    w∈F.C ∨ w=F.x ∨ w=F.z := by
  by_cases hh : w∈highVertices G
  · left
    by_contra hC
    exact h (mem_sdiff.mpr ⟨hh,hC⟩)
  · have he : w∈(highVertices G)ᶜ := mem_compl.mpr hh
    rw [F.low,mem_insert,mem_singleton] at he
    exact Or.inr he.symm

end Max35Frame
end Wowii384b.Kernel

