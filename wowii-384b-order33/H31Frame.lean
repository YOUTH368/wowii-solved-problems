import H31Roles
import H31LowSlots
import MultiCapLocal34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H31Profile G} {a b : Fin 8}

structure H31Frame (u : H31Cone G d a) (v : H31Cone G d b) where
  compat : max35Compatible a b
  low : Low31Shape G

namespace H31Frame
variable {u : H31Cone G d a} {v : H31Cone G d b}
noncomputable def C (_ : H31Frame u v) := u.marks∪v.marks
noncomputable def P (F : H31Frame u v) := highVertices G\F.C
noncomputable def L (F : H31Frame u v) := F.low.L

theorem C_high (F : H31Frame u v) : F.C⊆highVertices G :=
  union_subset u.mark_high v.mark_high

theorem PC (F : H31Frame u v) : Disjoint F.P F.C :=
  Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'

theorem mem_C (F : H31Frame u v) {c : V} : c∈F.C ↔ c∈u.marks ∨ c∈v.marks :=
  mem_union

theorem centers_disjoint (F : H31Frame u v) : Disjoint u.marks v.marks := by
  refine Finset.disjoint_left.mpr fun w hU hV => ?_
  obtain ⟨ha,heu⟩ := u.mark_mem hU
  obtain ⟨hb,hev⟩ := v.mark_mem hV
  have he := ((F.compat.resolve_left ha).resolve_left hb).2
  exact (u.incompatible_neighbor v ha hb he).1 (heu.symm.trans hev)

theorem Ccard (F : H31Frame u v) :
    F.C.card=(if a=0 then 0 else 1)+(if b=0 then 0 else 1) := by
  rw [C,card_union_of_disjoint F.centers_disjoint]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [H31Cone.marks,ha,hb]

theorem Pcard (F : H31Frame u v) (r : H31Case) (ha : a=r.a) (hb : b=r.b) :
    F.P.card=h31P r := by
  rw [P,card_sdiff_of_subset F.C_high,F.Ccard,ha,hb]
  have h := Fintype.card_congr d.e
  rw [Fintype.card_fin] at h
  change 31=Fintype.card (highVertices G) at h
  rw [Fintype.card_coe] at h
  rw [←h]
  unfold h31P
  omega

theorem center_neighbors (F : H31Frame u v) {c : V} (hc : c∈F.C) :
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

theorem not_low_neighbor (F : H31Frame u v) {w c : V} (hw : w∉highVertices G) (hc : c∈F.C) :
    c∉cutNbrs G w := by
  intro h
  exact hw (mem_sdiff.mp (F.center_neighbors hc (mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm))).1

theorem high_low_neighbors (F : H31Frame u v) {w c : V} (hw : w∉highVertices G)
    (hc : c∈highVertices G) (hN : c∈cutNbrs G w) : c∈F.P :=
  mem_sdiff.mpr ⟨hc,fun h => F.not_low_neighbor hw h hN⟩

theorem low_L_degree (F : H31Frame u v) {w : V} (h : w∈F.L) : (cutNbrs G w).card=2 := by
  rcases (F.low.L_iff w).mp h with rfl | ⟨_,rfl⟩
  · exact F.low.xDeg
  · exact F.low.yDeg

theorem low_fixed_degree_bound (F : H31Frame u v) {w : V} (hw : w∈F.L) :
    (F.P∩cutNbrs G w).card≤(if F.low.pair then 1 else 2) := by
  classical
  by_cases hp : F.low.pair=true
  · have hE := F.low.edges
    rw [if_pos hp] at hE
    obtain ⟨c,_,hc,_⟩ := hE
    have h1 : w=F.low.x := ((F.low.L_iff w).mp hw).resolve_right (fun h=>Bool.noConfusion (hp.symm.trans h.1))
    rw [h1,hc,if_pos hp]
    have hSub : F.P∩{F.low.y,c}⊆({c}:Finset V) := by
      intro j hj
      rcases mem_insert.mp (mem_inter.mp hj).2 with he | he
      · exact (F.low.yLow (he ▸ (mem_sdiff.mp (mem_inter.mp hj).1).1)).elim
      · exact he
    simpa only [card_singleton] using card_le_card hSub
  · rw [if_neg hp]
    exact (card_le_card inter_subset_right).trans (F.low_L_degree hw).le

theorem low_L_part (F : H31Frame u v) : F.L.card=if F.low.pair then 1 else 2 := by
  cases hp : F.low.pair <;> simp [L,Low31Shape.L,Low31Shape.singles,Low31Shape.pairs,hp,F.low.xy]

end H31Frame
end Wowii384b.Kernel

