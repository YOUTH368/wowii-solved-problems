import Max35Frame
import Max35ScoreBridge

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : Max35Profile G} {a b : Fin 8}
variable {u : Max35Cone G d a} {v : Max35Cone G d b}
namespace Max35Frame

noncomputable def UB (_F : Max35Frame u v) (w : V) : Finset V :=
  (if w∈u.good then u.marks else ∅)∪(if w∈v.good then v.marks else ∅)

noncomputable def UL (F : Max35Frame u v) (w : V) : Finset V :=
  (if w∈cutNbrs G F.x then {F.x} else ∅)∪(if w∈cutNbrs G F.z then {F.z} else ∅)

noncomputable def U (F : Max35Frame u v) (w : V) := F.UB w∪F.UL w

noncomputable def B (_F : Max35Frame u v) (w : V) : Finset V :=
  (if w∈u.bad then u.marks else ∅)∪(if w∈v.bad then v.marks else ∅)

noncomputable def D (F : Max35Frame u v) (w : V) := cutNbrs G w\F.B w

theorem UB_sub (F : Max35Frame u v) (w : V) : F.UB w⊆F.C := by
  unfold UB C
  apply union_subset_union <;> split <;> simp

theorem UL_mem (F : Max35Frame u v) {w l : V} :
    l∈F.UL w ↔ (l=F.x ∧ w∈cutNbrs G F.x) ∨ (l=F.z ∧ w∈cutNbrs G F.z) := by
  by_cases hx : w∈cutNbrs G F.x <;> by_cases hz : w∈cutNbrs G F.z <;> simp [UL,hx,hz]

theorem UB_mem (F : Max35Frame u v) {w c : V} :
    c∈F.UB w ↔ (c∈u.marks ∧ w∈u.good) ∨ (c∈v.marks ∧ w∈v.good) := by
  by_cases hx : w∈u.good <;> by_cases hz : w∈v.good <;> simp [UB,hx,hz]

theorem B_mem (F : Max35Frame u v) {w c : V} :
    c∈F.B w ↔ (c∈u.marks ∧ w∈u.bad) ∨ (c∈v.marks ∧ w∈v.bad) := by
  by_cases hx : w∈u.bad <;> by_cases hz : w∈v.bad <;> simp [B,hx,hz]

theorem B_sub (F : Max35Frame u v) (w : V) : F.B w⊆F.C ∧ F.B w⊆cutNbrs G w := by
  constructor
  · intro c hc
    exact F.mem_C.mpr ((F.B_mem.mp hc).imp And.left And.left)
  · intro c hc
    rcases F.B_mem.mp hc with h | h
    · rw [(u.mark_mem h.1).2]
      exact mem_cutNbrs.mpr (mem_cutNbrs.mp (u.bad_neighbor h.2).2.1).symm
    · rw [(v.mark_mem h.1).2]
      exact mem_cutNbrs.mpr (mem_cutNbrs.mp (v.bad_neighbor h.2).2.1).symm

theorem link (F : Max35Frame u v) (w c : V) (hc : c∈F.C) (hD : c∈F.D w) :
    cutNbrs G c⊆insert w (cutNbrs G w) := by
  obtain ⟨hN,hB⟩ := mem_sdiff.mp hD
  rcases F.mem_C.mp hc with h | h
  · obtain ⟨ha,he⟩ := u.mark_mem h
    rw [he]
    have hw := mem_cutNbrs.mpr (mem_cutNbrs.mp (he ▸ hN)).symm
    have hb : w∉capBadVertices G u.c := fun hb =>
      hB (F.B_mem.mpr (Or.inl ⟨h,by simp [Max35Cone.bad,ha,hb]⟩))
    exact capGoodNeighbors_link G u.c w hw hb
  · obtain ⟨hb,he⟩ := v.mark_mem h
    rw [he]
    have hw := mem_cutNbrs.mpr (mem_cutNbrs.mp (he ▸ hN)).symm
    have ha : w∉capBadVertices G v.c := fun hb' =>
      hB (F.B_mem.mpr (Or.inr ⟨h,by simp [Max35Cone.bad,hb,hb']⟩))
    exact capGoodNeighbors_link G v.c w hw ha

theorem cover (F : Max35Frame u v) (w : V) : cutNbrs G w⊆F.P∪(F.B w∪F.U w) := by
  intro c hc
  by_cases hp : c∈F.P
  · exact mem_union_left _ hp
  · apply mem_union_right
    rcases F.outside_pool hp with hC | hx | hz
    · rcases F.mem_C.mp hC with h | h
      · obtain ⟨ha,he⟩ := u.mark_mem h
        have hw := mem_cutNbrs.mpr (mem_cutNbrs.mp (he ▸ hc)).symm
        rcases u.status_neighbor ha hw with hg | hb
        · exact mem_union_right _ (mem_union_left _ (F.UB_mem.mpr (Or.inl ⟨h,(u.good_iff _).mp hg⟩)))
        · exact mem_union_left _ (F.B_mem.mpr (Or.inl ⟨h,(u.bad_iff _).mp hb⟩))
      · obtain ⟨ha,he⟩ := v.mark_mem h
        have hw := mem_cutNbrs.mpr (mem_cutNbrs.mp (he ▸ hc)).symm
        rcases v.status_neighbor ha hw with hg | hb
        · exact mem_union_right _ (mem_union_left _ (F.UB_mem.mpr (Or.inr ⟨h,(v.good_iff _).mp hg⟩)))
        · exact mem_union_left _ (F.B_mem.mpr (Or.inr ⟨h,(v.bad_iff _).mp hb⟩))
    · exact mem_union_right _ (mem_union_right _ (F.UL_mem.mpr
        (Or.inl ⟨hx,mem_cutNbrs.mpr (mem_cutNbrs.mp (hx ▸ hc)).symm⟩)))
    · exact mem_union_right _ (mem_union_right _ (F.UL_mem.mpr
        (Or.inr ⟨hz,mem_cutNbrs.mpr (mem_cutNbrs.mp (hz ▸ hc)).symm⟩)))

theorem U_disjoint_P (F : Max35Frame u v) (w : V) : Disjoint (F.U w) F.P := by
  apply Finset.disjoint_left.mpr
  intro c hc hp
  rcases mem_union.mp hc with hu | hl
  · exact Finset.disjoint_left.mp F.PC hp (F.UB_sub w hu)
  · rcases F.UL_mem.mp hl with h | h
    · exact F.xLow (h.1 ▸ (mem_sdiff.mp hp).1)
    · exact F.zLow (h.1 ▸ (mem_sdiff.mp hp).1)

theorem U_sub (F : Max35Frame u v) (w : V) : F.U w⊆F.D w := by
  intro c hc
  rcases mem_union.mp hc with hu | hl
  · rcases F.UB_mem.mp hu with h | h
    · have ⟨_,he⟩ := u.mark_mem h.1
      refine mem_sdiff.mpr ⟨he.symm ▸ mem_cutNbrs.mpr (mem_cutNbrs.mp
        (u.good_neighbor h.2).2.1).symm,fun hB => ?_⟩
      rcases F.B_mem.mp hB with hB | hB
      · exact Finset.disjoint_left.mp u.good_bad_disjoint h.2 hB.2
      · exact Finset.disjoint_left.mp F.centers_disjoint h.1 hB.1
    · have ⟨_,he⟩ := v.mark_mem h.1
      refine mem_sdiff.mpr ⟨he.symm ▸ mem_cutNbrs.mpr (mem_cutNbrs.mp
        (v.good_neighbor h.2).2.1).symm,fun hB => ?_⟩
      rcases F.B_mem.mp hB with hB | hB
      · exact Finset.disjoint_left.mp F.centers_disjoint hB.1 h.1
      · exact Finset.disjoint_left.mp v.good_bad_disjoint h.2 hB.2
  · rcases F.UL_mem.mp hl with hh | hh
    · rw [hh.1]
      exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hh.2).symm,
        fun h => F.nxC ((F.B_sub w).1 h)⟩
    · rw [hh.1]
      exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hh.2).symm,
        fun h => F.nzC ((F.B_sub w).1 h)⟩

theorem B_card (F : Max35Frame u v) (w : V) :
    (F.B w).card=(if u.status w=2 then 1 else 0)+(if v.status w=2 then 1 else 0) := by
  have hU (hw : w∈u.bad) : u.marks={u.c} := by simp [Max35Cone.marks,(u.bad_neighbor hw).1]
  have hV (hw : w∈v.bad) : v.marks={v.c} := by simp [Max35Cone.marks,(v.bad_neighbor hw).1]
  have hExc := u.bad_exclusive v F.compat w
  by_cases hU' : w∈u.bad <;> by_cases hV' : w∈v.bad
  · exact (hExc ⟨(u.bad_iff _).mpr hU',(v.bad_iff _).mpr hV'⟩).elim
  all_goals simp [B,hU',hV',hU,hV,u.bad_iff,v.bad_iff]

theorem U_card (F : Max35Frame u v) (w : V) :
    (F.U w).card=max35Known (u.status w) (v.status w)
      (decide (w∈cutNbrs G F.x)) (decide (w∈cutNbrs G F.z)) := by
  have hU (hw : w∈u.good) : u.marks={u.c} := by simp [Max35Cone.marks,(u.good_neighbor hw).1]
  have hV (hw : w∈v.good) : v.marks={v.c} := by simp [Max35Cone.marks,(v.good_neighbor hw).1]
  have hDL : Disjoint (F.UB w) (F.UL w) := Finset.disjoint_left.mpr (by
    intro c hc hL
    rcases F.UL_mem.mp hL with h | h
    · exact F.nxC (h.1 ▸ F.UB_sub w hc)
    · exact F.nzC (h.1 ▸ F.UB_sub w hc))
  have hB : (F.UB w).card=(if w∈u.good then 1 else 0)+(if w∈v.good then 1 else 0) := by
    unfold UB
    by_cases hu : w∈u.good <;> by_cases hv : w∈v.good
    · rw [if_pos hu,if_pos hv,card_union_of_disjoint F.centers_disjoint]
      simp [hu,hv,hU,hV]
    all_goals simp [hu,hv,hU,hV]
  have hL : (F.UL w).card=(if w∈cutNbrs G F.x then 1 else 0)+(if w∈cutNbrs G F.z then 1 else 0) := by
    unfold UL
    by_cases hx : w∈cutNbrs G F.x <;> by_cases hz : w∈cutNbrs G F.z <;> simp [hx,hz,F.zx.symm]
  rw [U,card_union_of_disjoint hDL,hB,hL]
  simp only [max35Known,u.good_iff,v.good_iff,decide_eq_true_eq]
  omega

end Max35Frame
end Wowii384b.Kernel

