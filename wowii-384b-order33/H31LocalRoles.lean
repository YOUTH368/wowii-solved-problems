import H31Frame
import CapSaturatedBlockers34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H31Profile G} {a b : Fin 8}
variable {u : H31Cone G d a} {v : H31Cone G d b}
namespace H31Frame

noncomputable def goodMarks (_F : H31Frame u v) (w : V) : Finset V :=
  (if w∈u.good then u.marks else ∅)∪(if w∈v.good then v.marks else ∅)

noncomputable def badMarks (_F : H31Frame u v) (w : V) : Finset V :=
  (if w∈u.bad then u.marks else ∅)∪(if w∈v.bad then v.marks else ∅)

theorem goodMarks_mem (F : H31Frame u v) {w c : V} :
    c∈F.goodMarks w ↔ (c∈u.marks ∧ w∈u.good) ∨ (c∈v.marks ∧ w∈v.good) := by
  by_cases hu : w∈u.good <;> by_cases hv : w∈v.good <;> simp [goodMarks,hu,hv]

theorem badMarks_mem (F : H31Frame u v) {w c : V} :
    c∈F.badMarks w ↔ (c∈u.marks ∧ w∈u.bad) ∨ (c∈v.marks ∧ w∈v.bad) := by
  by_cases hu : w∈u.bad <;> by_cases hv : w∈v.bad <;> simp [badMarks,hu,hv]

theorem goodMarks_sub (F : H31Frame u v) (w : V) : F.goodMarks w⊆F.C := fun _ h =>
  F.mem_C.mpr ((F.goodMarks_mem.mp h).imp And.left And.left)

theorem good_bad_sets_disjoint (F : H31Frame u v) (w : V) : Disjoint (F.goodMarks w) (F.badMarks w) := by
  apply Finset.disjoint_left.mpr
  intro c hg hb
  rcases F.goodMarks_mem.mp hg with hu | hv
  · rcases F.badMarks_mem.mp hb with hu' | hv'
    · exact Finset.disjoint_left.mp u.good_bad_disjoint hu.2 hu'.2
    · exact Finset.disjoint_left.mp F.centers_disjoint hu.1 hv'.1
  · rcases F.badMarks_mem.mp hb with hu' | hv'
    · exact Finset.disjoint_left.mp F.centers_disjoint hu'.1 hv.1
    · exact Finset.disjoint_left.mp v.good_bad_disjoint hv.2 hv'.2

theorem unsafe_eq_badMarks (F : H31Frame u v) (w : V) : unsafeMarked G F.C w=F.badMarks w := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨hM,hF⟩ := mem_filter.mp hc
    obtain ⟨hN,hC⟩ := mem_inter.mp hM
    have hwN : w∈cutNbrs G c := mem_cutNbrs.mpr (mem_cutNbrs.mp hN).symm
    have hh := card_pos.mpr hF
    rw [capBlockers_card G c w hwN] at hh
    obtain ⟨A,hA⟩ := card_pos.mp hh
    obtain ⟨hM,hwA⟩ := mem_filter.mp hA
    have hwB : w∈capBadVertices G c := mem_biUnion.mpr ⟨A,hM,hwA⟩
    apply F.badMarks_mem.mpr
    rcases F.mem_C.mp hC with hu | hv
    · obtain ⟨ha,he⟩ := u.mark_mem hu
      exact Or.inl ⟨hu,by rw [H31Cone.bad,if_neg ha]; exact he ▸ hwB⟩
    · obtain ⟨hb,he⟩ := v.mark_mem hv
      exact Or.inr ⟨hv,by rw [H31Cone.bad,if_neg hb]; exact he ▸ hwB⟩
  · intro hc
    apply mem_filter.mpr
    rcases F.badMarks_mem.mp hc with hu | hv
    · have he := (u.mark_mem hu.1).2
      have hw := u.bad_neighbor hu.2
      exact ⟨mem_inter.mpr ⟨he.symm ▸ mem_cutNbrs.mpr (mem_cutNbrs.mp hw.2.1).symm,
        F.mem_C.mpr (Or.inl hu.1)⟩,he.symm ▸ card_pos.mp (capBlockers_card_pos_of_bad G u.c w hw.2.2)⟩
    · have he := (v.mark_mem hv.1).2
      have hw := v.bad_neighbor hv.2
      exact ⟨mem_inter.mpr ⟨he.symm ▸ mem_cutNbrs.mpr (mem_cutNbrs.mp hw.2.1).symm,
        F.mem_C.mpr (Or.inr hv.1)⟩,he.symm ▸ card_pos.mp (capBlockers_card_pos_of_bad G v.c w hw.2.2)⟩

theorem usable_goodMarks (F : H31Frame u v) {w c : V} :
    c∈usableNeighbors G F.C w∩F.C ↔ c∈F.goodMarks w := by
  constructor
  · intro h
    obtain ⟨hD,hC⟩ := mem_inter.mp h
    obtain ⟨hN,hB⟩ := mem_sdiff.mp hD
    rw [F.unsafe_eq_badMarks] at hB
    rcases F.mem_C.mp hC with hu | hv
    · obtain ⟨ha,he⟩ := u.mark_mem hu
      have hw := mem_cutNbrs.mpr (mem_cutNbrs.mp (he ▸ hN)).symm
      rcases u.status_neighbor ha hw with hg | hb
      · exact F.goodMarks_mem.mpr (Or.inl ⟨hu,(u.good_iff _).mp hg⟩)
      · exact (hB (F.badMarks_mem.mpr (Or.inl ⟨hu,(u.bad_iff _).mp hb⟩))).elim
    · obtain ⟨ha,he⟩ := v.mark_mem hv
      have hw := mem_cutNbrs.mpr (mem_cutNbrs.mp (he ▸ hN)).symm
      rcases v.status_neighbor ha hw with hg | hb
      · exact F.goodMarks_mem.mpr (Or.inr ⟨hv,(v.good_iff _).mp hg⟩)
      · exact (hB (F.badMarks_mem.mpr (Or.inr ⟨hv,(v.bad_iff _).mp hb⟩))).elim
  · intro h
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,F.goodMarks_sub _ h⟩
    · rcases F.goodMarks_mem.mp h with hu | hv
      · rw [(u.mark_mem hu.1).2]
        exact mem_cutNbrs.mpr (mem_cutNbrs.mp (u.good_neighbor hu.2).2.1).symm
      · rw [(v.mark_mem hv.1).2]
        exact mem_cutNbrs.mpr (mem_cutNbrs.mp (v.good_neighbor hv.2).2.1).symm
    · rw [F.unsafe_eq_badMarks]
      exact fun hB => Finset.disjoint_left.mp (F.good_bad_sets_disjoint w) h hB

theorem fixedNeighbors_partition (F : H31Frame u v) (w : V) :
    fixedNeighbors G F.P F.C w=F.goodMarks w∪((highVertices G)ᶜ∩cutNbrs G w) := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨hD,hP⟩ := mem_sdiff.mp hc
    by_cases hH : c∈highVertices G
    · have hC : c∈F.C := by by_contra h; exact hP (mem_sdiff.mpr ⟨hH,h⟩)
      exact mem_union_left _ (F.usable_goodMarks.mp (mem_inter.mpr ⟨hD,hC⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_compl.mpr hH,(mem_sdiff.mp hD).1⟩)
  · intro h
    rcases mem_union.mp h with hg | hl
    · obtain ⟨hD,hC⟩ := mem_inter.mp (F.usable_goodMarks.mpr hg)
      exact mem_sdiff.mpr ⟨hD,fun hP=>Finset.disjoint_left.mp F.PC hP hC⟩
    · obtain ⟨hH,hN⟩ := mem_inter.mp hl
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hN,fun h => (mem_compl.mp hH)
        (F.C_high (mem_inter.mp (mem_filter.mp h).1).2)⟩,fun h => (mem_compl.mp hH) (mem_sdiff.mp h).1⟩

theorem goodMarks_card (F : H31Frame u v) (w : V) :
    (F.goodMarks w).card=(if u.status w=1 then 1 else 0)+(if v.status w=1 then 1 else 0) := by
  have hU (hw : w∈u.good) : u.marks={u.c} := by simp [H31Cone.marks,(u.good_neighbor hw).1]
  have hV (hw : w∈v.good) : v.marks={v.c} := by simp [H31Cone.marks,(v.good_neighbor hw).1]
  unfold goodMarks
  by_cases hu : w∈u.good <;> by_cases hv : w∈v.good
  · rw [if_pos hu,if_pos hv,card_union_of_disjoint F.centers_disjoint]
    simp [hu,hv,hU,hV,u.good_iff,v.good_iff]
  all_goals simp [hu,hv,hU,hV,u.good_iff,v.good_iff]

theorem badMarks_card (F : H31Frame u v) (w : V) :
    (F.badMarks w).card=(if u.status w=2 then 1 else 0)+(if v.status w=2 then 1 else 0) := by
  have hU (hw : w∈u.bad) : u.marks={u.c} := by simp [H31Cone.marks,(u.bad_neighbor hw).1]
  have hV (hw : w∈v.bad) : v.marks={v.c} := by simp [H31Cone.marks,(v.bad_neighbor hw).1]
  have hExc := u.bad_exclusive v F.compat w
  by_cases hu : w∈u.bad <;> by_cases hv : w∈v.bad
  · exact (hExc ⟨(u.bad_iff _).mpr hu,(v.bad_iff _).mpr hv⟩).elim
  all_goals simp [badMarks,hu,hv,hU,hV,u.bad_iff,v.bad_iff]

theorem fixed_card (F : H31Frame u v) (w : V) (hw : w∈F.P) :
    (fixedNeighbors G F.P F.C w).card=h31Known (u.status w) (v.status w)
      (F.low.lowSingleCount w) (F.low.lowPairSupport w) (F.low.leafSupport w) := by
  have hGD : Disjoint (F.goodMarks w) ((highVertices G)ᶜ∩cutNbrs G w) :=
    Finset.disjoint_left.mpr (fun _ h h' => (mem_compl.mp (mem_inter.mp h').1) (F.C_high (F.goodMarks_sub w h)))
  have hLD : Disjoint (({F.low.z}:Finset V)∩cutNbrs G w)
      (({F.low.x,F.low.y}:Finset V)∩cutNbrs G w) := by
    apply Finset.disjoint_left.mpr
    intro z hz hh
    have he := mem_singleton.mp (mem_inter.mp hz).1
    have hj := (mem_inter.mp hh).1
    simp [he,F.low.zx,F.low.zy] at hj
  have hLow : ((highVertices G)ᶜ∩cutNbrs G w).card =
      (if w∈cutNbrs G F.low.z then 1 else 0)+h31X (F.low.lowSingleCount w) (F.low.lowPairSupport w) := by
    rw [F.low.low,←singleton_union,union_inter_distrib_right,card_union_of_disjoint hLD,
      F.low.positive_neighbors_count w (mem_sdiff.mp hw).1]
    have hZ : F.low.z∈cutNbrs G w ↔ w∈cutNbrs G F.low.z :=
      ⟨fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm,fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm⟩
    by_cases h : F.low.z∈cutNbrs G w <;> simp [singleton_inter_of_mem,singleton_inter_of_notMem,←hZ,h]
  rw [fixedNeighbors_partition,card_union_of_disjoint hGD,goodMarks_card,hLow]
  simp only [h31Known,Low31Shape.leafSupport,decide_eq_true_eq]
  omega

end H31Frame
end Wowii384b.Kernel

