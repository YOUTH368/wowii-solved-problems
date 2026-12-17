import H31ExactRank

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H31Profile G} {r : H31Case}
variable {u : H31Cone G d r.a} {v : H31Cone G d r.b}

namespace H31Cone
variable {a : Fin 8}

noncomputable def activeNbrs (s : H31Cone G d a) : Finset V :=
  if a=0 then ∅ else cutNbrs G s.c

theorem activeNbrs_card (s : H31Cone G d a) : s.activeNbrs.card=max35Deg a := by
  by_cases ha : a=0
  · subst a; simp [activeNbrs,max35Deg]
  · simp [activeNbrs,ha,s.degree ha]

theorem activeNbrs_iff (s : H31Cone G d a) (w : V) : s.status w≠0 ↔ w∈s.activeNbrs := by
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

theorem activeNbrs_pool (F : H31Frame u v) (s : H31Cone G d a)
    (hMark : s.marks⊆F.C) : s.activeNbrs⊆F.P := by
  by_cases ha : a=0
  · simp [activeNbrs,ha]
  · rw [activeNbrs,if_neg ha]
    exact F.center_neighbors (hMark (s.present ha))

theorem bad_pool (F : H31Frame u v) (s : H31Cone G d a) (hMark : s.marks⊆F.C) :
    s.bad⊆F.P := by
  intro w hw
  have hW := s.bad_neighbor hw
  exact F.center_neighbors (hMark (s.present hW.1)) hW.2.1

end H31Cone

namespace H31Frame

noncomputable def singletonRoleX (F : H31Frame u v) : Finset V :=
  if F.low.pair then ∅ else cutNbrs G F.low.x

noncomputable def singletonRoleY (F : H31Frame u v) : Finset V :=
  if F.low.pair then ∅ else cutNbrs G F.low.y

noncomputable def pairRole (F : H31Frame u v) : Finset V :=
  if F.low.pair then F.P∩cutNbrs G F.low.x else ∅

theorem singletonRoleX_sub (F : H31Frame u v) : F.singletonRoleX⊆F.P := by
  unfold singletonRoleX
  by_cases h : F.low.pair=true
  · simp [h]
  · rw [if_neg h]
    have hE := F.low.edges
    rw [if_neg h] at hE
    exact fun _ hN => F.high_low_neighbors F.low.xLow (hE.1 hN) hN

theorem singletonRoleY_sub (F : H31Frame u v) : F.singletonRoleY⊆F.P := by
  unfold singletonRoleY
  by_cases h : F.low.pair=true
  · simp [h]
  · rw [if_neg h]
    have hE := F.low.edges
    rw [if_neg h] at hE
    exact fun _ hN => F.high_low_neighbors F.low.yLow (hE.2 hN) hN

theorem pairRole_sub (F : H31Frame u v) : F.pairRole⊆F.P := by
  unfold pairRole
  split <;> first | exact inter_subset_left | simp

theorem leafRole_sub (F : H31Frame u v) : cutNbrs G F.low.z⊆F.P :=
  fun _ hN => F.high_low_neighbors F.low.zLow (singleton_subset_iff.mpr F.low.lHigh (F.low.zNbrs ▸ hN)) hN

theorem singletonRoleX_card (F : H31Frame u v) :
    F.singletonRoleX.card=if F.low.pair then 0 else 2 := by
  unfold singletonRoleX
  split <;> simp [F.low.xDeg]

theorem singletonRoleY_card (F : H31Frame u v) :
    F.singletonRoleY.card=if F.low.pair then 0 else 2 := by
  unfold singletonRoleY
  split <;> simp [F.low.yDeg]

theorem pairRole_card (F : H31Frame u v) : F.pairRole.card=if F.low.pair then 1 else 0 := by
  unfold pairRole
  by_cases h : F.low.pair=true
  · rw [if_pos h,if_pos h]
    have hE := F.low.edges
    rw [if_pos h] at hE
    obtain ⟨c,hc,hX,_⟩ := hE
    have hR : F.P∩{F.low.y,c}={c} := by
      ext w
      constructor
      · intro hw
        rcases mem_insert.mp (mem_inter.mp hw).2 with he | he
        · exact (F.low.yLow (he ▸ (mem_sdiff.mp (mem_inter.mp hw).1).1)).elim
        · exact he
      · intro hw
        have he := mem_singleton.mp hw
        subst w
        have hcN : c∈cutNbrs G F.low.x := hX.symm ▸ mem_insert_of_mem (mem_singleton_self c)
        exact mem_inter.mpr ⟨F.high_low_neighbors F.low.xLow hc hcN,mem_insert_of_mem hw⟩
    rw [hX,hR,card_singleton]
  · simp [h]

theorem pairRole_iff (F : H31Frame u v) {w : V} (hw : w∈F.P) :
    w∈F.pairRole ↔ F.low.lowPairSupport w=true := by
  by_cases hp : F.low.pair=true <;> simp [pairRole,Low31Shape.lowPairSupport,hp,hw]

theorem singletonRole_weight (F : H31Frame u v) (w : V) :
    (if w∈F.singletonRoleX then r.px else 0)+(if w∈F.singletonRoleY then r.px else 0)=
      ((F.low.lowSingleCount w).val:ℤ)*r.px := by
  rw [F.low.low_singleton_weight_count w]
  by_cases hp : F.low.pair=true
  · simp [singletonRoleX,singletonRoleY,hp]
  · by_cases hx : w∈cutNbrs G F.low.x <;> by_cases hy : w∈cutNbrs G F.low.y
    all_goals simp [singletonRoleX,singletonRoleY,hp,hx,hy,two_mul]

end H31Frame
end Wowii384b.Kernel

