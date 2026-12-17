import T31Frame
import CapSaturatedBlockers34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {extra : Bool} {d : T31Profile G extra} {r : H31Case}
variable {u : T31Cone G d r.a}
namespace T31Frame

theorem unsafe_member (F : T31Frame u) {w c : V} (h : c∈unsafeMarked G F.C w) :
    c=u.c ∧ u.status w=2 := by
  obtain ⟨hM,hF⟩ := mem_filter.mp h
  obtain ⟨hN,hC⟩ := mem_inter.mp hM
  obtain ⟨ha,rfl⟩ := F.mark_mem hC
  have hwN : w∈cutNbrs G u.c := mem_cutNbrs.mpr (mem_cutNbrs.mp hN).symm
  have hh := card_pos.mpr hF
  rw [capBlockers_card G u.c w hwN] at hh
  obtain ⟨A,hA⟩ := card_pos.mp hh
  obtain ⟨hM,hA⟩ := mem_filter.mp hA
  refine ⟨rfl,(u.bad_iff _).mpr ?_⟩
  rw [T31Cone.bad,if_neg ha]
  exact mem_biUnion.mpr ⟨A,hM,hA⟩

theorem bad_single (F : T31Frame u) (w : V) (h : u.status w=2) :
    unsafeMarked G F.C w={u.c} ∧ u.c∈F.C ∧ (capBlockers G u.c w).card=1 := by
  obtain ⟨ha,hN,hB⟩ := u.active_bad_neighbor w ((u.bad_iff _).mp h)
  have hc := F.mark_present ha
  have hpos := capBlockers_card_pos_of_bad G u.c w hB
  have hm : u.c∈unsafeMarked G F.C w :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hN).symm,hc⟩,card_pos.mp hpos⟩
  have hle : (capBlockers G u.c w).card≤(capMissingPairs G u.c).card := by
    rw [capBlockers_card G u.c w hN]
    exact card_le_card (filter_subset _ _)
  have hQ : ∀ a : Fin 8, max35Defect a≤1 := by decide +kernel
  have hUpper := (hle.trans (u.defect ha)).trans (hQ r.a)
  exact ⟨Subset.antisymm (fun v hv=>mem_singleton.mpr (F.unsafe_member hv).1)
    (singleton_subset_iff.mpr hm),hc,by omega⟩

theorem unsafe_card (F : T31Frame u) (w : V) :
    (unsafeMarked G F.C w).card=if u.status w=2 then 1 else 0 := by
  split
  · rw [(F.bad_single w ‹_›).1,card_singleton]
  · apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun _ h=>‹u.status w≠2› (F.unsafe_member h).2

theorem known_bound (F : T31Frame u) (w : V) :
    t31Known (u.status w) (F.leaf w)≤(fixedNeighbors G F.P F.C w).card := by
  have hG (h : u.status w=1) : u.c∈fixedNeighbors G F.P F.C w := by
    obtain ⟨ha,hN,_⟩ := u.active_good_neighbor w ((u.good_iff _).mp h)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hN).symm,
      fun hh=>by have := (F.unsafe_member hh).2; omega⟩,
      fun hP=>(mem_sdiff.mp hP).2 (F.mark_present ha)⟩
  have hZ (h : F.leaf w=true) : F.z∈fixedNeighbors G F.P F.C w := by
    have hN : w∈cutNbrs G F.z := of_decide_eq_true h
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hN).symm,
      fun hU=>F.zLow ((F.unsafe_member hU).1.symm ▸ u.high)⟩,fun hP=>F.zLow (mem_sdiff.mp hP).1⟩
  by_cases h1 : u.status w=1 <;> by_cases hz : F.leaf w=true
  · simp only [t31Known,h1,hz,if_true]
    have hNe : u.c≠F.z := fun h=>F.zLow (h ▸ u.high)
    have hs : {u.c,F.z}⊆fixedNeighbors G F.P F.C w :=
      insert_subset_iff.mpr ⟨hG h1,singleton_subset_iff.mpr (hZ hz)⟩
    simpa [card_insert_of_notMem (show u.c∉({F.z}:Finset V) by simpa using hNe)] using card_le_card hs
  · simp [t31Known,h1,hz]
    exact ⟨_,hG h1⟩
  · simp [t31Known,h1,hz]
    exact ⟨_,hZ hz⟩
  · simp [t31Known,h1,hz]

end T31Frame
end Wowii384b.Kernel

