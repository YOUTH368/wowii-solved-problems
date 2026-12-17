import H31LowSlots
import MultiLowRank34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Low31Shape
variable {G : SimpleGraph V} (F : Low31Shape G)

theorem low_rank_lower (w : V) (hw : w∈highVertices G) (r : ℕ) (hr : r≤triangleCount G w)
    (hr52 : r<52) :
    h31LowDegree r (h31X (F.lowSingleCount w) (F.lowPairSupport w)) (if F.leafSupport w then 1 else 0)≤
      (cutNbrs G w).card := by
  classical
  let L := (highVertices G)ᶜ∩cutNbrs G w
  let K := ({F.x,F.y}:Finset V)∩cutNbrs G w
  let b := h31X (F.lowSingleCount w) (F.lowPairSupport w)
  let z := if F.leafSupport w then 1 else 0
  have hzD : (cutNbrs G F.z).card=1 := by rw [F.zNbrs,card_singleton]
  have hD (v : V) (hv : v∈L) : (cutNbrs G v).card≤2 := by
    rcases (F.low_outside v).mp (mem_compl.mp (mem_inter.mp hv).1) with rfl | rfl | rfl
    · rw [hzD]; decide
    · rw [F.xDeg]
    · rw [F.yDeg]
  have hLF : (L.filter (fun v=>(cutNbrs G v).card=2))=K := by
    ext v
    constructor
    · intro hv
      obtain ⟨hL,h2⟩ := mem_filter.mp hv
      obtain ⟨hH,hN⟩ := mem_inter.mp hL
      refine mem_inter.mpr ⟨?_,hN⟩
      rcases (F.low_outside v).mp (mem_compl.mp hH) with rfl | rfl | rfl
      · omega
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    · intro hv
      obtain ⟨hK,hN⟩ := mem_inter.mp hv
      rcases mem_insert.mp hK with rfl | he
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_compl.mpr F.xLow,hN⟩,F.xDeg⟩
      · have he' := mem_singleton.mp he
        subst v
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_compl.mpr F.yLow,hN⟩,F.yDeg⟩
  have hK : K.card=b := F.positive_neighbors_count w hw
  have hLC : L.card=b+z := by
    have hLD : Disjoint (({F.z}:Finset V)∩cutNbrs G w) K := by
      apply Finset.disjoint_left.mpr
      intro v hv hh
      have he := mem_singleton.mp (mem_inter.mp hv).1
      have hj := (mem_inter.mp hh).1
      simp [he,F.zx,F.zy] at hj
    change ((highVertices G)ᶜ∩cutNbrs G w).card=b+z
    rw [F.low,←singleton_union,union_inter_distrib_right,card_union_of_disjoint hLD,hK]
    have hZ : F.z∈cutNbrs G w ↔ w∈cutNbrs G F.z :=
      ⟨fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm,fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm⟩
    dsimp only [z,leafSupport]
    by_cases h : F.z∈cutNbrs G w <;> simp [singleton_inter_of_mem,singleton_inter_of_notMem,←hZ,h,add_comm]
  have h := low_neighbors_rank_degree G w L r inter_subset_right hD hr hr52
  dsimp only at h
  rw [hLF,hK,hLC] at h
  have hLD : L.card≤(cutNbrs G w).card := card_le_card inter_subset_right
  rw [hLC] at hLD
  change h31LowDegree r b z≤_
  unfold h31LowDegree
  by_cases h0 : r≤b
  · simpa only [if_pos h0,Nat.add_zero] using hLD
  · by_cases h1 : r=b+1
    · simpa only [if_neg h0,if_pos h1] using h.1 (by omega)
    · simpa only [if_neg h0,if_neg h1] using h.2 (by omega)

end Low31Shape
end Wowii384b.Kernel

