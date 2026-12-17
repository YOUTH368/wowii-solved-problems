import ActualLow32
import MultiLowRank34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Low32Shape
variable {G : SimpleGraph V} (F : Low32Shape G)

theorem low_rank_lower (w : V) (r : ℕ) (hr : r≤triangleCount G w)
    (hr52 : r<52) :
    h32LowDegree r (h32X (F.lowSingleCount w) false) (if F.leafSupport w then 1 else 0)≤
      (cutNbrs G w).card := by
  classical
  let L := (highVertices G)ᶜ∩cutNbrs G w
  let K := ({F.x}:Finset V)∩cutNbrs G w
  let b := h32X (F.lowSingleCount w) false
  let z := if F.leafSupport w then 1 else 0
  have hzD : (cutNbrs G F.z).card=1 := by rw [F.zNbrs,card_singleton]
  have hD (v : V) (hv : v∈L) : (cutNbrs G v).card≤2 := by
    rcases (F.low_outside v).mp (mem_compl.mp (mem_inter.mp hv).1) with rfl | rfl
    · rw [hzD]; decide
    · rw [F.xDeg]
  have hLF : (L.filter (fun v=>(cutNbrs G v).card=2))=K := by
    ext v
    constructor
    · intro hv
      obtain ⟨hL,h2⟩ := mem_filter.mp hv
      obtain ⟨hH,hN⟩ := mem_inter.mp hL
      refine mem_inter.mpr ⟨?_,hN⟩
      rcases (F.low_outside v).mp (mem_compl.mp hH) with rfl | rfl
      · omega
      · exact mem_singleton_self _
    · intro hv
      obtain ⟨hK,hN⟩ := mem_inter.mp hv
      have he := mem_singleton.mp hK
      subst v
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_compl.mpr F.xLow,hN⟩,F.xDeg⟩
  have hK : K.card=b := (F.positive_neighbors_count w).trans (by simp [b,h32X,h31X])
  have hLC : L.card=b+z := by
    have hLD : Disjoint (({F.z}:Finset V)∩cutNbrs G w) K := by
      apply Finset.disjoint_left.mpr
      intro v hv hh
      have he := mem_singleton.mp (mem_inter.mp hv).1
      have hj := (mem_inter.mp hh).1
      simp [he,F.zx] at hj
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
  change h32LowDegree r b z≤_
  unfold h32LowDegree
  by_cases h0 : r≤b
  · simpa only [if_pos h0,Nat.add_zero] using hLD
  · by_cases h1 : r=b+1
    · simpa only [if_neg h0,if_pos h1] using h.1 (by omega)
    · simpa only [if_neg h0,if_neg h1] using h.2 (by omega)

end Low32Shape
end Wowii384b.Kernel

