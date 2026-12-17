import CapSponsorDegree35

namespace Wowii384b.Kernel
open Finset SimpleGraph

section ImageDefect
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Repeated values in a subset spend the same budget as repeated values globally. -/
theorem image_defect_subset (f : α → β) (A S : Finset α) (h : A⊆S) :
    A.card-(A.image f).card≤S.card-(S.image f).card := by
  have hPart : (S\A)∪A=S := sdiff_union_of_subset h
  have hI : (S.image f).card≤(S\A).card+(A.image f).card := by
    conv_lhs => rw [←hPart,image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  rw [card_sdiff_of_subset h] at hI
  have hAS := card_le_card h
  have hiS := card_image_le (s:=S) (f:=f)
  omega

/-- If the images are disjoint, repeating a value in each of two sets
consumes two units of the common budget, rather than one. -/
theorem image_defect_two_disjoint (f : α → β) (A B S : Finset α) (hA : A⊆S) (hB : B⊆S)
    (hI : Disjoint (A.image f) (B.image f)) :
    (A.card-(A.image f).card)+(B.card-(B.image f).card)≤S.card-(S.image f).card := by
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp hI (mem_image_of_mem f ha) (mem_image_of_mem f hb)
  have h := image_defect_subset f (A∪B) S (union_subset hA hB)
  rw [card_union_of_disjoint hAB,image_union,card_union_of_disjoint hI] at h
  have h1 := card_image_le (s:=A) (f:=f)
  have h2 := card_image_le (s:=B) (f:=f)
  omega

end ImageDefect

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def capLowGood (G : SimpleGraph V) (c : V) : Finset V :=
  ((cutNbrs G c)\capBadVertices G c).filter (fun w => (cutNbrs G w).card≤(cutNbrs G c).card)

noncomputable def capLowBand (G : SimpleGraph V) (c : V) : Finset V :=
  insert c (capLowGood G c)

theorem capLowBand_interval (G : SimpleGraph V) (c : V) :
    (capLowBand G c).image (triangleCount G) ⊆
      Icc (triangleCount G c) ((cutNbrs G c).card.choose 2) := by
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  apply mem_Icc.mpr
  rcases mem_insert.mp hw with rfl | he
  · exact ⟨le_rfl,triangleCount_le_choose_cutNbrs G w⟩
  · obtain ⟨hG,hD⟩ := mem_filter.mp he
    obtain ⟨hN,hNo⟩ := mem_sdiff.mp hG
    have hL := capGoodNeighbor_triangle_lower G c w hN hNo
    rw [capMissingPairs_card] at hL
    have hB := triangleCount_le_choose_cutNbrs G c
    exact ⟨by omega,(triangleCount_le_choose_cutNbrs G w).trans (Nat.choose_le_choose 2 hD)⟩

theorem capLowBand_card (G : SimpleGraph V) (c : V) :
    (capLowBand G c).card=(capLowGood G c).card+1 := by
  apply card_insert_of_notMem
  intro h
  exact G.irrefl (mem_cutNbrs.mp (mem_sdiff.mp (mem_filter.mp h).1).1)

theorem capLowBand_image_card (G : SimpleGraph V) (c : V) :
    ((capLowBand G c).image (triangleCount G)).card≤(capMissingPairs G c).card+1 := by
  have h := card_le_card (capLowBand_interval G c)
  rw [Nat.card_Icc] at h
  rw [capMissingPairs_card]
  have := triangleCount_le_choose_cutNbrs G c
  omega

theorem capLowBand_inside (G : SimpleGraph V) (c : V) :
    capLowBand G c⊆insert c (cutNbrs G c) :=
  insert_subset_insert _ ((filter_subset _ _).trans sdiff_subset)

theorem capGood_low_degree_card_budget (G : SimpleGraph V) (S : Finset V) (c : V)
    (hS : insert c (cutNbrs G c)⊆S) :
    (capLowGood G c).card≤(capMissingPairs G c).card+(S.card-(S.image (triangleCount G)).card) := by
  have h := image_defect_subset (triangleCount G) (capLowBand G c) S ((capLowBand_inside G c).trans hS)
  have hh := capLowBand_image_card G c
  rw [capLowBand_card] at h
  omega

/-- Two separated triangle-count bands share one graph-wide budget for duplicate counts. -/
theorem capGood_low_degree_two_budget (G : SimpleGraph V) (S : Finset V) (c e : V)
    (hC : insert c (cutNbrs G c)⊆S) (hE : insert e (cutNbrs G e)⊆S)
    (hSep : (cutNbrs G c).card.choose 2<triangleCount G e) :
    (capLowGood G c).card+(capLowGood G e).card≤
      (capMissingPairs G c).card+(capMissingPairs G e).card+(S.card-(S.image (triangleCount G)).card) := by
  have hDis : Disjoint ((capLowBand G c).image (triangleCount G)) ((capLowBand G e).image (triangleCount G)) :=
    Finset.disjoint_left.mpr (by
      intro i hc he
      exact (not_lt_of_ge ((mem_Icc.mp (capLowBand_interval G e he)).1.trans
        (mem_Icc.mp (capLowBand_interval G c hc)).2)) hSep)
  have h := image_defect_two_disjoint (triangleCount G) (capLowBand G c) (capLowBand G e) S
    ((capLowBand_inside G c).trans hC) ((capLowBand_inside G e).trans hE) hDis
  rw [capLowBand_card,capLowBand_card] at h
  have hc := capLowBand_image_card G c
  have he := capLowBand_image_card G e
  omega

#print axioms capGood_low_degree_card_budget
#print axioms capGood_low_degree_two_budget
end Wowii384b.Kernel

