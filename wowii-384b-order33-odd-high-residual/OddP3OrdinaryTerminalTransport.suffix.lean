/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a degree-four neighborhood with five edges and known sole absent
pair {a,b}, each of the other two neighbors has graph degree at least four. -/
theorem odd_p3_saturated_neighbor_degree_ge_four
    (G : SimpleGraph V) {x a b v : V}
    (hd : (cutNbrs G x).card=4) (hτ : triangleCount G x=5)
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a≠b) (hNo : ¬G.Adj a b)
    (hv : G.Adj x v) (hva : v≠a) (hvb : v≠b) :
    4≤(cutNbrs G v).card := by
  classical
  let N := cutNbrs G x
  have hvN : v∈N := mem_cutNbrs.mpr hv
  have hxN : x∉N := fun he=>(mem_cutNbrs.mp he).ne rfl
  have hSub : insert x (N.erase v) ⊆ cutNbrs G v := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact mem_cutNbrs.mpr hv.symm
    · obtain ⟨hne,hqN⟩ := mem_erase.mp hq
      have hPair : ({v,q}:Finset V)≠{a,b} := by
        intro he
        have ht : v∈({a,b}:Finset V) := he ▸ mem_insert_self _ _
        exact ((by simpa only [mem_insert,mem_singleton] using ht) : v=a∨v=b).elim hva hvb
      exact mem_cutNbrs.mpr (adjacent_of_degree_four_single_nonedge_saturated G hd hτ
        ha hb hab hNo hv (mem_cutNbrs.mp hqN) hne.symm hPair)
  have hC := card_le_card hSub
  rw [card_insert_of_notMem (fun he=>hxN (mem_erase.mp he).2),card_erase_of_mem hvN] at hC
  change (cutNbrs G x).card-1+1≤_ at hC
  rw [hd] at hC
  exact hC

/-- If a mobile leaf has rank 5 and a known missing pair between its
central neighbor and one other neighbor, the center's two non-mobile
neighbors cannot have degree three. -/
theorem odd_p3_saturated_leaf_forces_center_support_degree
    (G : SimpleGraph V) {t x y q r : V}
    (ht : (cutNbrs G t).card=4) (hx : (cutNbrs G x).card=4)
    (hτ : triangleCount G x=5) (hxt : G.Adj x t) (hyt : G.Adj y t)
    (hxy : ¬G.Adj x y) (hxyNe : x≠y)
    (hxq : G.Adj x q) (hqt : q≠t) (hNo : ¬G.Adj t q)
    (htr : G.Adj t r) (hrx : r≠x) (hry : r≠y) :
    4≤(cutNbrs G r).card := by
  classical
  let F := cutNbrs G x\{t,q}
  let E := cutNbrs G t\{x,y}
  have hTQ : ({t,q}:Finset V) ⊆ cutNbrs G x :=
    insert_subset_iff.mpr ⟨mem_cutNbrs.mpr hxt,singleton_subset_iff.mpr (mem_cutNbrs.mpr hxq)⟩
  have hXY : ({x,y}:Finset V) ⊆ cutNbrs G t :=
    insert_subset_iff.mpr ⟨mem_cutNbrs.mpr hxt.symm,singleton_subset_iff.mpr (mem_cutNbrs.mpr hyt.symm)⟩
  have hFc : F.card=2 := by
    change (cutNbrs G x\{t,q}).card=_
    rw [card_sdiff_of_subset hTQ,hx,card_pair hqt.symm]
  have hEc : E.card=2 := by
    change (cutNbrs G t\{x,y}).card=_
    rw [card_sdiff_of_subset hXY,ht,card_pair hxyNe]
  have hSub : F⊆E := by
    intro v hv
    obtain ⟨hN,hne⟩ := mem_sdiff.mp hv
    have hvT : v≠t := fun he=>hne (he.symm ▸ mem_insert_self _ _)
    have hvQ : v≠q := fun he=>hne (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hPair : ({t,v}:Finset V)≠{t,q} := by
      intro he
      have hV : v∈({t,q}:Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      exact ((by simpa only [mem_insert,mem_singleton] using hV) : v=t∨v=q).elim hvT hvQ
    have hV := adjacent_of_degree_four_single_nonedge_saturated G hx hτ
      hxt hxq hqt.symm hNo hxt (mem_cutNbrs.mp hN) hvT.symm hPair
    refine mem_sdiff.mpr ⟨mem_cutNbrs.mpr hV,?_⟩
    intro he
    have hCases : v=x∨v=y := by simpa only [mem_insert,mem_singleton] using he
    rcases hCases with h|h
    · exact (mem_cutNbrs.mp hN).ne h.symm
    · exact hxy (h ▸ mem_cutNbrs.mp hN)
  have hEq : F=E := eq_of_subset_of_card_le hSub (by rw [hFc,hEc])
  have hrE : r∈E := mem_sdiff.mpr ⟨mem_cutNbrs.mpr htr,by simp [hrx,hry]⟩
  obtain ⟨hN,hn⟩ := mem_sdiff.mp (hEq.symm ▸ hrE)
  exact odd_p3_saturated_neighbor_degree_ge_four G hx hτ hxt hxq hqt.symm hNo
    (mem_cutNbrs.mp hN) (fun he=>hn (he.symm ▸ mem_insert_self _ _))
    (fun he=>hn (he.symm ▸ mem_insert_of_mem (mem_singleton_self _)))

/-- An ordinary fragile can be transported from an interior projected cut
to a terminal cut if it does not neighbor the central mobile t. -/
theorem odd_p3_outside_two_transfers_to_terminal
    (G : SimpleGraph V) (P : Finset V) {t x y r : V}
    (hr : r∈P) (hNo : ¬G.Adj r t)
    (hOld : ((cutNbrs G r)\(P∪{t,x})).card=2)
    (hNew : CanOmit G (P∪{x,y})) :
    ((cutNbrs G r)\(P∪{x,y})).card=2 := by
  have hSub : (cutNbrs G r)\(P∪{x,y}) ⊆ (cutNbrs G r)\(P∪{t,x}) := by
    intro v hv
    obtain ⟨hvN,hvA⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨hvN,?_⟩
    intro hvB
    rcases mem_union.mp hvB with hvP|hvPair
    · exact hvA (mem_union_left _ hvP)
    · have hCase : v=t∨v=x := by simpa only [mem_insert,mem_singleton] using hvPair
      rcases hCase with he|he
      · exact hNo (he ▸ mem_cutNbrs.mp hvN)
      · exact hvA (mem_union_right _ (he.symm ▸ mem_insert_self _ _))
  have hUp := (card_le_card hSub).trans_eq hOld
  obtain ⟨u,v,hu,hv,huv,ha,hb⟩ := hNew r (mem_union_left _ hr)
  have hTwo : 2≤((cutNbrs G r)\(P∪{x,y})).card :=
    one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr ha,hu⟩,
      v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hb,hv⟩,huv⟩
  omega

#print axioms odd_p3_saturated_neighbor_degree_ge_four
#print axioms odd_p3_saturated_leaf_forces_center_support_degree
#print axioms odd_p3_outside_two_transfers_to_terminal
end Wowii384b.Kernel
