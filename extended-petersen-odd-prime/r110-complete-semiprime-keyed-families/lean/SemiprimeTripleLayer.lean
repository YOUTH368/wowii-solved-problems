/- SPDX-License-Identifier: MIT -/
import KeyedTripleMerge
import SemiprimeTripleInventory

namespace SemiprimeTripleLayer
open Finset EPGOrbit EPGGeneral CompositeKeyedLayer KeyedTripleMerge
open SemiprimeTripleBuckets SemiprimeTripleDirections SemiprimeTripleInventory
open CompositeVariablePairGraph
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Arbitrary layer of size k in the folded directions of n=3q,
without the former prime-three capacity restriction. -/
theorem keyed_semiprime_layer (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (X : Finset ℕ) (hX : X⊆Icc 1 (2*k))
    (hcard : X.card=k) (key : ℕ→V k) : KeyedLayer k X key := by
  classical
  by_cases hcap : (threes X).card≤(others X).card
  · exact keyed_layer_of_grouping k (by omega) X hX
      (no_overload_grouping k q X hq hq7 hn hX hcard hcap) key
  have hover : (others X).card < (threes X).card := by omega
  obtain ⟨A,D,U,hA,hD,hU,hAc,hDc,hUc,hres⟩ :=
    overload_buckets k q X hq.pos hn hX hcard hover
  let L := threes X\(A∪D)
  let R := others X\U
  have hT : threes X⊆X := filter_subset _ _
  have hO : others X⊆X := filter_subset _ _
  have hTU : Disjoint (threes X) (others X) := by
    apply disjoint_left.mpr
    intro a ht ho
    exact (mem_filter.mp ho).2 (mem_filter.mp ht).2
  have hD' : D⊆threes X := hD.trans sdiff_subset
  have hU' : U⊆others X := hU.trans (filter_subset _ _)
  have hL : L⊆threes X := sdiff_subset
  have hR : R⊆others X := sdiff_subset
  have hAD : Disjoint A D := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (hD hy)).2 hx
  have hUA : Disjoint U A := Disjoint.mono hU' hA hTU.symm
  have hUD : Disjoint U D := Disjoint.mono hU' hD' hTU.symm
  have hLR : Disjoint L R := Disjoint.mono hL hR hTU
  have htri := keyed_triple_buckets k (by omega) U A D
    (hU'.trans (hO.trans hX)) (hA.trans (hT.trans hX)) (hD'.trans (hT.trans hX))
    hUA hUD hAD (hUc) (hUc.trans hDc.symm)
    (fun a ha=>true_unit k q a hq hn (mem_filter.mp (mem_filter.mp (hU ha)).1).2
      (mem_filter.mp (hU ha)).2)
    (fun a ha=>gcd_three k q a hq hn (hX (hT (hA ha))) (mem_filter.mp (hA ha)).2)
    (fun a ha=>gcd_three k q a hq hn (hX (hT (hD' ha))) (mem_filter.mp (hD' ha)).2) key
  have hpairs := keyed_pair_buckets k (by omega) L R
    (hL.trans (hT.trans hX)) (hR.trans (hO.trans hX))
    hLR hres
    (fun a ha b hb=>threes_others_coprime k q a b hq hn (hX (hT (hL ha)))
      (mem_filter.mp (hL ha)).2 (mem_filter.mp (hR hb)).2) key
  have hdis : Disjoint (U∪A∪D) (L∪R) := by
    apply disjoint_left.mpr
    intro a ha hb
    simp only [mem_union] at ha hb
    rcases ha with (hu|ha)|hd <;> rcases hb with hl|hr
    · exact disjoint_left.mp hTU (hL hl) (hU' hu)
    · exact (mem_sdiff.mp hr).2 hu
    · exact (mem_sdiff.mp hl).2 (mem_union_left _ ha)
    · exact disjoint_left.mp hTU (hA ha) (hR hr)
    · exact (mem_sdiff.mp hl).2 (mem_union_right _ hd)
    · exact disjoint_left.mp hTU (hD' hd) (hR hr)
  have hmerge := keyed_union key
    (union_subset (union_subset (hU'.trans (hO.trans hX)) (hA.trans (hT.trans hX))) (hD'.trans (hT.trans hX)))
    (union_subset (hL.trans (hT.trans hX)) (hR.trans (hO.trans hX))) hdis htri hpairs
  have hcover : (U∪A∪D)∪(L∪R)=X := by
    ext a
    simp only [mem_union]
    constructor
    · rintro (((hu|ha)|hd)|(hl|hr))
      · exact hO (hU' hu)
      · exact hT (hA ha)
      · exact hT (hD' hd)
      · exact hT (hL hl)
      · exact hO (hR hr)
    · intro ha
      by_cases h3 : 3∣a
      · have ht : a∈threes X := mem_filter.mpr ⟨ha,h3⟩
        by_cases had : a∈A∪D
        · rcases mem_union.mp had with h|h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨ht,had⟩))
      · have ho : a∈others X := mem_filter.mpr ⟨ha,h3⟩
        by_cases hu : a∈U
        · exact Or.inl (Or.inl (Or.inl hu))
        · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨ho,hu⟩))
  rwa [hcover] at hmerge

#print axioms keyed_semiprime_layer
end SemiprimeTripleLayer
