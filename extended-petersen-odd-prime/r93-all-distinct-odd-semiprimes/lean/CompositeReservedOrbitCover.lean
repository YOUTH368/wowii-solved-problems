/- SPDX-License-Identifier: MIT -/
import CompositeUnitNormalize

namespace CompositeReservedOrbitCover
open Finset EPGOrbit EPGGeneral CompositeUnitNormalize CompositePairCycles
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- An unordered edge can be classified by its unique orbit direction
and canonical origin, even when a cycle traverses it in reverse. -/
def MixedClass {k : ℕ} (a : V k) (H R : Set (V k)) (e : Sym2 (V k)) : Prop :=
  (∃ x, x∉H ∧ e=orbitEdge 1 x) ∨ (∃ x, x∈R ∧ e=orbitEdge a x)

def ComplementClass {k : ℕ} (a : V k) (H R : Set (V k)) (e : Sym2 (V k)) : Prop :=
  (∃ x, x∈H ∧ e=orbitEdge 1 x) ∨ (∃ x, x∉R ∧ e=orbitEdge a x)

theorem reserved_class_disjoint {k : ℕ} {a : V k}
    (hpos : ({a,1}:Finset (V k))⊆positiveLengths (4*k+1))
    (hne : a≠1) (H R : Set (V k)) (e : Sym2 (V k))
    (hc : MixedClass a H R e) (hd : ComplementClass a H R e) : False := by
  have hno : NoOpposite ({a,1}:Finset (V k)) := by
    intro d hd hn
    exact positiveLengths_noOpposite d (hpos hd) (hpos hn)
  have ha : a∈({a,1}:Finset (V k)) := mem_insert_self _ _
  have h1 : (1:V k)∈({a,1}:Finset (V k)) := by simp
  have han : a≠-a := fun he => hno a ha (he ▸ ha)
  have h1n : (1:V k)≠-1 := fun he => hno 1 h1 (he ▸ h1)
  rcases hc with ⟨x,hx,hxe⟩|⟨x,hx,hxe⟩ <;>
    rcases hd with ⟨y,hy,hye⟩|⟨y,hy,hye⟩
  · have he := (orbitEdge_injective_of_ne_neg h1n) (hxe.symm.trans hye)
    exact hx (he ▸ hy)
  · rcases (orbitEdge_eq_iff _ _ _ _).mp (hxe.symm.trans hye) with h|h
    · exact hne h.2.symm
    · exact hno a ha (h.2 ▸ h1)
  · rcases (orbitEdge_eq_iff _ _ _ _).mp (hxe.symm.trans hye) with h|h
    · exact hne h.2
    · exact hno 1 h1 (h.2 ▸ ha)
  · have he := (orbitEdge_injective_of_ne_neg han) (hxe.symm.trans hye)
    exact hy (he ▸ hx)

theorem mixed_class_mem {k : ℕ} {a : V k} {H R : Set (V k)} {e : Sym2 (V k)}
    (hc : MixedClass a H R e) : e∈edgeCover ({a,1}:Finset (V k)) := by
  rcases hc with ⟨x,_,rfl⟩|⟨x,_,rfl⟩
  · exact mem_biUnion.mpr ⟨1,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  · exact mem_biUnion.mpr ⟨a,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem complement_class_mem {k : ℕ} {a : V k} {H R : Set (V k)} {e : Sym2 (V k)}
    (hd : ComplementClass a H R e) : e∈edgeCover ({a,1}:Finset (V k)) := by
  rcases hd with ⟨x,_,rfl⟩|⟨x,_,rfl⟩
  · exact mem_biUnion.mpr ⟨1,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  · exact mem_biUnion.mpr ⟨a,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

/-- Two cyclic permutations with complementary canonical origin classes
give an actual decomposition of the two direction orbits. -/
theorem pair_from_reserved_classes (k : ℕ) (hk : 0<k) (a : V k)
    (hpos : ({a,1}:Finset (V k))⊆positiveLengths (4*k+1)) (hne : a≠1)
    (H R : Set (V k)) (C D : V k → V k)
    (hc : Function.Bijective C) (hd : Function.Bijective D)
    (hC : ∀ z, MixedClass a H R s(C z,C (z+1)))
    (hD : ∀ z, ComplementClass a H R s(D z,D (z+1))) :
    PairDecomp k a 1 := by
  classical
  have hdis : Disjoint (cyclicOrderCover C) (cyclicOrderCover D) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    obtain ⟨j,_,hj⟩ := mem_image.mp he'
    exact reserved_class_disjoint hpos hne H R e (hi ▸ hC i) (hj ▸ hD j)
  have hsub : cyclicOrderCover C ∪ cyclicOrderCover D ⊆ edgeCover ({a,1}:Finset (V k)) := by
    intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact mixed_class_mem (hC i)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact complement_class_mem (hD j)
  have hno : NoOpposite ({a,1}:Finset (V k)) := by
    intro d hd hn
    exact positiveLengths_noOpposite d (hpos hd) (hpos hn)
  refine ⟨C,D,hc,hd,hdis,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [card_edgeCover _ hno,card_union_of_disjoint hdis,cyclic_cover_card hk C hc,
    cyclic_cover_card hk D hd,card_insert_of_notMem (by simpa using hne),card_singleton,ZMod.card]
  omega

#print axioms reserved_class_disjoint
#print axioms mixed_class_mem
#print axioms complement_class_mem
#print axioms pair_from_reserved_classes
end CompositeReservedOrbitCover
