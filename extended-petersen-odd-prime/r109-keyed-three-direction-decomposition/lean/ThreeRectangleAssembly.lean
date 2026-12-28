/- SPDX-License-Identifier: MIT -/
import ThreeRectangleKeying

namespace ThreeRectangleAssembly
open Finset EPGOrbit EPGGeneral CompositePairCycles ThreeRectangleKeying
open ThreeRectanglePositions
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Direction 1's rectangle origins assigned to the red and blue factors. -/
def redUnit (B : ℕ) : Finset ℕ := {0,B,B+1,2*B+1}
def blueUnit (B C : ℕ) : Finset ℕ := {1,1+C,B+2,B+2+C}

theorem unit_union (B C : ℕ) : redUnit B ∪ blueUnit B C=unitStarts B C := by
  ext x
  simp only [redUnit,blueUnit,unitStarts,mem_union,mem_insert,mem_singleton]
  tauto

theorem unit_disjoint (B C : ℕ) (hc : 0<C) (hBC : C+3≤B) : Disjoint (redUnit B) (blueUnit B C) := by
  apply disjoint_left.mpr
  intro x hx hy
  simp only [redUnit,blueUnit,mem_insert,mem_singleton] at hx hy
  omega

/-- The actual color of each canonical orbit edge, determined by its direction
and origin. This is a total color function, not a coloring-existence premise. -/
def target (k B C : ℕ) (d x : V k) : ℕ :=
  if d=1 then
    if x∈castStarts k (redUnit B) then 1
    else if x∈castStarts k (blueUnit B C) then 2 else 0
  else if d=(B:V k) then
    if x∈castStarts k (largeStarts B) then 0 else 1
  else
    if x∈castStarts k (smallStarts B) then 0 else 2

def dirs (k B C : ℕ) : Finset (V k) := {1,(B:V k),(C:V k)}
def HasTarget (k B C i : ℕ) (e : Sym2 (V k)) : Prop :=
  ∃ d∈dirs k B C, ∃ x : V k,e=orbitEdge d x ∧ target k B C d x=i

theorem target_unique (k B C : ℕ) (hno : NoOpposite (dirs k B C))
    (i j : ℕ) (e : Sym2 (V k)) (hi : HasTarget k B C i e) (hj : HasTarget k B C j e) : i=j := by
  obtain ⟨d,hd,x,hx,hix⟩:=hi
  obtain ⟨f,hf,y,hy,hjy⟩:=hj
  rcases (orbitEdge_eq_iff d f x y).mp (hx.symm.trans hy) with h|h
  · rw [h.1,h.2] at hix
    exact hix.symm.trans hjy
  · exact False.elim ((hno f hf) (h.2 ▸ hd))

theorem target_sub (k B C i : ℕ) (e : Sym2 (V k)) (h : HasTarget k B C i e) :
    e∈edgeCover (dirs k B C) := by
  obtain ⟨d,hd,x,rfl,_⟩:=h
  exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem class_cycle (k B C i : ℕ) (A : V k→V k) (hA : ∀ z, HasTarget k B C i s(A z,A (z+1))) :
    ∀ e∈cyclicOrderCover A,HasTarget k B C i e := by
  intro e he
  obtain ⟨z,_,rfl⟩:=mem_image.mp he
  exact hA z

theorem class_disjoint (k B C i j : ℕ) (A D : V k→V k) (hno : NoOpposite (dirs k B C))
    (hi : i≠j) (hA : ∀ z, HasTarget k B C i s(A z,A (z+1)))
    (hD : ∀ z, HasTarget k B C j s(D z,D (z+1))) :
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) := by
  apply disjoint_left.mpr
  intro e he hd
  exact hi (target_unique k B C hno i j e (class_cycle k B C i A hA e he)
    (class_cycle k B C j D hD e hd))

/-- Three explicitly bijective cycles of their assigned colors automatically
partition every orbit edge by exact cardinality. No local edge omission can
survive this argument. -/
theorem target_partition (k B C : ℕ) (hk : 0<k)
    (hno : NoOpposite (dirs k B C)) (hcard : (dirs k B C).card=3)
    (A D E : V k→V k) (hA : Function.Bijective A) (hD : Function.Bijective D)
    (hE : Function.Bijective E)
    (ha : ∀ z,HasTarget k B C 0 s(A z,A (z+1)))
    (hd : ∀ z,HasTarget k B C 1 s(D z,D (z+1)))
    (he : ∀ z,HasTarget k B C 2 s(E z,E (z+1))) :
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover E) ∧
    Disjoint (cyclicOrderCover D) (cyclicOrderCover E) ∧
    cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover (dirs k B C) := by
  have hAD := class_disjoint k B C 0 1 A D hno (by decide) ha hd
  have hAE := class_disjoint k B C 0 2 A E hno (by decide) ha he
  have hDE := class_disjoint k B C 1 2 D E hno (by decide) hd he
  refine ⟨hAD,hAE,hDE,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact target_sub k B C 0 e (class_cycle k B C 0 A ha e h)
      · exact target_sub k B C 1 e (class_cycle k B C 1 D hd e h)
    · exact target_sub k B C 2 e (class_cycle k B C 2 E he e h)
  · rw [card_edgeCover _ hno,hcard,card_union_of_disjoint (disjoint_union_left.mpr ⟨hAE,hDE⟩),
      card_union_of_disjoint hAD,cyclic_cover_card hk A hA,cyclic_cover_card hk D hD,cyclic_cover_card hk E hE,
      ZMod.card]
    omega

theorem assigned_mem (k B C i : ℕ) (hno : NoOpposite (dirs k B C))
    (A D E : V k→V k)
    (ha : ∀ z,HasTarget k B C 0 s(A z,A (z+1)))
    (hd : ∀ z,HasTarget k B C 1 s(D z,D (z+1)))
    (he : ∀ z,HasTarget k B C 2 s(E z,E (z+1)))
    (hc : cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover (dirs k B C))
    (e : Sym2 (V k)) (ht : HasTarget k B C i e) :
    (i=0 ∧ e∈cyclicOrderCover A) ∨ (i=1 ∧ e∈cyclicOrderCover D) ∨
      (i=2 ∧ e∈cyclicOrderCover E) := by
  have hm : e∈cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E := by
    rw [hc]
    exact target_sub k B C i e ht
  rcases mem_union.mp hm with hm|hm
  · rcases mem_union.mp hm with hm|hm
    · exact Or.inl ⟨target_unique k B C hno i 0 e ht (class_cycle k B C 0 A ha e hm),hm⟩
    · exact Or.inr (Or.inl ⟨target_unique k B C hno i 1 e ht (class_cycle k B C 1 D hd e hm),hm⟩)
  · exact Or.inr (Or.inr ⟨target_unique k B C hno i 2 e ht (class_cycle k B C 2 E he e hm),hm⟩)

/-- Actual construction interface closed by assigned cycle classes;
every original orbit edge outside the four switch rectangles is retained. -/
theorem rectangle_from_classes (k B C : ℕ) (hk : 0<k)
    (hno : NoOpposite (dirs k B C)) (hcard : (dirs k B C).card=3)
    (hB : (B:V k)≠1) (hC : (C:V k)≠1) (hBC : (C:V k)≠(B:V k))
    (A D E : V k→V k) (hA : Function.Bijective A) (hD : Function.Bijective D)
    (hE : Function.Bijective E)
    (ha : ∀ z,HasTarget k B C 0 s(A z,A (z+1)))
    (hd : ∀ z,HasTarget k B C 1 s(D z,D (z+1)))
    (he : ∀ z,HasTarget k B C 2 s(E z,E (z+1))) :
    RectangleDecomp k B C := by
  obtain ⟨hAD,hAE,hDE,hcov⟩:=target_partition k B C hk hno hcard A D E hA hD hE ha hd he
  refine ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,?_,?_,?_⟩
  · intro x hx
    have h1 : x∉castStarts k (redUnit B) := fun hh=>hx (by
      rw [←unit_union,castStarts,image_union];exact mem_union_left _ hh)
    have h2 : x∉castStarts k (blueUnit B C) := fun hh=>hx (by
      rw [←unit_union,castStarts,image_union];exact mem_union_right _ hh)
    have ht : HasTarget k B C 0 (orbitEdge 1 x):=
      ⟨1,by simp [dirs],x,rfl,by simp [target,h1,h2]⟩
    rcases assigned_mem k B C 0 hno A D E ha hd he hcov _ ht with h|h|h
    · exact h.2
    · omega
    · omega
  · intro x hx
    have ht : HasTarget k B C 1 (orbitEdge (B:V k) x):=
      ⟨B,by simp [dirs],x,rfl,by simp [target,hB,hx]⟩
    rcases assigned_mem k B C 1 hno A D E ha hd he hcov _ ht with h|h|h
    · omega
    · exact h.2
    · omega
  · intro x hx
    have ht : HasTarget k B C 2 (orbitEdge (C:V k) x):=
      ⟨C,by simp [dirs],x,rfl,by simp [target,hC,hBC,hx]⟩
    rcases assigned_mem k B C 2 hno A D E ha hd he hcov _ ht with h|h|h
    · omega
    · omega
    · exact h.2

#print axioms unit_union
#print axioms unit_disjoint
#print axioms target_unique
#print axioms target_sub
#print axioms class_cycle
#print axioms class_disjoint
#print axioms target_partition
#print axioms assigned_mem
#print axioms rectangle_from_classes
end ThreeRectangleAssembly
