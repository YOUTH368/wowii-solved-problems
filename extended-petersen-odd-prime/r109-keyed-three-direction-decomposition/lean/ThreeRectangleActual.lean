/- SPDX-License-Identifier: MIT -/
import ThreeRectangleAssembly
import ThreeRectangleCoordinate
import TripleGreenCycle
import TripleShiftedRows

namespace ThreeRectangleActual
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open ThreeRectanglePositions ThreeRectangleKeying ThreeRectangleAssembly ThreeRectangleCoordinate
open TripleGreenCycle TripleShiftedRows CompositeReservedOrbitCover
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem nat_mem_cast (k : ℕ) (S : Finset ℕ) (hS : S⊆range (4*k+1))
    (x : ℕ) (hx : x<4*k+1) : (x:V k)∈castStarts k S ↔ x∈S := by
  constructor
  · intro hh
    obtain ⟨y,hy,he⟩:=mem_image.mp hh
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (mem_range.mp (hS hy)),ZMod.val_natCast_of_lt hx] at h
    exact h ▸ hy
  · intro hh
    exact mem_image.mpr ⟨x,hh,rfl⟩

theorem cast_unit_disjoint (k B C : ℕ) (hc : 0<C) (hBC : C+3≤B)
    (hBn : 2*B+3≤4*k+1) :
    Disjoint (castStarts k (redUnit B)) (castStarts k (blueUnit B C)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hea⟩:=mem_image.mp hx
  obtain ⟨b,hb,heb⟩:=mem_image.mp hy
  have hsub := (position_bounds (4*k+1) B C hc hBC hBn).1
  have ha' : a<4*k+1 := mem_range.mp (hsub (by rw [←unit_union]; exact mem_union_left _ ha))
  have hb' : b<4*k+1 := mem_range.mp (hsub (by rw [←unit_union]; exact mem_union_right _ hb))
  have he := congrArg ZMod.val (hea.trans heb.symm)
  rw [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt hb'] at he
  exact disjoint_left.mp (unit_disjoint B C hc hBC) ha (he.symm ▸ hb)

theorem green_target (k B C : ℕ) (hc : 0<C) (hBC : C+3≤B)
    (hBn : 2*B+3≤4*k+1) (hB : (B:V k)≠1) (hC : (C:V k)≠1)
    (hCB : (C:V k)≠(B:V k)) (e : Sym2 (V k)) (he : goodZ k B C e) :
    HasTarget k B C 0 e := by
  rcases he with ⟨x,hx,hn,rfl⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · have hU : (x:V k)∉castStarts k (unitStarts B C) := by
      rw [nat_mem_cast k _ (position_bounds (4*k+1) B C hc hBC hBn).1 x hx]
      intro hh
      apply hn
      simp only [unitStarts,mem_insert,mem_singleton] at hh
      unfold unitCut
      omega
    have hr : (x:V k)∉castStarts k (redUnit B) := fun hh=>hU (by
      rw [←unit_union,castStarts,image_union]; exact mem_union_left _ hh)
    have hb : (x:V k)∉castStarts k (blueUnit B C) := fun hh=>hU (by
      rw [←unit_union,castStarts,image_union]; exact mem_union_right _ hh)
    exact ⟨1,by simp [dirs],x,rfl,by simp [target,hr,hb]⟩
  · have hh : (x:V k)∈castStarts k (largeStarts B) := mem_image.mpr
      ⟨x,by simpa only [largeStarts,largeCut,mem_insert,mem_singleton] using hx,rfl⟩
    exact ⟨B,by simp [dirs],x,rfl,by simp [target,hB,hh]⟩
  · have hh : (x:V k)∈castStarts k (smallStarts B) := mem_image.mpr
      ⟨x,by simpa only [smallStarts,smallCut,mem_insert,mem_singleton] using hx,rfl⟩
    exact ⟨C,by simp [dirs],x,rfl,by simp [target,hC,hCB,hh]⟩

theorem shifted_largeH (k B : ℕ) (x : V k) :
    x∈shiftedH (B:V k) (B:V k) 0 ↔ x∈castStarts k (redUnit B) := by
  simp [shiftedH,castStarts,redUnit]; ring_nf

theorem shifted_largeR (k B : ℕ) (x : V k) :
    x∈shiftedR (B:V k) 0 ↔ x∈castStarts k (largeStarts B) := by
  simp [shiftedR,castStarts,largeStarts]; ring_nf

theorem shifted_smallH (k B C : ℕ) (x : V k) :
    x∈shiftedH (C:V k) (B:V k) 1 ↔ x∈castStarts k (blueUnit B C) := by
  simp [shiftedH,castStarts,blueUnit]; ring_nf

theorem shifted_smallR (k B : ℕ) (x : V k) :
    x∈shiftedR (B:V k) 1 ↔ x∈castStarts k (smallStarts B) := by
  simp [shiftedR,castStarts,smallStarts]; ring_nf

theorem red_target (k B C : ℕ) (hB : (B:V k)≠1) (e : Sym2 (V k))
    (he : ComplementClass (B:V k) (shiftedH (B:V k) (B:V k) 0) (shiftedR (B:V k) 0) e) :
    HasTarget k B C 1 e := by
  rcases he with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · have hh := (shifted_largeH k B x).mp hx
    exact ⟨1,by simp [dirs],x,rfl,by simp [target,hh]⟩
  · have hh : x∉castStarts k (largeStarts B) := fun hh=>hx ((shifted_largeR k B x).mpr hh)
    exact ⟨B,by simp [dirs],x,rfl,by simp [target,hB,hh]⟩

theorem blue_target (k B C : ℕ) (hC : (C:V k)≠1) (hCB : (C:V k)≠(B:V k))
    (hdis : Disjoint (castStarts k (redUnit B)) (castStarts k (blueUnit B C))) (e : Sym2 (V k))
    (he : ComplementClass (C:V k) (shiftedH (C:V k) (B:V k) 1) (shiftedR (B:V k) 1) e) :
    HasTarget k B C 2 e := by
  rcases he with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · have hh := (shifted_smallH k B C x).mp hx
    have hn : x∉castStarts k (redUnit B) := fun h=>disjoint_left.mp hdis h hh
    exact ⟨1,by simp [dirs],x,rfl,by simp [target,hh,hn]⟩
  · have hh : x∉castStarts k (smallStarts B) := fun hh=>hx ((shifted_smallR k B x).mpr hh)
    exact ⟨C,by simp [dirs],x,rfl,by simp [target,hC,hCB,hh]⟩

/-- All three arithmetic cycle formulas are now glued to an actual keyed
triple Hamilton decomposition. -/
theorem normalized_rectangle (k q b c : ℕ) (hn : 4*k+1=3*q)
    (hc : 0<c) (hbc : c<b) (hfold : 2*b<q)
    (hcopB : q.Coprime b) (hcopC : q.Coprime c) :
    RectangleDecomp k (3*b) (3*c) := by
  let B:=3*b
  let C:=3*c
  have hC : 0<C := by dsimp [C]; omega
  have hBC : C+3≤B := by dsimp [B,C]; omega
  have hBn : 2*B+3≤4*k+1 := by dsimp [B]; omega
  have hpos : ({1,B,C}:Finset ℕ)⊆Icc 1 (2*k) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rw [mem_Icc]
    dsimp [B,C] at *
    omega
  have hS : dirs k B C⊆positiveLengths (4*k+1) := by
    simpa [dirs,lengths] using (lengths_subset (k:=k) hpos)
  have hno : NoOpposite (dirs k B C) := fun d hd hn=>positiveLengths_noOpposite d (hS hd) (hS hn)
  have hB1 : (B:V k)≠1 := by
    intro hh
    have h := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_one'' (by omega)] at h
    omega
  have hC1 : (C:V k)≠1 := by
    intro hh
    have h := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_one'' (by omega)] at h
    dsimp [C] at *
    omega
  have hCB : (C:V k)≠(B:V k) := by
    intro hh
    have h := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
    omega
  have hcard : (dirs k B C).card=3 := by
    unfold dirs
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,not_or]; exact ⟨hB1.symm,hC1.symm⟩),
      card_insert_of_notMem (by simpa only [mem_singleton] using hCB.symm)]
    simp
  obtain ⟨j,hj,hjq,hjval⟩ := column_actual k q b c hn (by omega) hc hbc hfold hcopC
  have hq : 1+1<q := by omega
  let A:=green k B C
  let D:=shiftedD k q b 1 0
  let E:=shiftedD k q c j 1
  apply rectangle_from_classes k B C (by omega) hno hcard hB1 hC1 hCB A D E
  · exact green_bijective k B C (by omega) (by omega) (by omega)
  · exact shiftedD_bijective k q b 1 hn hcopB (by decide) hq 0
  · exact shiftedD_bijective k q c j hn hcopC hj hjq 1
  · intro z
    exact green_target k B C hC hBC hBn hB1 hC1 hCB _
      (green_edge_class k B C (by omega) hBC (by omega) z)
  · intro z
    exact red_target k B C hB1 _ (shifted_edge_class k q b 1 hn hcopB (by decide) hq 0 B (by simp [B]) z)
  · intro z
    exact blue_target k B C hC1 hCB (cast_unit_disjoint k B C hC hBC hBn) _
      (shifted_edge_class k q c j hn hcopC hj hjq 1 B hjval z)

/-- Arbitrary prescribed edges on the normalized three distinct direction
orbits, with no reliance on a generic 6-regular Hamilton theorem. -/
theorem normalized_rectangle_keyed (k q b c : ℕ) (hn : 4*k+1=3*q)
    (hc : 0<c) (hbc : c<b) (hfold : 2*b<q)
    (hcopB : q.Coprime b) (hcopC : q.Coprime c) (x y z : V k) :
    ∃ A D E : V k→V k, Function.Bijective A ∧ Function.Bijective D ∧ Function.Bijective E ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover E) ∧
    Disjoint (cyclicOrderCover D) (cyclicOrderCover E) ∧
    cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E
      = edgeCover ({1,((3*b:ℕ):V k),((3*c:ℕ):V k)}:Finset (V k)) ∧
    orbitEdge 1 x∈cyclicOrderCover A ∧ orbitEdge ((3*b:ℕ):V k) y∈cyclicOrderCover D ∧
    orbitEdge ((3*c:ℕ):V k) z∈cyclicOrderCover E :=
  rectangle_keyed_cycles k (3*b) (3*c) (by omega) (by omega) (by omega)
    (normalized_rectangle k q b c hn hc hbc hfold hcopB hcopC) x y z

#print axioms nat_mem_cast
#print axioms cast_unit_disjoint
#print axioms green_target
#print axioms shifted_largeH
#print axioms shifted_largeR
#print axioms shifted_smallH
#print axioms shifted_smallR
#print axioms red_target
#print axioms blue_target
#print axioms normalized_rectangle
#print axioms normalized_rectangle_keyed
end ThreeRectangleActual
