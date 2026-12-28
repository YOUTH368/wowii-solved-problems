/- SPDX-License-Identifier: MIT -/
import VerticalGrid
namespace TwoCutOrder
open Finset VerticalGrid

/-- Two distinct cuts in a cyclic row, normalized first cut 0,
second cut with representative r. Exact gap witnesses include singleton
segments when r=1 or r=L-1. -/
def cuts (L r:ℕ) (hr:0<r) (hL:r<L) : VerticalGrid.Cuts L 1 := by
  let : NeZero L := ⟨by omega⟩
  have hnonzero : (r:ZMod L)≠0 := by
    intro h
    have hh:=congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hL,ZMod.val_zero] at hh
    omega
  refine ⟨fun _=>0,fun _=>r,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,h0⟩:=mem_image.mp hx
    obtain ⟨_,_,h1⟩:=mem_image.mp hy
    exact hnonzero (h1.trans h0.symm)
  · intro _
    refine ⟨r-1,?_,?_⟩
    · rw [show r-1+1=r by omega,zero_add]
    · intro u hu he
      have hu' : 1+u<L:=by omega
      have he' : ((1+u:ℕ):ZMod L) ∈ (univ.image (fun _ :ZMod 1=>(0:ZMod L))) ∪
          (univ.image (fun _ :ZMod 1=>(r:ZMod L))) := by simpa [Nat.cast_add] using he
      rcases mem_union.mp he' with hh|hh
      · obtain ⟨_,_,hh⟩:=mem_image.mp hh
        have hv:=congrArg ZMod.val hh
        rw [ZMod.val_zero,ZMod.val_natCast_of_lt hu'] at hv
        omega
      · obtain ⟨_,_,hh⟩:=mem_image.mp hh
        have hv:=congrArg ZMod.val hh
        rw [ZMod.val_natCast_of_lt hL,ZMod.val_natCast_of_lt hu'] at hv
        omega
  · intro _
    refine ⟨L-r-1,?_,?_⟩
    · have he : r+(L-r-1+1)=L:=by omega
      rw [←Nat.cast_add,he,ZMod.natCast_self]
    · intro u hu he
      have hu' : r+1+u<L:=by omega
      have he' : ((r+1+u:ℕ):ZMod L) ∈ (univ.image (fun _ :ZMod 1=>(0:ZMod L))) ∪
          (univ.image (fun _ :ZMod 1=>(r:ZMod L))) := by simpa [Nat.cast_add,add_assoc] using he
      rcases mem_union.mp he' with hh|hh
      · obtain ⟨_,_,hh⟩:=mem_image.mp hh
        have hv:=congrArg ZMod.val hh
        rw [ZMod.val_zero,ZMod.val_natCast_of_lt hu'] at hv
        omega
      · obtain ⟨_,_,hh⟩:=mem_image.mp hh
        have hv:=congrArg ZMod.val hh
        rw [ZMod.val_natCast_of_lt hL,ZMod.val_natCast_of_lt hu'] at hv
        omega

theorem two_cut_connected (L r d:ℕ) (hr:0<r) (hL:r<L) (hd:2≤d) :
    ∀v w:V d L,Relation.EqvGen (Adj (cuts L r hr hL)) v w :=
  VerticalGrid.connected _ hd (by omega) (by decide)

#print axioms cuts
#print axioms two_cut_connected
end TwoCutOrder
