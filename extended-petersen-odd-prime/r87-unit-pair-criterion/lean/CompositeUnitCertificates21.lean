import CompositeUnitNormalize

namespace CompositeUnitCertificates21
open Finset EPGOrbit EPGGeneral CompositeUnitNormalize CompositePairCycles

set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

def c3 (z : ZMod 21) : ZMod 21 := ([0, 1, 4, 7, 10, 13, 16, 19, 20, 17, 14, 11, 8, 5, 2, 3, 6, 9, 12, 15, 18] : List (ZMod 21))[z.val]!
def d3 (z : ZMod 21) : ZMod 21 := ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 1, 2, 20] : List (ZMod 21))[z.val]!
theorem cert3 : PairDecomp 5 (3 : ZMod 21) 1 := by
  refine ⟨c3,d3,?_,?_,?_,?_⟩ <;> decide

#print axioms cert3

def c6 (z : ZMod 21) : ZMod 21 := ([0, 15, 9, 3, 4, 10, 16, 1, 7, 13, 14, 8, 2, 17, 11, 5, 6, 12, 18, 19, 20] : List (ZMod 21))[z.val]!
def d6 (z : ZMod 21) : ZMod 21 := ([0, 1, 2, 3, 18, 17, 16, 15, 14, 20, 5, 4, 19, 13, 12, 11, 10, 9, 8, 7, 6] : List (ZMod 21))[z.val]!
theorem cert6 : PairDecomp 5 (6 : ZMod 21) 1 := by
  refine ⟨c6,d6,?_,?_,?_,?_⟩ <;> decide

#print axioms cert6

def c7 (z : ZMod 21) : ZMod 21 := ([0, 1, 8, 15, 16, 9, 2, 3, 10, 17, 18, 11, 4, 5, 12, 19, 20, 13, 6, 7, 14] : List (ZMod 21))[z.val]!
def d7 (z : ZMod 21) : ZMod 21 := ([0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1, 2, 16, 17, 3, 4, 18, 19, 5, 6, 20] : List (ZMod 21))[z.val]!
theorem cert7 : PairDecomp 5 (7 : ZMod 21) 1 := by
  refine ⟨c7,d7,?_,?_,?_,?_⟩ <;> decide

#print axioms cert7

def c9 (z : ZMod 21) : ZMod 21 := ([0, 12, 3, 15, 6, 7, 16, 4, 13, 1, 10, 11, 2, 14, 5, 17, 8, 9, 18, 19, 20] : List (ZMod 21))[z.val]!
def d9 (z : ZMod 21) : ZMod 21 := ([0, 1, 2, 3, 4, 5, 6, 18, 17, 16, 15, 14, 13, 12, 11, 20, 8, 7, 19, 10, 9] : List (ZMod 21))[z.val]!
theorem cert9 : PairDecomp 5 (9 : ZMod 21) 1 := by
  refine ⟨c9,d9,?_,?_,?_,?_⟩ <;> decide

#print axioms cert9

theorem normalized21 : NormalizedNonunitAt 5 := by
  intro a ha hu
  generalize hj : a.val=j
  have hlt : j<21 := by rw [←hj]; exact a.val_lt
  have he : a=(j:ZMod 21) := by rw [←hj,ZMod.natCast_zmod_val]
  interval_cases j
  · exact (ha (by simpa using he)).elim
  · exact (hu (by rw [he]; decide)).elim
  · exact (hu (by rw [he]; decide)).elim
  · rw [he]
    exact cert3
  · exact (hu (by rw [he]; decide)).elim
  · exact (hu (by rw [he]; decide)).elim
  · rw [he]
    exact cert6
  · rw [he]
    exact cert7
  · exact (hu (by rw [he]; decide)).elim
  · rw [he]
    exact cert9
  · exact (hu (by rw [he]; decide)).elim
  · exact (hu (by rw [he]; decide)).elim
  · rw [he]
    have hneg : ((12:ℕ):ZMod 21) = -(9:ZMod 21) := by decide
    rw [hneg]
    apply pair_neg_left (k:=5) (a:=-(9:ZMod 21))
    simpa only [neg_neg] using cert9
  · exact (hu (by rw [he]; decide)).elim
  · rw [he]
    have hneg : ((14:ℕ):ZMod 21) = -(7:ZMod 21) := by decide
    rw [hneg]
    apply pair_neg_left (k:=5) (a:=-(7:ZMod 21))
    simpa only [neg_neg] using cert7
  · rw [he]
    have hneg : ((15:ℕ):ZMod 21) = -(6:ZMod 21) := by decide
    rw [hneg]
    apply pair_neg_left (k:=5) (a:=-(6:ZMod 21))
    simpa only [neg_neg] using cert6
  · exact (hu (by rw [he]; decide)).elim
  · exact (hu (by rw [he]; decide)).elim
  · rw [he]
    have hneg : ((18:ℕ):ZMod 21) = -(3:ZMod 21) := by decide
    rw [hneg]
    apply pair_neg_left (k:=5) (a:=-(3:ZMod 21))
    simpa only [neg_neg] using cert3
  · exact (hu (by rw [he]; decide)).elim
  · exact (hu (by rw [he]; decide)).elim

theorem oneUnit21 : OneUnitAt 5 := one_unit_from_normalized normalized21
#print axioms normalized21
#print axioms oneUnit21
end CompositeUnitCertificates21
