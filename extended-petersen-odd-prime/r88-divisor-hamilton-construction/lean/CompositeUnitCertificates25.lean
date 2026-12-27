import CompositeUnitNecessary

namespace CompositeUnitCertificates25
open Finset EPGOrbit EPGGeneral CompositeUnitNormalize CompositeUnitNecessary CompositePairCycles

set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

def c5 (z : ZMod 25) : ZMod 25 := ([0, 1, 6, 11, 16, 21, 22, 17, 12, 7, 2, 3, 8, 13, 18, 23, 24, 19, 14, 9, 4, 5, 10, 15, 20] : List (ZMod 25))[z.val]!
def d5 (z : ZMod 25) : ZMod 25 := ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 1, 2, 22, 23, 3, 4, 24] : List (ZMod 25))[z.val]!
theorem cert5 : PairDecomp 6 (5 : ZMod 25) 1 := by
  refine ⟨c5,d5,?_,?_,?_,?_⟩ <;> decide

#print axioms cert5

def c10 (z : ZMod 25) : ZMod 25 := ([0, 15, 5, 6, 16, 1, 11, 12, 2, 17, 7, 8, 18, 3, 13, 14, 4, 19, 9, 10, 20, 21, 22, 23, 24] : List (ZMod 25))[z.val]!
def d10 (z : ZMod 25) : ZMod 25 := ([0, 1, 2, 3, 4, 5, 20, 19, 18, 17, 16, 15, 14, 24, 9, 8, 23, 13, 12, 22, 7, 6, 21, 11, 10] : List (ZMod 25))[z.val]!
theorem cert10 : PairDecomp 6 (10 : ZMod 25) 1 := by
  refine ⟨c10,d10,?_,?_,?_,?_⟩ <;> decide

#print axioms cert10

theorem normalized25 : NormalizedNonunitAt 6 := by
  intro a ha hu
  have hdiv : 5∣a.val := nonunit_prime_pow_dvd (n:=25) (p:=5) (r:=2) (by decide) (by decide) (by decide) a hu
  obtain ⟨j,hj⟩ := hdiv
  have hlt : j<5 := by have ht := a.val_lt; omega
  have hpos : 0<j := by have ht := ZMod.val_pos.mpr ha; omega
  have he : a=((5*j:ℕ):ZMod 25) := by rw [←hj,ZMod.natCast_zmod_val]
  interval_cases j
  · rw [he]
    exact cert5
  · rw [he]
    exact cert10
  · rw [he]
    have hneg : ((5*3:ℕ):ZMod 25) = -(10:ZMod 25) := by decide
    rw [hneg]
    apply pair_neg_left (k:=6) (a:=-(10:ZMod 25))
    simpa only [neg_neg] using cert10
  · rw [he]
    have hneg : ((5*4:ℕ):ZMod 25) = -(5:ZMod 25) := by decide
    rw [hneg]
    apply pair_neg_left (k:=6) (a:=-(5:ZMod 25))
    simpa only [neg_neg] using cert5

theorem oneUnit25 : OneUnitAt 6 := one_unit_from_normalized normalized25
theorem bfm25 : BFMAt 6 := bfm_prime_pow_from_one_unit 6 5 2 (by decide) (by decide) (by decide) oneUnit25
#print axioms normalized25
#print axioms oneUnit25
#print axioms bfm25
end CompositeUnitCertificates25
