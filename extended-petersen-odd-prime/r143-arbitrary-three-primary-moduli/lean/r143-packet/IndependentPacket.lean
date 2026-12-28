/- SPDX-License-Identifier: MIT -/
import IndependentAssembly
import ThreeRectangleTransport
namespace IndependentPacket
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open PacketCuts IndependentPlaced IndependentOrbit IndependentAssembly ThreeRectangleTransport
open PacketOrbit (snake snake_bijective cast_mem_iff cast_moved_iff snake_class_zero snake_class_shift)
open PacketPlaced (moved moved_mem)
open PacketAssembly (dirs)
open ThreeRectangleKeying ThreeRectangleTranslation
abbrev V (k:ℕ) := ZMod (4*k+1)
theorem placed_keyed (k b c q r s:ℕ) (hb:3 ≤ b) (hc:3 ≤ c)
    (hbo:b%2=1) (hco:c%2=1) (hqb:3 ≤ q) (hqc:3 ≤ r)
    (hn:4*k+1=b*q) (hn':4*k+1=c*r) (hne:b≠c)
    (hs : 3*b ≤ s) (hfin:finish s c < 4*k+1)
    (x y z:V k)
    (hx : x∉PacketOrbit.castStarts k (unitStarts b)) (hx' : x∉PacketOrbit.castStarts k (rightUnit s c))
    (hy : y∉PacketOrbit.castStarts k (vertStarts b)) (hz : z∉PacketOrbit.castStarts k (rightVert s c)) : KeyedTriple k 1 (b:V k) (c:V k) x y z := by
  have hk:0 < k:=by unfold finish at hfin;omega
  have hpos : ({1,b,c}:Finset ℕ)⊆Icc 1 (2*k):=by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rw [mem_Icc]
    unfold finish at hfin
    omega
  have hS : dirs k b c⊆positiveLengths (4*k+1):=by
    simpa [dirs,lengths] using (lengths_subset (k:=k) hpos)
  have hno : NoOpposite (dirs k b c):=fun d hd hn=>positiveLengths_noOpposite d (hS hd) (hS hn)
  have hbN:b < 4*k+1:=by unfold finish at hfin;omega
  have hcN:c < 4*k+1:=by unfold finish at hfin;omega
  have hb1:(b:V k)≠1:=by
    intro hh
    have h:=congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt hbN,ZMod.val_one'' (by omega)] at h
    omega
  have hc1:(c:V k)≠1:=by
    intro hh
    have h:=congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt hcN,ZMod.val_one'' (by omega)] at h
    omega
  have hcb:(c:V k)≠(b:V k):=by
    intro hh
    have h:=congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt hcN,ZMod.val_natCast_of_lt hbN] at h
    omega
  have hcard:(dirs k b c).card=3:=by
    unfold dirs
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,not_or];exact ⟨hb1.symm,hc1.symm⟩),
      card_insert_of_notMem (by simpa only [mem_singleton] using hcb.symm)]
    simp
  let A:=green k b c s
  let D:=snake k b q
  let E:=fun z:V k=>snake k c r z+(s:V k)
  have hA:Function.Bijective A:=green_bijective k b c s hb hc hbo hco hs hfin
  have hD:Function.Bijective D:=snake_bijective k b q (by omega) hqb hn
  have hE:Function.Bijective E:=by
    simpa only [E,sub_neg_eq_add] using translate_cycle_bijective
      (snake_bijective k c r (by omega) hqc hn') (-(s:V k))
  have hdis:=cast_unit_disjoint k b c s hb hc hs hfin
  have ha : ∀ z,HasTarget k b c s 0 s(A z,A (z+1)):=fun z=>
    green_target k b c s hb1 hc1 hcb _ (green_good k b c s hb hc hbo hco hs hfin z)
  have hd : ∀ z,HasTarget k b c s 1 s(D z,D (z+1)):=fun z=>
    left_target k b c s hb1 _ (snake_class_zero k b q hb hbo hqb hn z)
  have he : ∀ z,HasTarget k b c s 2 s(E z,E (z+1)):=fun z=>
    right_target k b c s hc1 hcb hdis _ (snake_class_shift k c r s hc hco hqc hn' z)
  obtain ⟨hAD,hAE,hDE,hcov⟩:=target_partition k b c s hk hno hcard A D E hA hD hE ha hd he
  have hA' : orbitEdge 1 x∈cyclicOrderCover A:=by
    have ht : HasTarget k b c s 0 (orbitEdge 1 x) :=
      ⟨1,by simp [dirs],_,rfl,by simp [target,hx,hx']⟩
    rcases assigned_mem k b c s 0 hno A D E ha hd he hcov _ ht with h|h|h
    · exact h.2
    · omega
    · omega
  have hD' : orbitEdge (b:V k) y∈cyclicOrderCover D:=by
    have ht : HasTarget k b c s 1 (orbitEdge (b:V k) y):=
      ⟨b,by simp [dirs],_,rfl,by simp [target,hb1,hy]⟩
    rcases assigned_mem k b c s 1 hno A D E ha hd he hcov _ ht with h|h|h
    · omega
    · exact h.2
    · omega
  have hE' : orbitEdge (c:V k) z∈cyclicOrderCover E:=by
    have ht : HasTarget k b c s 2 (orbitEdge (c:V k) z):=
      ⟨c,by simp [dirs],_,rfl,by simp [target,hc1,hcb,hz]⟩
    rcases assigned_mem k b c s 2 hno A D E ha hd he hcov _ ht with h|h|h
    · omega
    · omega
    · exact h.2
  exact ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hA',hD',hE'⟩

#print axioms placed_keyed
end IndependentPacket
