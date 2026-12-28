/- SPDX-License-Identifier: MIT -/
import PacketAssembly
import ThreeRectangleTransport
namespace UnequalPacket
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open PacketOrbit PacketPlaced PacketAssembly ThreeRectangleTransport
open ThreeRectangleKeying ThreeRectangleTranslation
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- Actual normalized short-packet theorem; only divisor-length steps
are needed for the full selected odd gcd classes. -/
theorem normalized_keyed (k b c q r:ℕ) (hb:3 ≤ b) (hc:3 ≤ c)
    (hbo:b%2=1) (hco:c%2=1) (hqb:3 ≤ q) (hqc:3 ≤ r)
    (hn:4*k+1=b*q) (hn':4*k+1=c*r) (hne:b≠c)
    (hfin:finish b c < 4*k+1) (hm:4*(b+c-2) < 4*k+1)
    (x y z:V k) : KeyedTriple k 1 (b:V k) (c:V k) x y z := by
  have hk:0 < k:=by unfold finish shift at hfin;omega
  have hpos : ({1,b,c}:Finset ℕ)⊆Icc 1 (2*k):=by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rw [mem_Icc]
    unfold finish shift at hfin
    omega
  have hS : dirs k b c⊆positiveLengths (4*k+1):=by
    simpa [dirs,lengths] using (lengths_subset (k:=k) hpos)
  have hno : NoOpposite (dirs k b c):=fun d hd hn=>positiveLengths_noOpposite d (hS hd) (hS hn)
  have hbN:b < 4*k+1:=by unfold finish shift at hfin;omega
  have hcN:c < 4*k+1:=by unfold finish shift at hfin;omega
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
  let A:=green k b c
  let D:=snake k b q
  let E:=fun z:V k=>snake k c r z+(shift b:V k)
  have hA:Function.Bijective A:=green_bijective k b c hb hc hbo hco hfin
  have hD:Function.Bijective D:=snake_bijective k b q (by omega) hqb hn
  have hE:Function.Bijective E:=by
    simpa only [E,sub_neg_eq_add] using translate_cycle_bijective
      (snake_bijective k c r (by omega) hqc hn') (-(shift b:V k))
  have hdis:=cast_unit_disjoint k b c hb hc hfin
  have ha : ∀ z,HasTarget k b c 0 s(A z,A (z+1)):=fun z=>
    green_target k b c hb1 hc1 hcb _ (green_good k b c hb hc hbo hco hfin z)
  have hd : ∀ z,HasTarget k b c 1 s(D z,D (z+1)):=fun z=>
    left_target k b c hb1 _ (snake_class_zero k b q hb hbo hqb hn z)
  have he : ∀ z,HasTarget k b c 2 s(E z,E (z+1)):=fun z=>
    right_target k b c hc1 hcb hdis _ (snake_class_shift k c r (shift b) hc hco hqc hn' z)
  obtain ⟨hAD,hAE,hDE,hcov⟩:=target_partition k b c hk hno hcard A D E hA hD hE ha hd he
  obtain ⟨t,htA,htD,htE⟩:=avoid_three
    (PacketOrbit.castStarts k (leftUnit b) ∪ PacketOrbit.castStarts k (rightUnit b c))
    (PacketOrbit.castStarts k (leftVert b)) (PacketOrbit.castStarts k (rightVert b c))
    x y z (mark_bound k b c hm hb hc)
  have hA' : orbitEdge 1 (x+t)∈cyclicOrderCover A:=by
    have h1:x+t∉PacketOrbit.castStarts k (leftUnit b):=fun hh=>htA (mem_union_left _ hh)
    have h2:x+t∉PacketOrbit.castStarts k (rightUnit b c):=fun hh=>htA (mem_union_right _ hh)
    have ht : HasTarget k b c 0 (orbitEdge 1 (x+t)) :=
      ⟨1,by simp [dirs],_,rfl,by simp [target,h1,h2]⟩
    rcases assigned_mem k b c 0 hno A D E ha hd he hcov _ ht with h|h|h
    · exact h.2
    · omega
    · omega
  have hD' : orbitEdge (b:V k) (y+t)∈cyclicOrderCover D:=by
    have ht : HasTarget k b c 1 (orbitEdge (b:V k) (y+t)):=
      ⟨b,by simp [dirs],_,rfl,by simp [target,hb1,htD]⟩
    rcases assigned_mem k b c 1 hno A D E ha hd he hcov _ ht with h|h|h
    · omega
    · exact h.2
    · omega
  have hE' : orbitEdge (c:V k) (z+t)∈cyclicOrderCover E:=by
    have ht : HasTarget k b c 2 (orbitEdge (c:V k) (z+t)):=
      ⟨c,by simp [dirs],_,rfl,by simp [target,hc1,hcb,htE]⟩
    rcases assigned_mem k b c 2 hno A D E ha hd he hcov _ ht with h|h|h
    · omega
    · omega
    · exact h.2
  exact ⟨fun w=>A w-t,fun w=>D w-t,fun w=>E w-t,
    translate_cycle_bijective hA t,translate_cycle_bijective hD t,translate_cycle_bijective hE t,
    translated_disjoint A D t hAD,translated_disjoint A E t hAE,translated_disjoint D E t hDE,
    translated_partition A D E t _ hcov,
    (translated_cycle_orbit_mem A t 1 x).mpr hA',
    (translated_cycle_orbit_mem D t (b:V k) y).mpr hD',
    (translated_cycle_orbit_mem E t (c:V k) z).mpr hE'⟩

#print axioms normalized_keyed
end UnequalPacket
