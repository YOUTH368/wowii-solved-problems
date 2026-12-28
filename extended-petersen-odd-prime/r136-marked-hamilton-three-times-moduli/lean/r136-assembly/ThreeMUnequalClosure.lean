/- SPDX-License-Identifier: MIT -/
import ThreeMAssembly
import UnequalPacket

namespace ThreeMUnequalClosure
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open ThreeMAssembly CompositeKeyedLayer
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- The divisibility and strict packet-width conditions of the arithmetic
blocks supply every premise of the actual normalized unequal packet theorem. -/
theorem unequal_witness (k : ℕ) : UnequalWitness k := by
  intro d e hd he hdo heo hne hdivd hdive hW hM x y z
  obtain ⟨q,hq⟩ := hdivd
  obtain ⟨r,hr⟩ := hdive
  have hqb : 3 ≤ q := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d (show q ≤ 2 by omega)
    omega
  have hqc : 3 ≤ r := by
    by_contra! h
    have hh := Nat.mul_le_mul_left e (show r ≤ 2 by omega)
    omega
  have hdo' : d%2=1 := Nat.odd_iff.mp hdo
  have heo' : e%2=1 := Nat.odd_iff.mp heo
  have hfin : PacketPlaced.finish d e < 4*k+1 := by
    unfold PacketPlaced.finish PacketPlaced.shift
    omega
  exact UnequalPacket.normalized_keyed k d e q r hd he hdo' heo' hqb hqc hq hr hne hfin hM x y z

/-- Exact high-totient keyed layer, now conditional only on the common-gcd
marked Hamilton decomposition. -/
theorem keyed_layer_of_equal {m k:ℕ} (hk:0 < k) (ho:Odd m) (hm:1 < m)
    (h3:¬ 3 ∣ m) (hn:3*m=4*k+1) (hF:4*m < 5*m.totient)
    (hQ:4*m+2*ThreeMSelected.Q m≤5*m.totient+2)
    (hE:EqualGcdWitness k)
    (X:Finset ℕ) (hX:X⊆Icc 1 (2*k)) (hc:X.card=k)
    (key:ℕ→V k) : KeyedLayer k X key :=
  keyed_high_totient_layer hk ho hm h3 hn hF hQ hE (unequal_witness k) X hX hc key

/-- All other graph and arithmetic obligations are unconditional. The sole
remaining premise is the explicit equal-gcd local marked-cycle theorem. -/
theorem eventual_three_m_of_equal :
    ∃ N:ℕ,∀ m k:ℕ,N≤4*k+1 → Odd m → 1 < m → (¬ 3 ∣ m) → 3*m=4*k+1 →
      4*m < 5*m.totient → 4*m+2*ThreeMSelected.Q m≤5*m.totient+2 →
      EqualGcdWitness k →
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k →
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_three_m_class1
  exact ⟨N,fun m k hk ho hm h3 hn hF hQ hE R hR hc=>
    hN m k hk ho hm h3 hn hF hQ hE (unequal_witness k) R hR hc⟩

theorem eventual_five_sixths_of_equal :
    ∃ N:ℕ,∀ m k:ℕ,N≤4*k+1 → Odd m → 1 < m → (¬ 3 ∣ m) → 3*m=4*k+1 →
      5*m≤6*m.totient → EqualGcdWitness k →
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k →
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_five_sixths_class1
  exact ⟨N,fun m k hk ho hm h3 hn ht hE R hR hc=>
    hN m k hk ho hm h3 hn ht hE (unequal_witness k) R hR hc⟩

#print axioms unequal_witness
#print axioms keyed_layer_of_equal
#print axioms eventual_three_m_of_equal
#print axioms eventual_five_sixths_of_equal
end ThreeMUnequalClosure
