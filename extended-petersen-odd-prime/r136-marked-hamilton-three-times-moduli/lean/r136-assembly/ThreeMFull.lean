/- SPDX-License-Identifier: MIT -/
import ThreeMUnequalClosure
import CommonGcdFull

namespace ThreeMFull
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG CompositeKeyedLayer
open ThreeMAssembly ThreeMUnequalClosure
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- The common-gcd marked-cycle construction has exactly the witness
statement required by the finite arithmetic decomposition. -/
theorem equal_witness (k : ℕ) : EqualGcdWitness k :=
  CommonGcdFull.keyed k

/-- Unconditional finite keyed Hamilton decomposition under the exact
totient criterion; arbitrary marked origins, no asymptotic premise. -/
theorem keyed_layer {m k:ℕ} (ho:Odd m) (hm:1 < m)
    (h3:¬ 3 ∣ m) (hn:3*m=4*k+1) (hF:4*m < 5*m.totient)
    (hQ:4*m+2*ThreeMSelected.Q m≤5*m.totient+2)
    (X:Finset ℕ) (hX:X⊆Icc 1 (2*k)) (hc:X.card=k)
    (key:ℕ→V k) : KeyedLayer k X key :=
  keyed_layer_of_equal (by omega) ho hm h3 hn hF hQ (equal_witness k) X hX hc key

/-- Unconditional finite keyed Hamilton layer under the simple 5/6 bound. -/
theorem keyed_layer_five_sixths {m k:ℕ} (ho:Odd m) (hm:1 < m)
    (h3:¬ 3 ∣ m) (hn:3*m=4*k+1) (ht:5*m≤6*m.totient)
    (X:Finset ℕ) (hX:X⊆Icc 1 (2*k)) (hc:X.card=k)
    (key:ℕ→V k) : KeyedLayer k X key := by
  obtain ⟨hF,hQ⟩:=ThreeMHighTotient.high_totient_arithmetic ho hm ht
  exact keyed_layer ho hm h3 hn hF hQ X hX hc key

/-- End-to-end eventual Class 1 for every literal connection half-set
at n=3m satisfying the exact finite arithmetic criterion. The threshold
is absolute and uniform; no local Hamilton or key premise remains. -/
theorem eventual_three_m_class1 :
    ∃ N:ℕ,∀ m k:ℕ,N≤4*k+1 → Odd m → 1 < m → (¬ 3 ∣ m) → 3*m=4*k+1 →
      4*m < 5*m.totient → 4*m+2*ThreeMSelected.Q m≤5*m.totient+2 →
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k →
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_three_m_of_equal
  exact ⟨N,fun m k hk ho hm h3 hn hF hQ R hR hc=>
    hN m k hk ho hm h3 hn hF hQ (equal_witness k) R hR hc⟩

/-- Unconditional eventual Class 1 under the simpler 5/6 totient ratio. -/
theorem eventual_five_sixths_class1 :
    ∃ N:ℕ,∀ m k:ℕ,N≤4*k+1 → Odd m → 1 < m → (¬ 3 ∣ m) → 3*m=4*k+1 →
      5*m≤6*m.totient →
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k →
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=eventual_five_sixths_of_equal
  exact ⟨N,fun m k hk ho hm h3 hn ht R hR hc=>
    hN m k hk ho hm h3 hn ht (equal_witness k) R hR hc⟩

#print axioms equal_witness
#print axioms keyed_layer
#print axioms keyed_layer_five_sixths
#print axioms eventual_three_m_class1
#print axioms eventual_five_sixths_class1
end ThreeMFull
