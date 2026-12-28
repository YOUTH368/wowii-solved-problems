/- SPDX-License-Identifier: MIT -/
import ThreeMFull
import IndependentMarks
import PrimaryPartition

namespace PrimaryActual
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG CompositeKeyedLayer
open ThreeRectangleTransport ThreeMAssembly ThreeMUnequalClosure ActualMatchingKey
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- The actual normalized short-packet witness for each arithmetic
cross-block, independently placed to preserve its marks. -/
theorem short_block_keyed {k:ℕ} {D:Finset ℕ}
    (hD:PrimaryBlocks.ShortBlock (4*k+1) D) (key:ℕ→V k) :
    KeyedLayer k D key := by
  obtain ⟨u,a,b,d,e,hua,hub,hab,rfl,hu,hd,he,hdo,heo,hne,hdivd,hdive,ha,hb,hqd,hre⟩:=hD
  obtain ⟨q,hq⟩:=hdivd
  obtain ⟨r,hr⟩:=hdive
  have hq7:7≤q := by
    rwa [hq,Nat.mul_div_cancel_left _ (by omega : 0<d)] at hqd
  have hr7:7≤r := by
    rwa [hr,Nat.mul_div_cancel_left _ (by omega : 0<e)] at hre
  have h : ∀ x y z:V k, KeyedTriple k 1 (d:V k) (e:V k) x y z :=
    IndependentMarks.normalized_keyed k d e q r hd he (Nat.odd_iff.mp hdo)
      (Nat.odd_iff.mp heo) hq7 hr7 hq hr hne
  apply literal_triple hua hub hab key
  have ht := folded_unit_triple k u d e hu h (key u) (key a) (key b)
  rwa [←ha,←hb] at ht

/-- Old exact keyed blocks and new short blocks both admit actual marked
Hamilton cycle enumerations; no local witness premise. -/
theorem primary_block_keyed {k:ℕ} (hk:0 < k) {D:Finset ℕ}
    (hs:D⊆Icc 1 (2*k)) (hD:PrimaryBlocks.PrimaryBlock (4*k+1) D)
    (key:ℕ→V k) : KeyedLayer k D key := by
  rcases hD with h|h
  · exact good_block_keyed hk (ThreeMFull.equal_witness k)
      (unequal_witness k) hs h key
  · exact short_block_keyed h key

theorem keyed_of_primary_partition {k:ℕ} (hk:0 < k) {X:Finset ℕ}
    (hX:X⊆Icc 1 (2*k)) (hP:PrimaryBlocks.Partition (4*k+1) X)
    (key:ℕ→V k) : KeyedLayer k X key := by
  obtain ⟨I,hI,hB,hdis⟩:=hP
  rw [←hI]
  have hs (D:Finset ℕ) (hD:D∈I) : D⊆Icc 1 (2*k) := by
    intro x hx
    apply hX
    rw [←hI]
    exact mem_biUnion.mpr ⟨D,hD,hx⟩
  exact keyed_biUnion I id key hs hdis (fun D hD=>primary_block_keyed hk (hs D hD) (hB D hD) key)

/-- Full finite keyed layer for arbitrary three-primary exponent in the
mixed high-totient modulus domain. Here r+1 is the exponent of three. -/
theorem mixed_keyed_layer {r m k:ℕ} (hm:1 < m) (ho:Odd m)
    (h3:¬ 3 ∣ m) (hn:3*(3^r*m)=4*k+1)
    (hF:4*m < 5*m.totient)
    (hQ:4*(3^r*m)+4*PrimarySelected.Q (3^r*m)≤5*(3^r*m.totient)+4)
    (X:Finset ℕ) (hX:X⊆Icc 1 (2*k)) (hc:X.card=k)
    (key:ℕ→V k) : KeyedLayer k X key := by
  have hhost : ThreeMClassCount.host (3*(3^r*m))=Icc 1 (2*k) := by
    unfold ThreeMClassCount.host
    rw [hn,show (4*k+1)/2=2*k by omega]
  have hP := PrimaryPartition.mixed_partition X hm ho h3 hn hF hQ (hhost.symm ▸ hX) hc
  rw [hn] at hP
  have hk:0 < k := by
    have hpos:0 < 3^r := pow_pos (by decide) _
    have hmul:0 < 3^r*m := Nat.mul_pos hpos (by omega)
    omega
  exact keyed_of_primary_partition hk hX hP key

/-- Pure powers of three: no totient condition or key hypothesis at the
finite local layer level. -/
theorem pure_keyed_layer {r k:ℕ} (hn:3*(3^r)=4*k+1)
    (X:Finset ℕ) (hX:X⊆Icc 1 (2*k)) (hc:X.card=k)
    (key:ℕ→V k) : KeyedLayer k X key := by
  have hhost : ThreeMClassCount.host (3*(3^r))=Icc 1 (2*k) := by
    unfold ThreeMClassCount.host
    rw [hn,show (4*k+1)/2=2*k by omega]
  have hP := PrimaryPartition.pure_partition X hn (hhost.symm ▸ hX) hc
  rw [hn] at hP
  have hk:0 < k := by
    have hpos:0 < (3:ℕ)^r := pow_pos (by decide) _
    omega
  exact keyed_of_primary_partition hk hX hP key

/-- Actual eventual Class 1 for arbitrary three-primary exponent in the
mixed domain. The existential threshold is independent of r,m and the
literal layer R. No local-block or rainbow-key premise remains. -/
theorem eventual_mixed_class1 :
    ∃ N:ℕ,∀ r m k:ℕ,N≤4*k+1 → 1 < m → Odd m → (¬ 3 ∣ m) →
      3*(3^r*m)=4*k+1 → 4*m < 5*m.totient →
      4*(3^r*m)+4*PrimarySelected.Q (3^r*m)≤5*(3^r*m.totient)+4 →
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k →
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=EventualRainbowKey.eventual_literal_keys
  refine ⟨max N 5,?_⟩
  intro r m k hk hm ho h3 hn hF hQ R hR hc
  have hk0:0 < k := by have :=(le_max_right N 5).trans hk;omega
  obtain ⟨K⟩:=hN k ((le_max_left _ _).trans hk) R hR hc
  exact class1_of_allKeyed hk0 K
    (fun X hX hx key=>mixed_keyed_layer hm ho h3 hn hF hQ X hX hx key)

/-- Pure-power case; every sufficiently large modulus 3^(r+1)=4k+1 and
every literal balanced connection half-set, with no extra restriction. -/
theorem eventual_pure_class1 :
    ∃ N:ℕ,∀ r k:ℕ,N≤4*k+1 → 3*(3^r)=4*k+1 →
      ∀ R:Finset (V k),R⊆positiveLengths (4*k+1) → R.card=k →
      HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨N,hN⟩:=EventualRainbowKey.eventual_literal_keys
  refine ⟨max N 5,?_⟩
  intro r k hk hn R hR hc
  have hk0:0 < k := by have :=(le_max_right N 5).trans hk;omega
  obtain ⟨K⟩:=hN k ((le_max_left _ _).trans hk) R hR hc
  exact class1_of_allKeyed hk0 K
    (fun X hX hx key=>pure_keyed_layer hn X hX hx key)

#print axioms short_block_keyed
#print axioms primary_block_keyed
#print axioms keyed_of_primary_partition
#print axioms mixed_keyed_layer
#print axioms pure_keyed_layer
#print axioms eventual_mixed_class1
#print axioms eventual_pure_class1
end PrimaryActual
