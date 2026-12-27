/- SPDX-License-Identifier: MIT -/
import CompositeParityCountMatching
import CompositeUniversalOneUnit
import CompositeMatchingSafeEven

namespace CompositeReservedParityMatching
open Finset CompositeParityCountMatching CompositeParityMatchingEPG CompositeUnitNormalize
open CompositeUniversalOneUnit CompositeMatchingSafeEven EPGOrbit

/-- Reserve exactly one folded length of each parity for every selected
adjacent pair rank i. The reserve is independent of the later switches. -/
def reserve (b : ℕ) (U : Finset ℕ) : Finset ℕ := U.image (fun i => 2*i-b)

theorem reserve_card (b : ℕ) (U : Finset ℕ) (hb : b ≤ 1)
    (hU : ∀ i∈U, 1 ≤ i) : (reserve b U).card=U.card := by
  unfold reserve
  apply card_image_of_injOn
  intro i hi j hj he
  have hi' := hU i hi
  have hj' := hU j hj
  change 2*i-b=2*j-b at he
  omega

theorem reserve_subset_units (k b : ℕ) (U : Finset ℕ) (hb : b ≤ 1)
    (hU : ∀ i∈U,1 ≤ i ∧ i ≤ k ∧ (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i)) :
    reserve b U ⊆ parityUnits k b := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hi1,hik,hodd,heven⟩ := hU i hi
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,?_⟩
  interval_cases b
  · simpa using heven
  · exact hodd

/-- Supply for a fixed parity with a reserved set excluded. -/
theorem reserve_matching_supply (k b : ℕ) (U : Finset ℕ) (hb : b ≤ 1)
    (hU : ∀ i∈U,1 ≤ i ∧ i ≤ k ∧ (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i))
    (hcount : 2*(parityNonunits k b).card+U.card ≤ k) :
    ∃ f : ℕ→ℕ,
      (∀ a∈parityNonunits k b, f a∈(parityUnits k b \ reserve b U)) ∧
      Set.InjOn f (parityNonunits k b : Set ℕ) := by
  classical
  have hsum := parity_counts_add k b hb
  have hRsub := reserve_subset_units k b U hb hU
  have hRc := reserve_card b U hb (fun i hi => (hU i hi).1)
  have hV := card_sdiff_of_subset hRsub
  obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq
    (show (parityNonunits k b).card ≤ (parityUnits k b \ reserve b U).card by omega)
  let e : parityNonunits k b ≃ B := Finset.equivOfCardEq hcard.symm
  let f : ℕ→ℕ := fun a => if h : a∈parityNonunits k b then (e ⟨a,h⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro a ha
    simp only [f,dif_pos ha]
    exact hB (e ⟨a,ha⟩).prop
  · intro a ha b' hb' he
    change a∈parityNonunits k b at ha
    change b'∈parityNonunits k b at hb'
    simp only [f,dif_pos ha,dif_pos hb'] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))

/-- Arbitrary modulus: match every nonunit to a distinct same-parity
unit outside the protected adjacent ranks. The actual one-unit Hamilton
decomposition closes every pair without any external graph theorem. -/
theorem reserved_parity_matching (k : ℕ) (U : Finset ℕ) (hk : 0 < k)
    (hU : ∀ i∈U,1 ≤ i ∧ i ≤ k ∧ (4*k+1).Coprime (2*i-1) ∧ (4*k+1).Coprime (2*i))
    (hcount : ∀ b ≤ 1,2*(parityNonunits k b).card+U.card ≤ k) :
    ∃ P : ℕ→ℕ,ParityMatching k P ∧
      ∀ i∈U, ¬MatchingProtected k P (2*i-1) ∧ ¬MatchingProtected k P (2*i) := by
  classical
  obtain ⟨f0,hf0,hi0⟩ := reserve_matching_supply k 0 U (by decide) hU (hcount 0 (by decide))
  obtain ⟨f1,hf1,hi1⟩ := reserve_matching_supply k 1 U (by decide) hU (hcount 1 (by decide))
  let P : ℕ→ℕ := fun a => if a%2=0 then f0 a else f1 a
  have hmem (a : ℕ) (ha : a∈Icc 1 (2*k)) (hna : ¬(4*k+1).Coprime a) :
      P a∈Icc 1 (2*k) ∧ (P a)%2=a%2 ∧ (4*k+1).Coprime (P a) ∧
        P a∉reserve (a%2) U := by
    have hN' : a∈parityNonunits k (a%2) := mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha,rfl⟩,hna⟩
    by_cases h0 : a%2=0
    · rw [h0] at hN'
      obtain ⟨hV,havoid⟩ := mem_sdiff.mp (hf0 a hN')
      obtain ⟨hside,hc⟩ := mem_filter.mp hV
      obtain ⟨hb,hp⟩ := mem_filter.mp hside
      exact ⟨by simpa [P,h0] using hb,by simpa [P,h0] using hp,
        by simpa [P,h0] using hc,by simpa [P,h0] using havoid⟩
    · have h1 : a%2=1 := by omega
      rw [h1] at hN'
      obtain ⟨hV,havoid⟩ := mem_sdiff.mp (hf1 a hN')
      obtain ⟨hside,hc⟩ := mem_filter.mp hV
      obtain ⟨hb,hp⟩ := mem_filter.mp hside
      exact ⟨by simpa [P,h0] using hb,by simpa [P,h0,h1] using hp,
        by simpa [P,h0] using hc,by simpa [P,h0,h1] using havoid⟩
  have hm : ParityMatching k P := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha hn; exact ⟨(hmem a ha hn).1,(hmem a ha hn).2.1⟩
    · intro a ha hn; exact (hmem a ha hn).2.2.1
    · intro a ha b hb hna hnb he
      have hm := (hmem a ha hna).2.1
      have hm' := (hmem b hb hnb).2.1
      have hab : a%2=b%2 := by omega
      have hA : a∈parityNonunits k (a%2) := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,rfl⟩,hna⟩
      have hB : b∈parityNonunits k (b%2) := mem_filter.mpr ⟨mem_filter.mpr ⟨hb,rfl⟩,hnb⟩
      by_cases h0 : a%2=0
      · have hb0 : b%2=0 := by omega
        rw [h0] at hA
        rw [hb0] at hB
        exact hi0 hA hB (by simpa [P,h0,hb0] using he)
      · have hb0 : b%2≠0 := by omega
        have ha1 : a%2=1 := by omega
        have hb1 : b%2=1 := by omega
        rw [ha1] at hA
        rw [hb1] at hB
        exact hi1 hA hB (by simpa [P,h0,hb0] using he)
    · intro a ha hna
      obtain ⟨hp,_,hc,_⟩ := hmem a ha hna
      have haa := mem_Icc.mp ha
      have hpp := mem_Icc.mp hp
      have hvalA : (a:CompositeUnitNormalize.V k).val=a := ZMod.val_natCast_of_lt (by omega)
      have hvalP : (P a:CompositeUnitNormalize.V k).val=P a := ZMod.val_natCast_of_lt (by omega)
      have hposA : (a:CompositeUnitNormalize.V k)∈positiveLengths (4*k+1) :=
        (mem_positiveLengths_iff _).mpr (by rw [hvalA]; omega)
      have hposP : (P a:CompositeUnitNormalize.V k)∈positiveLengths (4*k+1) :=
        (mem_positiveLengths_iff _).mpr (by rw [hvalP]; omega)
      have hunitP : IsUnit (P a:CompositeUnitNormalize.V k) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
      have hunitA : ¬IsUnit (a:CompositeUnitNormalize.V k) := fun h =>
        hna ((ZMod.isUnit_iff_coprime _ _).mp h).symm
      apply universal_one_unit k hk
      · exact CompositePairCycles.positive_nonzero hposA
      · exact CompositePairCycles.positive_nonzero hposP
      · intro h; exact hunitA (h ▸ hunitP)
      · intro h; exact positiveLengths_noOpposite _ hposP (h ▸ hposA)
      · exact Or.inr hunitP
  refine ⟨P,hm,?_⟩
  intro i hi
  obtain ⟨hi1,hik,ho,he⟩ := hU i hi
  constructor
  · apply (not_protected_iff k P (2*i-1)).mpr
    refine ⟨ho,?_⟩
    intro a ha hna hEq
    have hpar := (hmem a ha hna).2.1
    have hb : a%2=1 := by omega
    have hm' : P a∈reserve (a%2) U := by
      rw [hb,hEq]
      exact mem_image.mpr ⟨i,hi,rfl⟩
    exact (hmem a ha hna).2.2.2 hm'
  · apply (not_protected_iff k P (2*i)).mpr
    refine ⟨he,?_⟩
    intro a ha hna hEq
    have hpar := (hmem a ha hna).2.1
    have hb : a%2=0 := by omega
    have hm' : P a∈reserve (a%2) U := by
      rw [hb,hEq]
      exact mem_image.mpr ⟨i,hi,by omega⟩
    exact (hmem a ha hna).2.2.2 hm'

#print axioms reserve_card
#print axioms reserve_subset_units
#print axioms reserve_matching_supply
#print axioms reserved_parity_matching
end CompositeReservedParityMatching
