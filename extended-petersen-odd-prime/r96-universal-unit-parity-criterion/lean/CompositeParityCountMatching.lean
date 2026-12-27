/- SPDX-License-Identifier: MIT -/
import CompositeParityMatchingEPG
import TotientGrouping

namespace CompositeParityCountMatching
open Finset CompositeParityMatchingEPG CompositeUnitNormalize EPGOrbit

/-- Both parity classes contain precisely k positive folded lengths. -/
def paritySet (k b : ℕ) : Finset ℕ := (Icc 1 (2*k)).filter (fun a => a%2=b)

def parityNonunits (k b : ℕ) : Finset ℕ :=
  (paritySet k b).filter (fun a => ¬(4*k+1).Coprime a)

def parityUnits (k b : ℕ) : Finset ℕ :=
  (paritySet k b).filter (fun a => (4*k+1).Coprime a)

theorem paritySet_card (k b : ℕ) (hb : b ≤ 1) : (paritySet k b).card=k := by
  classical
  let f : ℕ→ℕ := fun i => 2*i-b
  have hEq : paritySet k b = (Icc 1 k).image f := by
    ext a
    simp only [paritySet,mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨ha,hA⟩,hm⟩
      refine ⟨(a+b)/2,⟨by omega,by omega⟩,?_⟩
      dsimp [f]; omega
    · rintro ⟨i,⟨hi,hI⟩,rfl⟩
      dsimp [f]; omega
  rw [hEq,card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro x hx y hy he
    change x∈Icc 1 k at hx
    change y∈Icc 1 k at hy
    obtain ⟨hx0,hx1⟩ := mem_Icc.mp hx
    obtain ⟨hy0,hy1⟩ := mem_Icc.mp hy
    dsimp [f] at he; omega

theorem parity_counts_add (k b : ℕ) (hb : b ≤ 1) :
    (parityUnits k b).card+(parityNonunits k b).card=k := by
  exact (card_filter_add_card_filter_not (s:=paritySet k b) (fun a => (4*k+1).Coprime a)).trans (paritySet_card k b hb)

/-- A count condition is exactly the supply condition for an arbitrary
same-parity injective matching of nonunits to units. -/
theorem parity_matching_supply (k b : ℕ) (hb : b ≤ 1)
    (hN : (parityNonunits k b).card ≤ k/2) :
    ∃ f : ℕ→ℕ,
      (∀ a∈parityNonunits k b, f a∈parityUnits k b) ∧
      Set.InjOn f (parityNonunits k b : Set ℕ) := by
  classical
  have hsum := parity_counts_add k b hb
  obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq
    (show (parityNonunits k b).card ≤ (parityUnits k b).card by omega)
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

theorem parity_matching_from_counts (k : ℕ)
    (hu : OneUnitAt k)
    (hN : ∀ b ≤ 1,(parityNonunits k b).card ≤ k/2) :
    ∃ P : ℕ→ℕ,ParityMatching k P := by
  classical
  obtain ⟨f0,hf0,hi0⟩ := parity_matching_supply k 0 (by decide) (hN 0 (by decide))
  obtain ⟨f1,hf1,hi1⟩ := parity_matching_supply k 1 (by decide) (hN 1 (by decide))
  let P : ℕ→ℕ := fun a => if a%2=0 then f0 a else f1 a
  have hmem (a : ℕ) (ha : a∈Icc 1 (2*k)) (hna : ¬(4*k+1).Coprime a) :
      P a∈Icc 1 (2*k) ∧ (P a)%2=a%2 ∧ (4*k+1).Coprime (P a) := by
    have hN' : a∈parityNonunits k (a%2) := mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha,rfl⟩,hna⟩
    by_cases h0 : a%2=0
    · rw [h0] at hN'
      obtain ⟨hside,hc⟩ := mem_filter.mp (hf0 a hN')
      obtain ⟨hb,hp⟩ := mem_filter.mp hside
      exact ⟨by simpa [P,h0] using hb,by simpa [P,h0] using hp,by simpa [P,h0] using hc⟩
    · have h1 : a%2=1 := by omega
      rw [h1] at hN'
      obtain ⟨hside,hc⟩ := mem_filter.mp (hf1 a hN')
      obtain ⟨hb,hp⟩ := mem_filter.mp hside
      exact ⟨by simpa [P,h0] using hb,by simpa [P,h0,h1] using hp,by simpa [P,h0] using hc⟩
  refine ⟨P,?_,?_,?_,?_⟩
  · intro a ha hn; exact ⟨(hmem a ha hn).1,(hmem a ha hn).2.1⟩
  · intro a ha hn; exact (hmem a ha hn).2.2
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
    obtain ⟨hp,_,hc⟩ := hmem a ha hna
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
    apply hu
    · exact CompositePairCycles.positive_nonzero hposA
    · exact CompositePairCycles.positive_nonzero hposP
    · intro h; exact hunitA (h ▸ hunitP)
    · intro h; exact positiveLengths_noOpposite _ hposP (h ▸ hposA)
    · exact Or.inr hunitP

theorem parity_matching_necessary (k : ℕ) (P : ℕ→ℕ) (h : ParityMatching k P) :
    ∀ b ≤ 1,(parityNonunits k b).card ≤ k/2 := by
  intro b hb
  have hs := parity_counts_add k b hb
  have hc : (parityNonunits k b).card ≤ (parityUnits k b).card := by
    apply card_le_card_of_injOn P
    · intro a ha
      obtain ⟨hside,hna⟩ := mem_filter.mp ha
      obtain ⟨ha,hpar⟩ := mem_filter.mp hside
      obtain ⟨hb,hp⟩ := h.rangeParity a ha hna
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hp.trans hpar⟩,h.unit a ha hna⟩
    · intro a ha b' hb' he
      obtain ⟨hside,hna⟩ := mem_filter.mp ha
      obtain ⟨ha,_⟩ := mem_filter.mp hside
      obtain ⟨hside',hnb⟩ := mem_filter.mp hb'
      obtain ⟨hb',_⟩ := mem_filter.mp hside'
      exact h.injective a ha b' hb' hna hnb he
  omega

theorem parity_matching_iff_counts (k : ℕ) (hu : OneUnitAt k) :
    (∃ P : ℕ→ℕ,ParityMatching k P) ↔ ∀ b ≤ 1,(parityNonunits k b).card ≤ k/2 :=
  ⟨fun ⟨P,h⟩ => parity_matching_necessary k P h,parity_matching_from_counts k hu⟩

#print axioms paritySet_card
#print axioms parity_counts_add
#print axioms parity_matching_supply
#print axioms parity_matching_from_counts
#print axioms parity_matching_necessary
#print axioms parity_matching_iff_counts
end CompositeParityCountMatching
