/- SPDX-License-Identifier: MIT -/
import CompositeBandMaskCount
import CompositeOddLayerThreeCount

namespace CompositeVariableOddFamily
open Finset CompositeBandMaskCount CompositeOddLayerThreeCount
open CompositeVariablePairGraph CompositeVariablePairCapacity CompositeVariablePairPrimeThree
open CompositeWideAllowedRanks CompositeOddPowerSwapCount EPGGraph EPGOrbit EPGHole EPGGeneral
open OddEPG
open scoped BigOperators

noncomputable section

theorem allowed_subset (k : ℕ) : oddAllowedRanks k⊆Icc 1 k := by
  classical
  exact filter_subset _ _

theorem allowed_nonzero (k : ℕ) (T : Finset ℕ) (ht : T⊆oddAllowedRanks k) : 0∉T := by
  intro h
  have := mem_Icc.mp (allowed_subset k (ht h))
  omega

theorem allowed_switches (k : ℕ) (T : Finset ℕ) (ht : T⊆oddAllowedRanks k) :
    ∀ i∈T,oddAllowed k (i:ℤ) := by
  classical
  intro i hi
  exact (mem_filter.mp (ht hi)).2

def activeCount (k : ℕ) : ℕ :=
  (gainRanks (oddAllowedRanks k)).card+(lossRanks (oddAllowedRanks k)).card

def binomialBandCount (k : ℕ) : ℕ :=
  2^(neutralRanks (oddAllowedRanks k)).card *
    ∑ s∈(range (activeCount k+1)).filter (capacityBand k (lossRanks (oddAllowedRanks k)).card),
      (activeCount k).choose s

def variableMasks (k : ℕ) : Finset (Finset ℕ) :=
  bandMasks (gainRanks (oddAllowedRanks k)) (lossRanks (oddAllowedRanks k)) (neutralRanks (oddAllowedRanks k))
    (capacityBand k (lossRanks (oddAllowedRanks k)).card)

theorem variableMasks_mem (k : ℕ) (T : Finset ℕ) (h3 : 3∣4*k+1) :
    T∈variableMasks k ↔ T⊆oddAllowedRanks k ∧ ∀ b,PrimeCapacity (4*k+1) (oddLayerSet k T b) := by
  unfold variableMasks bandMasks
  rw [rank_classes_cover,mem_filter,mem_powerset]
  constructor
  · rintro ⟨ht,hp⟩
    exact ⟨ht,(odd_capacity_iff_band k _ T (allowed_subset k) ht h3).mpr hp⟩
  · rintro ⟨ht,hp⟩
    exact ⟨ht,(odd_capacity_iff_band k _ T (allowed_subset k) ht h3).mp hp⟩

theorem variableMasks_count (k : ℕ) : (variableMasks k).card=binomialBandCount k := by
  obtain ⟨hab,hac,hbc⟩ := rank_classes_disjoint (oddAllowedRanks k)
  unfold variableMasks binomialBandCount activeCount
  rw [bandMasks_card _ _ _ _ hab hac hbc,card_union_of_disjoint hab]

def variableFamily (k : ℕ) : Finset (Finset (ZMod (4*k+1))) :=
  (variableMasks k).image (oddSafeLayer k)

theorem variableFamily_mem (k : ℕ) (R : Finset (ZMod (4*k+1))) (h3 : 3∣4*k+1) :
    R∈variableFamily k ↔ ∃ T⊆oddAllowedRanks k,
      (∀ b,PrimeCapacity (4*k+1) (oddLayerSet k T b)) ∧ oddSafeLayer k T=R := by
  unfold variableFamily
  simp only [mem_image,variableMasks_mem k _ h3]
  constructor
  · rintro ⟨T,⟨hT,hCap⟩,he⟩
    exact ⟨T,hT,hCap,he⟩
  · rintro ⟨T,hT,hCap,he⟩
    exact ⟨T,⟨hT,hCap⟩,he⟩

theorem variableFamily_card (k : ℕ) (h3 : 3∣4*k+1) :
    (variableFamily k).card=binomialBandCount k := by
  have hI : Set.InjOn (oddSafeLayer k) ↑(variableMasks k) := by
    apply (oddSafeLayer_injOn_powerset k (oddAllowedRanks k) (fun a ha=>mem_Icc.mp (allowed_subset k ha))).mono
    intro T hT
    exact mem_powerset.mpr ((variableMasks_mem k T h3).mp hT).1
  rw [variableFamily,card_image_of_injOn hI,variableMasks_count]

theorem variableFamily_actual (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hp : (4*k+1).primeFactors.card≤2) (h3 : 3∣4*k+1) :
    ∀ R∈variableFamily k,HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  intro R hR
  obtain ⟨T,hT,hcap,rfl⟩ := (variableFamily_mem k R h3).mp hR
  exact capacity_odd_actual k hk hodd T (allowed_nonzero k T hT) (allowed_switches k T hT) hp hcap

theorem allAllowed_no_three (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hp : (4*k+1).primeFactors.card≤2) (hn3 : ¬3∣4*k+1) :
    (oddSafeFamily k (oddAllowedRanks k)).card=2^(oddAllowedRanks k).card ∧
      ∀ R∈oddSafeFamily k (oddAllowedRanks k),HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  refine ⟨oddSafeFamily_card k _ (fun a ha=>mem_Icc.mp (allowed_subset k ha)),?_⟩
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  have ht := mem_powerset.mp hT
  exact odd_actual_no_three k hk hodd T (allowed_nonzero k T ht) (allowed_switches k T ht) hp hn3

theorem capacityBand_integer (k b s : ℕ) (hb : b≤(k+1)/3) :
    capacityBand k b s ↔
      ((2*k/3:ℕ):ℤ)-(k/2:ℕ)+b-( (k+1)/3:ℕ)≤(s:ℤ) ∧
      (s:ℤ)≤((k/2:ℕ):ℤ)+b-((k+1)/3:ℕ) := by
  unfold capacityBand
  omega

theorem lossAllowed_le_base (k : ℕ) :
    (lossRanks (oddAllowedRanks k)).card≤(k+1)/3 := by
  rw [←baseRanks_card k]
  apply card_le_card
  intro i hi
  obtain ⟨hU,hm⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨allowed_subset k hU,hm⟩

def lowerBand (k : ℕ) : ℤ :=
  ((2*k/3:ℕ):ℤ)-(k/2:ℕ)+(lossRanks (oddAllowedRanks k)).card-((k+1)/3:ℕ)

def upperBand (k : ℕ) : ℤ :=
  ((k/2:ℕ):ℤ)+(lossRanks (oddAllowedRanks k)).card-((k+1)/3:ℕ)

theorem binomialBandCount_explicit (k : ℕ) :
    binomialBandCount k=2^(neutralRanks (oddAllowedRanks k)).card *
      ∑ s∈(range (activeCount k+1)).filter (fun s : ℕ=>lowerBand k≤(s:ℤ) ∧ (s:ℤ)≤upperBand k),
        (activeCount k).choose s := by
  unfold binomialBandCount
  have he : (range (activeCount k+1)).filter (capacityBand k (lossRanks (oddAllowedRanks k)).card) =
      (range (activeCount k+1)).filter (fun s : ℕ=>lowerBand k≤(s:ℤ) ∧ (s:ℤ)≤upperBand k) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hr,hp⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hr,(capacityBand_integer k _ s (lossAllowed_le_base k)).mp hp⟩
    · intro hs
      obtain ⟨hr,hp⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hr,(capacityBand_integer k _ s (lossAllowed_le_base k)).mpr hp⟩
  rw [he]

#print axioms allowed_subset
#print axioms allowed_nonzero
#print axioms allowed_switches
#print axioms variableMasks_mem
#print axioms variableMasks_count
#print axioms variableFamily_mem
#print axioms variableFamily_card
#print axioms variableFamily_actual
#print axioms allAllowed_no_three
#print axioms capacityBand_integer
#print axioms lossAllowed_le_base
#print axioms binomialBandCount_explicit
end
end CompositeVariableOddFamily
