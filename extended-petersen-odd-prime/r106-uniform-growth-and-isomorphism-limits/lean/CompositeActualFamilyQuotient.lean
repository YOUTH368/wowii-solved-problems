/- SPDX-License-Identifier: MIT -/
import CompositeClosedDependentGraphCount
import CompositeWideRankGraph
import CompositeMixedNonisomorphic
import CompositeEPGLayerPreservation

namespace CompositeActualFamilyQuotient
open Finset EPGGraph EPGOrbit EPGHole OddEPG EvenEPG EPGGeneral
open CompositeCompleteDependentFamily CompositeCompleteSlotMasks CompositeClosedDependentGraphCount
open CompositeWideRankGraph CompositeWideRankMasks CompositeWideAllowedRanks
open CompositeDependentMaskFamilies CompositeSafeSwapCount CompositeOddPowerSwapCount
open CompositeIsomorphismQuotient CompositeEPGLayerPreservation

abbrev V (k : ℕ) := ZMod (4*k+1)
def AdmissibleClassOne (k : ℕ) (R : Finset (V k)) : Prop :=
  R⊆positiveLengths (4*k+1) ∧ R.card=k ∧
    HasChromaticIndex (extendedPetersen R) (2*k+1)

def NonisoFamily (k : ℕ) (G : Finset (Finset (V k))) : Prop :=
  ∀ R∈G,∀ S∈G,R≠S → ¬Nonempty (extendedPetersen R ≃g extendedPetersen S)

def quotientLower (k M : ℕ) : ℕ :=
  (M+(4*k+1).totient-1)/(4*k+1).totient

theorem dependentLayer_admissible (h : ℕ) (hh : 1≤h) (T : Finset ℕ) :
    dependentLayer h T⊆positiveLengths (4*(2*h)+1) ∧ (dependentLayer h T).card=2*h := by
  exact CompositeMixedNonisomorphic.safeLayer_admissible h hh T

theorem complete_family_admissible (h : ℕ) (hh : 2≤h) :
    ∀ R∈completeGraphFamily h,AdmissibleClassOne (2*h) R := by
  intro R hR
  obtain ⟨T,_,ha,hg,rfl⟩ := (completeGraphFamily_mem_iff h hh R).mp hR
  obtain ⟨hsub,hcard⟩ := dependentLayer_admissible h (by omega) T
  exact ⟨hsub,hcard,CompositeBroadSignedFamily.dependent_even_actual h _ (by omega) ha hg⟩

theorem wide_odd_admissible (k : ℕ) (hk : 3≤k) (hodd : k%2=1) :
    ∀ R∈wideOddFamily k,AdmissibleClassOne k R := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  exact ⟨prescribedLengths_subset k (subsetSwitch T),prescribedLengths_card k (subsetSwitch T),
    wide_odd_actual k hk hodd _ (mem_image.mpr ⟨T,hT,rfl⟩)⟩

/-- The only classification hypothesis is the explicitly stated circulant
multiplier property; the EPG layer-preservation implication is proved in R104. -/
theorem quotient_family (k : ℕ) (hk : 2≤k) (hm : CirculantMultiplierProperty k)
    (F : Finset (Finset (V k))) (hF : ∀ R∈F,AdmissibleClassOne k R) :
    ∃ G⊆F,quotientLower k F.card≤G.card ∧
      (∀ R∈G,AdmissibleClassOne k R) ∧ NonisoFamily k G := by
  obtain ⟨G,hsub,hcard,hiso⟩ := distinct_iso_ceiling (n:=4*k+1) (by omega) (by omega)
    k (hr_from_circulant k hk hm) F (fun R hR=>⟨(hF R hR).1,(hF R hR).2.1⟩)
  exact ⟨G,hsub,hcard,fun R hR=>hF R (hsub hR),hiso⟩

theorem complete_even_quotient (h : ℕ) (hh : 2≤h)
    (hm : CirculantMultiplierProperty (2*h)) :
    ∃ G⊆completeGraphFamily h,quotientLower (2*h) (productCount h)≤G.card ∧
      (∀ R∈G,AdmissibleClassOne (2*h) R) ∧ NonisoFamily (2*h) G := by
  obtain ⟨G,hsub,hcard,hG,hiso⟩ := quotient_family (2*h) (by omega) hm
    (completeGraphFamily h) (complete_family_admissible h hh)
  rw [completeGraphFamily_card h hh] at hcard
  exact ⟨G,hsub,hcard,hG,hiso⟩

theorem closed_even_quotient (q : ℕ) (hq : 1≤q)
    (hm : CirculantMultiplierProperty (2*(3*q+1))) :
    ∃ G⊆completeGraphFamily (3*q+1),quotientLower (2*(3*q+1)) (closedCount q)≤G.card ∧
      (∀ R∈G,AdmissibleClassOne (2*(3*q+1)) R) ∧ NonisoFamily (2*(3*q+1)) G := by
  obtain ⟨G,hsub,hcard,hG,hiso⟩ := complete_even_quotient (3*q+1) (by omega) hm
  rw [productCount_three q] at hcard
  exact ⟨G,hsub,hcard,hG,hiso⟩

noncomputable def oddExponent (k : ℕ) : ℕ :=
  (goodRanks k (oddAllowedRanks k)).card+(fullBadBlocks k (oddAllowedRanks k)).card

theorem broad_odd_quotient (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hm : CirculantMultiplierProperty k) :
    ∃ G⊆wideOddFamily k,quotientLower k (2^oddExponent k)≤G.card ∧
      (∀ R∈G,AdmissibleClassOne k R) ∧ NonisoFamily k G := by
  obtain ⟨G,hsub,hcard,hG,hiso⟩ := quotient_family k (by omega) hm
    (wideOddFamily k) (wide_odd_admissible k hk hodd)
  rw [wide_odd_count] at hcard
  exact ⟨G,hsub,hcard,hG,hiso⟩

#print axioms dependentLayer_admissible
#print axioms complete_family_admissible
#print axioms wide_odd_admissible
#print axioms quotient_family
#print axioms complete_even_quotient
#print axioms closed_even_quotient
#print axioms broad_odd_quotient
end CompositeActualFamilyQuotient
