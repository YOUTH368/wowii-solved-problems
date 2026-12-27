/- SPDX-License-Identifier: MIT -/
import CompositeUniformFamilyCount
import CompositeStrongUniformCount

namespace CompositeStrongActualQuotient
open Finset EPGGraph EPGOrbit OddEPG EPGHole
open CompositeActualFamilyQuotient CompositeUniformFamilyCount
open CompositeCompleteDependentFamily CompositeCompleteSlotMasks CompositeClosedDependentGraphCount
open CompositeWideRankGraph CompositeWideRankMasks CompositeWideAllowedRanks
open CompositeStrongUniformCount CompositeIsomorphismQuotient CompositeEPGLayerPreservation

theorem wide_even_admissible (h : ℕ) (hh : 1≤h) :
    ∀ R∈wideEvenFamily h,AdmissibleClassOne (2*h) R := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  obtain ⟨hs,hc⟩ := CompositeMixedNonisomorphic.safeLayer_admissible h hh T
  exact ⟨hs,hc,wide_even_actual h hh _ (mem_image.mpr ⟨T,hT,rfl⟩)⟩

theorem complete_even_strong_lower (h : ℕ) (hh : 2≤h) :
    2^(7*(2*h)/16-4)≤productCount h := by
  by_cases h3 : 3∣8*h+1
  · let q:=h/3
    have he : h=3*q+1 := by dsimp [q]; omega
    rw [he,productCount_three q]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (closed_count_lower q)
  · have hc := card_le_card (free_masks_subset_complete h hh)
    rw [EvenFreeSlotMasks.freeMasks_count_no_three h h3,completeRankMasks_card] at hc
    exact (Nat.pow_le_pow_right (by decide) (show 7*(2*h)/16-4≤h by omega)).trans hc

theorem odd_exponent_strong_lower (k : ℕ) (hk : 3≤k) (hodd : k%2=1) :
    7*k/16-4≤oddExponent k :=
  (odd_exponent_strong k hk).trans (odd_exponent_lower k hk hodd)

/-- Stronger unconditional all-order bound, retaining the exact graph
admissibility needed to apply the classification quotient. -/
theorem strong_actual_literal_family (k : ℕ) (hk : 2≤k) :
    ∃ F : Finset (Finset (CompositeActualFamilyQuotient.V k)),
      2^(7*k/16-4)≤F.card ∧ ∀ R∈F,AdmissibleClassOne k R := by
  by_cases ho : k%2=1
  · have h3 : 3≤k := by omega
    refine ⟨wideOddFamily k,?_,wide_odd_admissible k h3 ho⟩
    rw [wide_odd_count]
    exact Nat.pow_le_pow_right (by decide) (odd_exponent_strong_lower k h3 ho)
  · let h:=k/2
    have hh : 1≤h := by dsimp [h]; omega
    have he : k=2*h := by dsimp [h]; omega
    rw [he]
    by_cases h1 : h=1
    · rw [h1]
      refine ⟨wideEvenFamily 1,?_,wide_even_admissible 1 (by omega)⟩
      rw [wide_even_count 1 (by omega)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have h2 : 2≤h := by omega
      refine ⟨completeGraphFamily h,?_,complete_family_admissible h h2⟩
      rw [completeGraphFamily_card h h2]
      exact complete_even_strong_lower h h2

/-- Conditional all-order quotient of the stronger actual literal family. -/
theorem strong_uniform_noniso_family (k : ℕ) (hk : 2≤k) (hm : CirculantMultiplierProperty k) :
    ∃ G : Finset (Finset (CompositeActualFamilyQuotient.V k)),
      quotientLower k (2^(7*k/16-4))≤G.card ∧
      2^(7*k/16-4)≤(4*k+1)*G.card ∧
      (∀ R∈G,AdmissibleClassOne k R) ∧ NonisoFamily k G := by
  obtain ⟨F,hF,hC⟩ := strong_actual_literal_family k hk
  obtain ⟨G,hsub,hcard,hiso⟩ := distinct_iso_representatives (n:=4*k+1)
    (by omega) (by omega) k (hr_from_circulant k hk hm) F
    (fun R hR=>⟨(hC R hR).1,(hC R hR).2.1⟩)
  have hprod : 2^(7*k/16-4)≤(4*k+1).totient*G.card := hF.trans hcard
  have hphi : 0<(4*k+1).totient := Nat.totient_pos.mpr (by omega)
  have hceil : quotientLower k (2^(7*k/16-4))≤G.card := by
    unfold quotientLower
    apply (Nat.div_le_iff_le_mul hphi).mpr
    rw [mul_comm G.card (4*k+1).totient]
    omega
  exact ⟨G,hceil,hprod.trans (Nat.mul_le_mul_right _ (Nat.totient_le _)),
    fun R hR=>hC R (hsub hR),hiso⟩

#print axioms wide_even_admissible
#print axioms complete_even_strong_lower
#print axioms odd_exponent_strong_lower
#print axioms strong_actual_literal_family
#print axioms strong_uniform_noniso_family
end CompositeStrongActualQuotient
