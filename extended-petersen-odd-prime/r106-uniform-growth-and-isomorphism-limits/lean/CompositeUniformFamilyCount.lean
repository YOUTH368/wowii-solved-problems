/- SPDX-License-Identifier: MIT -/
import CompositeActualFamilyQuotient

namespace CompositeUniformFamilyCount
open Finset EPGGraph EPGOrbit OddEPG EPGHole
open CompositeActualFamilyQuotient CompositeCompleteDependentFamily CompositeCompleteSlotMasks
open CompositeWideRankGraph CompositeWideAllowedRanks CompositeWideMaskBounds
open CompositeFreeSlotActualFamily CompositeIsomorphismQuotient CompositeEPGLayerPreservation

theorem free_masks_subset_complete (h : ℕ) (hh : 2≤h) :
    EvenFreeSlotMasks.freeMasks h⊆completeRankMasks h := by
  intro T hT
  exact (completeRankMasks_iff h hh T).mpr
    ⟨(EvenFreeSlotMasks.freeMasks_properties h T hT).1,
      free_mask_admissible h T hT,free_mask_compatible h hh T hT⟩

theorem complete_even_uniform_lower (h : ℕ) (hh : 2≤h) :
    2^(5*h/6-1)≤productCount h := by
  have hc := card_le_card (free_masks_subset_complete h hh)
  rw [EvenFreeSlotMasks.freeMasks_count_explicit,completeRankMasks_card] at hc
  apply le_trans _ hc
  apply Nat.pow_le_pow_right (by decide)
  have he := EvenFreeSlotMasks.exponent_lower h
  omega

theorem odd_exponent_uniform_lower (k : ℕ) (hk : 3≤k) (hodd : k%2=1) :
    5*k/12-6≤oddExponent k := by
  have he := odd_exponent_lower k hk hodd
  change 2*((k-1)/3)-badQuota k ((k-1)/3)-4≤oddExponent k at he
  have hbad : badQuota k ((k-1)/3)≤(((k-1)/3)+1)/3 := by
    unfold badQuota
    split <;> omega
  omega

/-- One uniform literal-set lower bound across every modulus n=4k+1,
with no prime or multiplier assumption. -/
theorem uniform_literal_family (k : ℕ) (hk : 3≤k) :
    ∃ F : Finset (Finset (CompositeActualFamilyQuotient.V k)),
      2^(5*k/12-6)≤F.card ∧ ∀ R∈F,AdmissibleClassOne k R := by
  by_cases ho : k%2=1
  · refine ⟨wideOddFamily k,?_,wide_odd_admissible k hk ho⟩
    rw [wide_odd_count]
    exact Nat.pow_le_pow_right (by decide) (odd_exponent_uniform_lower k hk ho)
  · let h:=k/2
    have hh : 2≤h := by dsimp [h]; omega
    have he : k=2*h := by dsimp [h]; omega
    rw [he]
    refine ⟨completeGraphFamily h,?_,complete_family_admissible h hh⟩
    rw [completeGraphFamily_card h hh]
    apply le_trans _ (complete_even_uniform_lower h hh)
    apply Nat.pow_le_pow_right (by decide)
    omega

theorem quotientLower_mono (k M N : ℕ) (hMN : M≤N) :
    quotientLower k M≤quotientLower k N := by
  unfold quotientLower
  exact Nat.div_le_div_right (by omega)

/-- The EPG-specific reduction is proved; the circulant multiplier property
is retained as an explicit theorem hypothesis. Both exact ceiling and
a polynomial-loss bound hold for the same representative family. -/
theorem uniform_noniso_family (k : ℕ) (hk : 3≤k) (hm : CirculantMultiplierProperty k) :
    ∃ G : Finset (Finset (CompositeActualFamilyQuotient.V k)),
      quotientLower k (2^(5*k/12-6))≤G.card ∧
      2^(5*k/12-6)≤(4*k+1)*G.card ∧
      (∀ R∈G,AdmissibleClassOne k R) ∧ NonisoFamily k G := by
  obtain ⟨F,hF,hC⟩ := uniform_literal_family k hk
  obtain ⟨G,hsub,hcard,hiso⟩ := distinct_iso_representatives (n:=4*k+1)
    (by omega) (by omega) k (hr_from_circulant k (by omega) hm) F
    (fun R hR=>⟨(hC R hR).1,(hC R hR).2.1⟩)
  have hprod : 2^(5*k/12-6)≤(4*k+1).totient*G.card := hF.trans hcard
  have hphi : 0<(4*k+1).totient := Nat.totient_pos.mpr (by omega)
  have hceil : quotientLower k (2^(5*k/12-6))≤G.card := by
    unfold quotientLower
    apply (Nat.div_le_iff_le_mul hphi).mpr
    rw [mul_comm G.card (4*k+1).totient]
    omega
  refine ⟨G,hceil,hprod.trans ?_,fun R hR=>hC R (hsub hR),hiso⟩
  exact Nat.mul_le_mul_right _ (Nat.totient_le _)

#print axioms free_masks_subset_complete
#print axioms complete_even_uniform_lower
#print axioms odd_exponent_uniform_lower
#print axioms uniform_literal_family
#print axioms quotientLower_mono
#print axioms uniform_noniso_family
end CompositeUniformFamilyCount
