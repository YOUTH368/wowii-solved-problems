/- SPDX-License-Identifier: MIT -/
import CompositeStrongActualQuotient
import CompositeStrongIsoGrowth
import CompositeNoThreeProduct

namespace CompositeExplicitNonisoGrowth
open Finset CompositeActualFamilyQuotient CompositeStrongActualQuotient
open CompositeCompleteDependentFamily CompositeCompleteSlotMasks CompositeClosedDependentGraphCount
open CompositeNoThreeProduct CompositeStrongIsoGrowth CompositeEPGLayerPreservation

def explicitEvenCount (h : ℕ) : ℕ :=
  if 3∣8*h+1 then closedCount (h/3)
  else 2^(h-(h/3-(2*h+2)/9))*3^(h/3-(2*h+2)/9)

theorem productCount_explicit (h : ℕ) : productCount h=explicitEvenCount h := by
  unfold explicitEvenCount
  split
  · rename_i h3
    let q:=h/3
    have he : h=3*q+1 := by dsimp [q]; omega
    change productCount h=closedCount q
    rw [he,productCount_three q]
  · rename_i hn
    exact product_count_no_three h hn

theorem complete_even_explicit_quotient (h : ℕ) (hh : 2≤h)
    (hm : CirculantMultiplierProperty (2*h)) :
    ∃ G⊆completeGraphFamily h,quotientLower (2*h) (explicitEvenCount h)≤G.card ∧
      (∀ R∈G,AdmissibleClassOne (2*h) R) ∧ NonisoFamily (2*h) G := by
  obtain ⟨G,hsub,hcard,hC,hiso⟩ := complete_even_quotient h hh hm
  rw [productCount_explicit h] at hcard
  exact ⟨G,hsub,hcard,hC,hiso⟩

/-- Under the explicit circulant multiplier classification premise, actual
pairwise nonisomorphic Class-1 EPG families grow at least as 2^(floor(3k/8))
for k≥384. The stronger exact ceiling bound holds simultaneously. -/
theorem strong_noniso_exponential_family (k : ℕ) (hk : 384≤k) (hm : CirculantMultiplierProperty k) :
    ∃ G : Finset (Finset (CompositeActualFamilyQuotient.V k)),
      2^(3*k/8)≤G.card ∧
      quotientLower k (2^(7*k/16-4))≤G.card ∧
      (∀ R∈G,AdmissibleClassOne k R) ∧ NonisoFamily k G := by
  obtain ⟨G,hceil,hprod,hC,hiso⟩ := strong_uniform_noniso_family k (by omega) hm
  exact ⟨G,strong_uniform_iso_at_least k G.card hk hprod,hceil,hC,hiso⟩

#print axioms productCount_explicit
#print axioms complete_even_explicit_quotient
#print axioms strong_noniso_exponential_family
end CompositeExplicitNonisoGrowth
