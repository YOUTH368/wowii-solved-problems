/- SPDX-License-Identifier: MIT -/
import LowLayerCount
import LowBlockCertificate
import GreedyQuartetActual

namespace LowFamilyActual
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open IntegerSlotTransfer LowLayerCount LowBlockCertificate

/-- Every balanced half of the low direction band is permitted.
No prescribed grouping, local key, or translation is assumed. -/
theorem low_semiprime_factors (h m q : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q)
    (S : Finset (Fin (2*(2*m)))) (hS : S.card=2*m) :
    HasFactors (extendedPetersen (lowLayer h m S)) (2*(2*h)+1) := by
  obtain ⟨B,L,t,hcert,hrec,hL⟩:=low_certificate h m hm hh hp S hS
  rw [←layer_eq_lowLayer h m hm hh S L hL hrec]
  exact integer_slot_factors hcert q hq hq7 hn

theorem low_semiprime_class1 (h m q : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q)
    (S : Finset (Fin (2*(2*m)))) (hS : S.card=2*m) :
    HasChromaticIndex (extendedPetersen (lowLayer h m S)) (2*(2*h)+1) := by
  classical
  exact hasFactors_chromaticIndex _ (low_semiprime_factors h m q hm hh hp hq hq7 hn S hS)

/-- The exact family count is now central binomial, rather than the
product 6^m from independently prescribed quartets. -/
theorem low_family_class1 (h m q : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) :
    (lowFamily h m).card=Nat.choose (4*m) (2*m) ∧
    ∀ R∈lowFamily h m,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  refine ⟨lowFamily_card h m hm hh,?_⟩
  intro R hR
  obtain ⟨S,hS,rfl⟩:=mem_image.mp hR
  exact low_semiprime_class1 h m q hm hh hp hq hq7 hn S (mem_powersetCard.mp hS).2

theorem low_family_linear (h q : ℕ) (hh : 4 ≤ h)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) :
    let m := (h+3)/6
    (lowFamily h m).card=Nat.choose (4*m) (2*m) ∧
    ∀ R∈lowFamily h m,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨hm,hk,hp⟩:=GreedyQuartetActual.linear_budget h hh
  exact low_family_class1 h ((h+3)/6) q hm hk hp hq hq7 hn

theorem low_family_modulus (h q : ℕ) (hh : 4 ≤ h)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) :
    let m := (4*(2*h)+1+23)/48
    (lowFamily h m).card=Nat.choose (4*m) (2*m) ∧
    ∀ R∈lowFamily h m,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  have he : (4*(2*h)+1+23)/48=(h+3)/6 := by omega
  dsimp only
  rw [he]
  exact low_family_linear h q hh hq hq7 hn

#print axioms low_semiprime_factors
#print axioms low_semiprime_class1
#print axioms low_family_class1
#print axioms low_family_linear
#print axioms low_family_modulus
end LowFamilyActual
