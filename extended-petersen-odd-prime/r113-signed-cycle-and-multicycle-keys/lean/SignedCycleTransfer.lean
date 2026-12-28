/- SPDX-License-Identifier: MIT -/
import SignedCycleKey
import EqualSupportMatching

namespace SignedCycleTransfer
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open SignedCycleKey

/-- A signed-permutation certificate on reduced lengths is enough for an
actual keyed factorization, even when the permutation has several cycles.
No extra vertex collision or common-support condition is assumed. -/
theorem semiprime_signed_cycle_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (d : Bool→Fin k→V k)
    (hi : Function.Injective (fun x : Bool×Fin k=>d x.1 x.2))
    (hm : ∀ b i,d b i∈positiveLengths (4*k+1))
    (ho : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (a : Fin k→V k) (p : Fin k≃Fin k)
    (hl : ∀ i,SameFold (a i+a i) (d false i))
    (hr : ∀ i,SameFold (a i+a (p i)) (d true i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  have ha := signedEndpoint_injective a (d false)
    (fun i j h=>congrArg Prod.snd (hi (a₁:=(false,i)) (a₂:=(false,j)) h)) (hm false) hl
  exact EqualSupportMatching.semiprime_matching_factors k q hq hq7 hn d hi hm ho (cycleMatch a p)
    (matching_injective a p ha) (matching_range a p) (signed_edges a p d hl hr)

theorem semiprime_signed_cycle_class1 (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (d : Bool→Fin k→V k)
    (hi : Function.Injective (fun x : Bool×Fin k=>d x.1 x.2))
    (hm : ∀ b i,d b i∈positiveLengths (4*k+1))
    (ho : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (a : Fin k→V k) (p : Fin k≃Fin k)
    (hl : ∀ i,SameFold (a i+a i) (d false i))
    (hr : ∀ i,SameFold (a i+a (p i)) (d true i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (semiprime_signed_cycle_factors k q hq hq7 hn d hi hm ho a p hl hr)

#print axioms semiprime_signed_cycle_factors
#print axioms semiprime_signed_cycle_class1
end SignedCycleTransfer
