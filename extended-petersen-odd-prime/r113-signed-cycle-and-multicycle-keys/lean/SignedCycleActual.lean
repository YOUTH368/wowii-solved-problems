/- SPDX-License-Identifier: MIT -/
import SignedCycleArithmetic
import SignedCycleTransfer

namespace SignedCycleActual
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open SignedCycleKey SignedCycleArithmetic SignedCycleTransfer

/-- The raw arithmetic test contains no explicit graph hypotheses or key
coverage conditions. It yields the actual Class-1 semiprime graph. -/
theorem raw_signed_cycle_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (a : Fin k→V k) (p : Fin k≃Fin k)
    (hz : ∀ b i,cycleRaw a p b i≠0)
    (hd : ∀ i j : Bool×Fin k, SameFold (cycleRaw a p i.1 i.2) (cycleRaw a p j.1 j.2) → i=j) :
    HasFactors (extendedPetersen (slotLengthSet (cycleLengths a p false))) (2*k+1) := by
  obtain ⟨hi,hm,ho⟩ := cycle_certificate a p hz hd
  apply semiprime_signed_cycle_factors k q hq hq7 hn (cycleLengths a p) hi hm ho a p
  · intro i
    exact fold_class (cycleRaw a p false i)
  · intro i
    exact fold_class (cycleRaw a p true i)

theorem raw_signed_cycle_class1 (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (a : Fin k→V k) (p : Fin k≃Fin k)
    (hz : ∀ b i,cycleRaw a p b i≠0)
    (hd : ∀ i j : Bool×Fin k, SameFold (cycleRaw a p i.1 i.2) (cycleRaw a p j.1 j.2) → i=j) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (cycleLengths a p false))) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (raw_signed_cycle_factors k q hq hq7 hn a p hz hd)

theorem raw_no_short_cycles {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k)
    (hz : ∀ b i,cycleRaw a p b i≠0)
    (hd : ∀ i j : Bool×Fin k, SameFold (cycleRaw a p i.1 i.2) (cycleRaw a p j.1 j.2) → i=j) :
    (∀ i,p i≠i) ∧ (∀ i,p (p i)≠i) := by
  obtain ⟨hi,hm,_⟩ := cycle_certificate a p hz hd
  exact no_short_cycles a p (cycleLengths a p) hi hm
    (fun i=>fold_class (cycleRaw a p false i)) (fun i=>fold_class (cycleRaw a p true i))

#print axioms raw_signed_cycle_factors
#print axioms raw_signed_cycle_class1
#print axioms raw_no_short_cycles
end SignedCycleActual
