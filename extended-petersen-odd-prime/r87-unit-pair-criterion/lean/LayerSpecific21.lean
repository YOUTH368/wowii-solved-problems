/- SPDX-License-Identifier: MIT -/
import LayerSpecificEPG
import Mathlib.Tactic.FinCases

namespace LayerSpecific21
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG CompositeFourPrimeEPG CompositeUnitNormalize LayerSpecificEPG

def d21 (b : Bool) (i : Fin 5) : ZMod 21 :=
  if b then (![2,4,8,6,9] : Fin 5 → ZMod 21) i
  else (![1,3,5,10,7] : Fin 5 → ZMod 21) i

def f21 : Fin 10 → ZMod 21 := ![0,1,3,6,10,15,2,13,19,12]

/-- Explicit example outside universal totient and R86 modulus scope:
the two actual layers each have two nonunit lengths. This is a finite
illustration of the more general layer-specific criterion, not a claim
of discovering a new finite graph classification. -/
theorem layer_counts21 : ∀ b,
    (((univ : Finset (Fin 5)).image (fun i => (d21 b i).val)).filter
      (fun a => ¬ (21:ℕ).Coprime a)).card ≤ 5/2 := by decide

theorem threshold_fails21 : ¬ 3*5+5%2 ≤ (21:ℕ).totient := by decide

theorem actual_graph21 (hu : OneUnitAt 5) :
    HasChromaticIndex (extendedPetersen ({1,3,5,7,10} : Finset (ZMod 21))) 11 := by
  have hd : slotLengthSet (d21 false) = ({1,3,5,7,10} : Finset (ZMod 21)) := by decide
  rw [← hd]
  exact layer_count_rainbow_chromaticIndex 5 (by decide) hu d21 layer_counts21
    (by decide) (by decide) (by decide) f21 (by decide) (by decide)

#print axioms layer_counts21
#print axioms threshold_fails21
#print axioms actual_graph21
end LayerSpecific21
