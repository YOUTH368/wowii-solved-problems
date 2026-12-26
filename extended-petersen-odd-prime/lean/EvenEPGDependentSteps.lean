/- SPDX-License-Identifier: MIT -/
import EvenEPGSteps
import EvenEPGDependentLabels
set_option warningAsError true
namespace EvenEPG
/-- Actual signed steps of the complete closed walk, including final return to 0. -/
theorem signed_pair_steps_dep {h j : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissibleDependent h sw) (hj : 0 ≤ j) (hu : j < 2*h) :
    OddEPG.StepRep (8*h+1) (label h sw (2*j)) (label h sw (2*j+1))
      (signedStep h sw false j) ∧
    OddEPG.StepRep (8*h+1) (label h sw (2*j+1)) (label h sw (2*nextRank h j))
      (signedStep h sw true j) := by
  rw [label_even,label_odd,label_even]
  unfold OddEPG.StepRep signedStep signedOdd signedEven oddLen evenLen evenIndex nextRank middle
  by_cases h1 : j < h
  · have hs : j ≠ 2*h-1 := by omega
    cases hs' : sw (pairIndex h j) <;> simp_all [pairIndex] <;> omega
  · by_cases h2 : j=2*h-1
    · have hi : pairIndex h j=1 := by rw [pairIndex,if_neg h1]; omega
      have hs' : sw (pairIndex h j)=false := by rw [hi]; exact swapped_closing_false_dep hh ha
      simp_all; omega
    · cases hs' : sw (pairIndex h j) <;> simp_all [pairIndex] <;> omega

#print axioms signed_pair_steps_dep
end EvenEPG
