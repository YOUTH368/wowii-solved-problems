/- SPDX-License-Identifier: MIT -/
import CompositeDependentChoiceCount
import CompositeEvenSlotCriterion

namespace CompositeDependentCompositeCount
open Finset EPGHole EPGGraph
open CompositeDependentChoiceCount CompositeEvenSlotCriterion

/-- The entire previously prime-only dependent key family now works for
all odd moduli n=8h+1 not divisible by 3. No external BFM hypothesis. -/
theorem dependent_composite_count (h : ℕ) (hh : 2 ≤ h) (hn : ¬3 ∣ (8*h+1)) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      F.card=2^(h-(h/3-(2*h+2)/9))*3^(h/3-(2*h+2)/9) ∧
      ∀ S∈F,HasChromaticIndex (extendedPetersen S) (2*(2*h)+1) := by
  refine ⟨dependentChoiceFamily h,dependentChoiceFamily_simple_card h (by omega),?_⟩
  exact dependentChoiceFamily_class1 h (by omega) (fun p=>dependent_slots_no_three h hh _ (choiceSwap_admissible _ _) hn)

#print axioms dependent_composite_count
end CompositeDependentCompositeCount
