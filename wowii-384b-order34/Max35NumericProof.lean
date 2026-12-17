import Max35Numeric

namespace Wowii384b.Marking
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem max35_exact_numeric0 : ∀ (n : Fin 128),
    max35Valid (max35Pick 0 (max35Near n)) (max35Mask 0) (max35Near n) := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem max35_exact_numeric1 : ∀ (n : Fin 128),
    max35Valid (max35Pick 1 (max35Near n)) (max35Mask 1) (max35Near n) := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem max35_exact_numeric2 : ∀ (n : Fin 128),
    max35Valid (max35Pick 2 (max35Near n)) (max35Mask 2) (max35Near n) := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem max35_exact_numeric3 : ∀ (n : Fin 128),
    max35Valid (max35Pick 3 (max35Near n)) (max35Mask 3) (max35Near n) := by decide +kernel

theorem max35_exact_numeric (m : Fin 4) (n : NearMask) :
    max35Valid (max35Pick m n) (max35Mask m) n := by
  let j : Fin 128 := ⟨nearCode n,near_code_lt n⟩
  rw [←max35_near_inverse n]
  fin_cases m
  · exact max35_exact_numeric0 j
  · exact max35_exact_numeric1 j
  · exact max35_exact_numeric2 j
  · exact max35_exact_numeric3 j

#print axioms max35_exact_numeric
end Wowii384b.Marking

