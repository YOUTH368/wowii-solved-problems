/- SPDX-License-Identifier: MIT -/
import CompositeMixedActualFamily
import CompositeMixedCountArithmetic

namespace CompositeMixedGraphCount
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral
open CompositeMixedActualFamily CompositeMixedCountArithmetic CompositeMixedMaskCount

/-- Exact literal connection-set count of the mixed-block construction.
At an odd modulus divisible by three, precisely one third of the
consecutive high blocks (with the exact finite endpoint correction)
must retain a common switch bit. -/
theorem mixed_graph_count (k : ℕ) (hk : 32 ≤ k) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^(2*(k/16)-(if 3∣(4*k+1) then (k/16+1)/3 else 0)) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨F,hF,hG⟩ := mixed_block_actual_family k hk
  have he := (mixedMasks_card k).symm.trans (mixedMasks_card_explicit k)
  exact ⟨F,hF.trans he,hG⟩

theorem mixed_graph_count_no_three (k : ℕ) (hk : 32 ≤ k) (h3 : ¬3∣(4*k+1)) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^(2*((4*k+1)/64)) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨F,hF,hG⟩ := mixed_graph_count k hk
  rw [if_neg h3,Nat.sub_zero] at hF
  have he : k/16=(4*k+1)/64 := by omega
  exact ⟨F,by simpa only [he] using hF,hG⟩

theorem mixed_graph_count_three (k : ℕ) (hk : 32 ≤ k) (h3 : 3∣(4*k+1)) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      F.card=2^(2*((4*k+1)/64)-(((4*k+1)/64)+1)/3) ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  obtain ⟨F,hF,hG⟩ := mixed_graph_count k hk
  rw [if_pos h3] at hF
  have he : k/16=(4*k+1)/64 := by omega
  exact ⟨F,by simpa only [he] using hF,hG⟩

#print axioms mixed_graph_count
#print axioms mixed_graph_count_no_three
#print axioms mixed_graph_count_three
end CompositeMixedGraphCount
