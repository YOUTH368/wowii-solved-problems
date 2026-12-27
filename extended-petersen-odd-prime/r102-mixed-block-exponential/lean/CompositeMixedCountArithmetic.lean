/- SPDX-License-Identifier: MIT -/
import CompositeMixedMaskCount

namespace CompositeMixedCountArithmetic
open Finset CompositeMixedBlockBits CompositeMixedMaskCount

def badBlocks (k : ℕ) : Finset ℕ := (range (k/16)).filter (badBlock k)

theorem badBlock_mod_three (k j : ℕ) (hj : j < k/16) :
    badBlock k j ↔ 3∣(4*k+1) ∧ j%3=1 := by
  unfold badBlock
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1,by have h3:=Nat.mod_eq_zero_of_dvd h1; omega⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1,by have h3:=Nat.mod_eq_zero_of_dvd h1; omega⟩

theorem badBlocks_card (k : ℕ) :
    (badBlocks k).card=if 3∣(4*k+1) then (k/16+1)/3 else 0 := by
  by_cases hd : 3∣(4*k+1)
  · rw [if_pos hd]
    have he : badBlocks k=((range ((k/16+1)/3)).image (fun j=>3*j+1)) := by
      ext j
      unfold badBlocks
      simp only [mem_filter,mem_range,mem_image]
      constructor
      · rintro ⟨hj,hb⟩
        have h := (badBlock_mod_three k j hj).mp hb
        exact ⟨j/3,by omega,by omega⟩
      · rintro ⟨l,hl,rfl⟩
        have hj : 3*l+1 < k/16 := by omega
        exact ⟨hj,(badBlock_mod_three k _ hj).mpr ⟨hd,by omega⟩⟩
    rw [he,card_image_of_injective,card_range]
    intro a b h
    change 3*a+1=3*b+1 at h
    omega
  · rw [if_neg hd]
    have he : badBlocks k=∅ := by
      ext j
      simp [badBlocks,badBlock,hd]
    simp [he]

theorem goodBlocks_card (k : ℕ) :
    (goodBlocks k).card=k/16-(if 3∣(4*k+1) then (k/16+1)/3 else 0) := by
  have h : (goodBlocks k).card+(badBlocks k).card=k/16 := by
    unfold goodBlocks badBlocks
    simpa [add_comm] using card_filter_add_card_filter_not (s:=range (k/16)) (p:=badBlock k)
  rw [badBlocks_card] at h
  omega

/-- Exact exponent of the mixed-bit construction. This is not the
cardinality of all valid EPG connection sets. -/
theorem mixedMasks_card_explicit (k : ℕ) :
    (mixedMasks k).card=
      2^(2*(k/16)-(if 3∣(4*k+1) then (k/16+1)/3 else 0)) := by
  rw [mixedMasks_card,goodBlocks_card]
  have h : (if 3∣(4*k+1) then (k/16+1)/3 else 0)≤k/16 := by
    split <;> omega
  congr 1
  omega

#print axioms badBlock_mod_three
#print axioms badBlocks_card
#print axioms goodBlocks_card
#print axioms mixedMasks_card_explicit
end CompositeMixedCountArithmetic
