import H32NumRows
import H32Numeric
import MultiCapLocal34

namespace Wowii384b.Marking
open Finset Wowii384b.Kernel

theorem h32_score_false (p k d g : ℕ) (hp : 30≤p ∧ p≤32) (hk : 18≤k ∧ k≤20) (hd : d≤12) :
    h32Score p k d g false=availableSlotWeight p d k g := by
  have h := h32_num_rows p k d hp hk hd
  by_cases h2 : 2≤g
  · simp only [h32Score,availableSlotWeight,if_pos h2,fastGuarded_eq]
  · simp only [h32Score,availableSlotWeight,if_neg h2,Bool.false_eq_true,if_false,Nat.add_zero,h.1,h.2.1]

theorem h32_score_true (p k d g : ℕ) (hp : 30≤p ∧ p≤32) (hk : 18≤k ∧ k≤20) (hd : d≤12) :
    h32Score p k d g true=rescueFamilyWeight p k d g 1 := by
  have h := h32_num_rows p k d hp hk hd
  by_cases h2 : 2≤g
  · have h0 : g≠0 := by omega
    have h1 : g≠1 := by omega
    simp only [h32Score,rescueFamilyWeight,availableSlotWeight,if_pos h2,if_neg h0,if_neg h1,fastGuarded_eq]
  · by_cases h1 : g=1
    · have h0 : g≠0 := by omega
      simp only [h32Score,rescueFamilyWeight,if_neg h2,if_neg h0,if_pos h1,if_true,h.2.1,h.2.2.2]
    · have h0 : g=0 := by omega
      simp only [h32Score,rescueFamilyWeight,if_neg h2,if_neg h1,if_pos h0,if_true,h.1,h.2.2.1]

end Wowii384b.Marking

