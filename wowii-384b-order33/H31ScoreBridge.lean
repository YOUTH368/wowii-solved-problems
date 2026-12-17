import H31NumRows
import H31Numeric
import MultiCapLocal34

namespace Wowii384b.Marking
open Finset Wowii384b.Kernel

theorem h31_score_false (p k d g : ℕ) (hp : 29≤p ∧ p≤31) (hk : 17≤k ∧ k≤19) (hd : d≤12) :
    h31Score p k d g false=availableSlotWeight p d k g := by
  have h := h31_num_rows p k d hp hk hd
  by_cases h2 : 2≤g
  · simp only [h31Score,availableSlotWeight,if_pos h2,fastGuarded_eq]
  · simp only [h31Score,availableSlotWeight,if_neg h2,Bool.false_eq_true,if_false,Nat.add_zero,h.1,h.2.1]

theorem h31_score_true (p k d g : ℕ) (hp : 29≤p ∧ p≤31) (hk : 17≤k ∧ k≤19) (hd : d≤12) :
    h31Score p k d g true=rescueFamilyWeight p k d g 1 := by
  have h := h31_num_rows p k d hp hk hd
  by_cases h2 : 2≤g
  · have h0 : g≠0 := by omega
    have h1 : g≠1 := by omega
    simp only [h31Score,rescueFamilyWeight,availableSlotWeight,if_pos h2,if_neg h0,if_neg h1,fastGuarded_eq]
  · by_cases h1 : g=1
    · have h0 : g≠0 := by omega
      simp only [h31Score,rescueFamilyWeight,if_neg h2,if_neg h0,if_pos h1,if_true,h.2.1,h.2.2.2]
    · have h0 : g=0 := by omega
      simp only [h31Score,rescueFamilyWeight,if_neg h2,if_neg h1,if_pos h0,if_true,h.1,h.2.2.1]

end Wowii384b.Marking

