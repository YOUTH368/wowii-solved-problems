import T31NumRows
import T31Numeric
import MultiCapLocal34

namespace Wowii384b.Marking
open Finset Wowii384b.Kernel

theorem t31_score_false (p k d g : ℕ) (hp : 28≤p ∧ p≤30) (hk : 16≤k ∧ k≤18) (hd : d≤12) :
    t31Score p k d g false=availableSlotWeight p d k g := by
  have h := t31_num_rows p k d hp hk hd
  by_cases h2 : 2≤g
  · simp only [t31Score,availableSlotWeight,if_pos h2,fastGuarded_eq]
  · simp only [t31Score,availableSlotWeight,if_neg h2,Bool.false_eq_true,if_false,Nat.add_zero,h.1,h.2.1]

theorem t31_score_true (p k d g : ℕ) (hp : 28≤p ∧ p≤30) (hk : 16≤k ∧ k≤18) (hd : d≤12) :
    t31Score p k d g true=rescueFamilyWeight p k d g 1 := by
  have h := t31_num_rows p k d hp hk hd
  by_cases h2 : 2≤g
  · have h0 : g≠0 := by omega
    have h1 : g≠1 := by omega
    simp only [t31Score,rescueFamilyWeight,availableSlotWeight,if_pos h2,if_neg h0,if_neg h1,fastGuarded_eq]
  · by_cases h1 : g=1
    · have h0 : g≠0 := by omega
      simp only [t31Score,rescueFamilyWeight,if_neg h2,if_neg h0,if_pos h1,if_true,h.2.1,h.2.2.2]
    · have h0 : g=0 := by omega
      simp only [t31Score,rescueFamilyWeight,if_neg h2,if_neg h1,if_pos h0,if_true,h.1,h.2.2.1]

private theorem t31_foldl_min_le_mem (l : List ℤ) (x a : ℤ) (h : x∈l) :
    l.foldl min a≤x := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with he | hm
    · subst b
      have hInitial : ∀ (l' : List ℤ) (y : ℤ), l'.foldl min y≤y := by
        intro l'
        induction l' with
        | nil => simp
        | cons c l' ih' =>
          intro y
          exact (ih' (min y c)).trans (min_le_left _ _)
      exact (hInitial l (min a x)).trans (min_le_right _ _)
    · exact ih (min a b) hm

theorem t31_floor_le (r : H31Case) (extra upper : Bool) (n : H31Near) (i : ℕ)
    (s : Fin 3) (z : Bool) (h : h31Status r.a i s=true) :
    t31Floor extra upper r n i + t31Price r s z ≤
      (t31Score (t31P extra r) r.k (t31Eff r i (t31Nom upper n i) s z)
        (t31Known s z) (decide (s=2)) : ℤ) := by
  apply (le_sub_iff_add_le).mp
  apply t31_foldl_min_le_mem
  apply List.mem_map.mpr
  refine ⟨(s,z),List.mem_filter.mpr ⟨?_,h⟩,rfl⟩
  unfold t31Tags
  refine List.mem_flatMap.mpr ⟨s,by simp,?_⟩
  exact List.mem_map.mpr ⟨z,by cases z <;> simp,rfl⟩
end Wowii384b.Marking

