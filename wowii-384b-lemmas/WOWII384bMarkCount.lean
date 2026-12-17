import Mathlib.Data.Finset.Powerset

namespace Wowii384bMarkCount

variable {V : Type*} [DecidableEq V]

/-- Exact number of fixed-size mark sets containing all forced inclusions and avoiding
all forced exclusions. -/
theorem card_marks_including_excluding (P I O : Finset V) (k : ℕ)
    (hIP : I ⊆ P) (hOP : O ⊆ P) (hIO : Disjoint I O) (hk : I.card ≤ k) :
    ((P.powersetCard k).filter (fun M => I ⊆ M ∧ Disjoint M O)).card =
      Nat.choose (P.card - O.card - I.card) (k - I.card) := by
  have hi : I ⊆ P \ O := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hIP hv, fun ho => Finset.disjoint_left.mp hIO hv ho⟩
  have hEq : (P.powersetCard k).filter (fun M => I ⊆ M ∧ Disjoint M O) =
      ((P \ O).powersetCard k).filter (fun M => I ⊆ M) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hP, hn⟩, hI, hO⟩
      refine ⟨⟨?_, hn⟩, hI⟩
      intro v hv
      exact Finset.mem_sdiff.mpr ⟨hP hv, fun ho => Finset.disjoint_left.mp hO hv ho⟩
    · rintro ⟨⟨hP, hn⟩, hI⟩
      refine ⟨⟨?_, hn⟩, hI, Finset.disjoint_left.mpr ?_⟩
      · intro v hv
        exact (Finset.mem_sdiff.mp (hP hv)).1
      · intro v hv ho
        exact (Finset.mem_sdiff.mp (hP hv)).2 ho
  rw [hEq, Finset.card_filter_powersetCard_subset I (P \ O) k hi hk,
    Finset.card_sdiff_of_subset hOP]

/-- A fixed marked high vertex and at most two fixed unmarked support vertices gives
the conservative numerical factor required by the two-singleton swap. -/
theorem card_marks_one_at_most_two_exclusions (P O : Finset V) (x : V) (k : ℕ)
    (hx : x ∈ P) (hOP : O ⊆ P) (hxo : x ∉ O) (ho : O.card ≤ 2) (hk : 1 ≤ k) :
    Nat.choose (P.card - 3) (k - 1) ≤
      ((P.powersetCard k).filter (fun M => x ∈ M ∧ Disjoint M O)).card := by
  have hIP : ({x} : Finset V) ⊆ P := by simpa
  have hIO : Disjoint ({x} : Finset V) O := by simpa
  have hc : ({x} : Finset V).card ≤ k := by simpa
  have h := card_marks_including_excluding P {x} O k hIP hOP hIO hc
  simp only [Finset.singleton_subset_iff, Finset.card_singleton] at h
  rw [h]
  apply Nat.choose_le_choose
  omega

end Wowii384bMarkCount

#print axioms Wowii384bMarkCount.card_marks_including_excluding
#print axioms Wowii384bMarkCount.card_marks_one_at_most_two_exclusions
