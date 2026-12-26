/- SPDX-License-Identifier: MIT -/
import MultipartiteParity
set_option warningAsError true
namespace MultipartiteParity

/-- Normalized Type-B reverse deletion: first remove an arbitrary number
of vertices of one part (all are pairwise nonadjacent sinks in the forward
order), then use a zero-cost Type-A deletion. The first alternative allows
an empty first block even for the empty graph. -/
def NormalizedB (s : List ℕ) : Prop :=
  Deletion s 0 ∨ ∃ l r : List ℕ, ∃ a b : ℕ,
    s=l++(a+b)::r ∧ Deletion (l++a::r) 0

theorem zero_deletion_oddParts_le_two {s : List ℕ} (h : Deletion s 0) : oddParts s ≤ 2 := by
  rcases (typeA_classification s).mp h with ha|h1|h2
  · exact (oddParts_le_active s).trans (ha.trans (by norm_num))
  · omega
  · omega

/-- Removing a block from one part changes the number of odd parts by at
most one, hence normalized B requires at most three odd parts. -/
theorem normalizedB_oddParts_le_three {s : List ℕ} (h : NormalizedB s) : oddParts s ≤ 3 := by
  rcases h with hA|⟨l,r,a,b,rfl,hA⟩
  · exact (zero_deletion_oddParts_le_two hA).trans (by norm_num)
  · have h := zero_deletion_oddParts_le_two hA
    simp only [oddParts_append,oddParts] at h ⊢
    omega

theorem normalizedB_of_oddParts_le_three (s : List ℕ) (h : oddParts s ≤ 3) : NormalizedB s := by
  by_cases hA : activeParts s ≤ 1 ∨ oddParts s=1 ∨ oddParts s=2
  · exact Or.inl ((typeA_classification s).mpr hA)
  · have hE : 1 < activeParts s := by omega
    have hp : oddParts s=0 ∨ oddParts s=3 := by omega
    rcases hp with hp|hp
    · obtain ⟨l,r,a,rfl,ha⟩ := exists_even_part s (by omega)
      refine Or.inr ⟨l,r,a,1,rfl,?_⟩
      apply (typeA_classification (l++a::r)).mpr
      right; left
      simp only [oddParts_append,oddParts] at hp ⊢
      omega
    · obtain ⟨l,r,a,rfl,ha⟩ := exists_odd_part s (by omega)
      refine Or.inr ⟨l,r,a,1,rfl,?_⟩
      apply (typeA_classification (l++a::r)).mpr
      right; right
      simp only [oddParts_append,oddParts] at hp ⊢
      omega

/-- Exact classification in the normalized one-part exception model. -/
theorem normalizedB_classification (s : List ℕ) : NormalizedB s ↔ oddParts s ≤ 3 :=
  ⟨normalizedB_oddParts_le_three,normalizedB_of_oddParts_le_three s⟩

#print axioms normalizedB_oddParts_le_three
#print axioms normalizedB_of_oddParts_le_three
#print axioms normalizedB_classification
end MultipartiteParity
