/- SPDX-License-Identifier: MIT -/
import ActualOneSumDefect
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityBlock
attribute [local instance] Classical.propDecidable

/-- A nonempty attainable set of descendant costs and local root
signatures, excluding the root penalty. No finiteness assumption on
representations of the candidates is needed. -/
def AttachCandidate (C : ℕ → Sig → Prop) (B : Bool) (t : Sig) (k : ℕ) : Prop :=
  ∃ m s, C m s ∧ k = m + chosenPenalty B (merge s t)

theorem chosenPenalty_le_one (B : Bool) (s : Sig) : chosenPenalty B s ≤ 1 := by
  cases B
  · exact penaltyA_le_one s
  · exact (penaltyB_le_penaltyA s).trans (penaltyA_le_one s)

theorem exists_attachCandidate {C : ℕ → Sig → Prop}
    (hC : ∃ m s, C m s) (B : Bool) (t : Sig) :
    ∃ k, AttachCandidate C B t k := by
  obtain ⟨m,s,h⟩ := hC
  exact ⟨m+chosenPenalty B (merge s t),m,s,h,rfl⟩

def attachMin (C : ℕ → Sig → Prop) (hC : ∃ m s, C m s) (B : Bool) (t : Sig) : ℕ :=
  Nat.find (exists_attachCandidate hC B t)

theorem attachMin_attained (C : ℕ → Sig → Prop) (hC : ∃ m s, C m s)
    (B : Bool) (t : Sig) : AttachCandidate C B t (attachMin C hC B t) :=
  Nat.find_spec (exists_attachCandidate hC B t)

theorem attachMin_le (C : ℕ → Sig → Prop) (hC : ∃ m s, C m s)
    (B : Bool) (t : Sig) {k : ℕ} (hk : AttachCandidate C B t k) :
    attachMin C hC B t ≤ k :=
  Nat.find_min' (exists_attachCandidate hC B t) hk

/-- Changing the parent block contribution changes only the root's
unit penalty, so the exact minimized descendant costs differ by ≤1. -/
theorem attachMin_unit_span (C : ℕ → Sig → Prop) (hC : ∃ m s, C m s)
    (B : Bool) (t u : Sig) : attachMin C hC B t ≤ attachMin C hC B u + 1 := by
  obtain ⟨m,s,hm,hu⟩ := attachMin_attained C hC B u
  have h := attachMin_le C hC B t
    (k := m+chosenPenalty B (merge s t)) ⟨m,s,hm,rfl⟩
  have hp := chosenPenalty_le_one B (merge s t)
  omega

/-- Every exact profile has a baseline and a preferred set: each
entry is precisely the attained baseline or baseline plus one.
The arbitrary predicate is instantiated with attainable actual
descendant graph costs and root signatures in the block DP. -/
theorem attachMin_preference_profile (C : ℕ → Sig → Prop) (hC : ∃ m s, C m s)
    (B : Bool) : ∃ base : ℕ, (∃ t, attachMin C hC B t = base) ∧
      ∀ t, attachMin C hC B t = base ∨ attachMin C hC B t = base+1 := by
  have hEx : ∃ k : ℕ, ∃ t : Sig, attachMin C hC B t = k :=
    ⟨attachMin C hC B zero,zero,rfl⟩
  let base := Nat.find hEx
  obtain ⟨u,hu⟩ := Nat.find_spec hEx
  refine ⟨base,⟨u,hu⟩,?_⟩
  intro t
  have hLower : base ≤ attachMin C hC B t := Nat.find_min' hEx ⟨t,rfl⟩
  have hUpper := attachMin_unit_span C hC B t u
  change attachMin C hC B u = base at hu
  omega

#print axioms attachMin_attained
#print axioms attachMin_le
#print axioms attachMin_unit_span
#print axioms attachMin_preference_profile
end ParityBlock
