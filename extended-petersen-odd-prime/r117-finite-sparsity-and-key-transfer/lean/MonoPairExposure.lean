/- SPDX-License-Identifier: MIT -/
import PermutationExposure
import Mathlib.Algebra.Group.Basic

namespace MonoPairExposure
open Finset PermutationExposure
variable {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G] [DecidableEq G]

/-- Two diagonals of the alternating 4-cycle with adjacent lower
lengths a,b are b-a and a+b+c, where c=1 for consecutive integers. -/
def diagonalHit (a b c t : G) : Prop :=
    b-a=t ∨ b-a= -t ∨ a+b+c=t ∨ a+b+c= -t

instance (a b c t : G) : Decidable (diagonalHit a b c t) := by unfold diagonalHit; infer_instance

def diagCandidates (A B : α→G) (c t : G) (i : α) : Finset α :=
    univ.filter (fun j=>diagonalHit (A i) (B j) c t)

omit [DecidableEq α] in
theorem diagCandidates_card (A B : α→G) (c t : G) (i : α) (hB:Function.Injective B) :
    (diagCandidates A B c t i).card≤4 := by
  let Q : Finset G := {t+A i,-t+A i,t-A i-c,-t-A i-c}
  have hQ : Q.card≤4 := by
    calc
      _ ≤ ({-t+A i,t-A i-c,-t-A i-c}:Finset G).card+1 := card_insert_le _ _
      _ ≤ (({t-A i-c,-t-A i-c}:Finset G).card+1)+1 := by
        exact Nat.add_le_add_right (card_insert_le _ _) _
      _ ≤ ((({-t-A i-c}:Finset G).card+1)+1)+1 := by
        exact Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _
      _ = 4 := by simp
  have hsub : (diagCandidates A B c t i).image B ⊆ Q := by
    intro v hv
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    have h := (mem_filter.mp hj).2
    unfold diagonalHit at h
    simp only [Q,mem_insert,mem_singleton]
    rcases h with h|h|h|h
    · left; exact (sub_eq_iff_eq_add).mp h
    · right;left; exact (sub_eq_iff_eq_add).mp h
    · right;right;left
      calc
        B j = (A i+B j+c)-A i-c := by abel
        _ = t-A i-c := by rw [h]
    · right;right;right
      calc
        B j = (A i+B j+c)-A i-c := by abel
        _ = -t-A i-c := by rw [h]
  rw [← card_image_of_injective _ hB]
  exact (card_le_card hsub).trans hQ

variable {τ : Type*} [Fintype τ]

/-- Concrete mono-pair permutation grouping: simultaneously bound the
number of 4-cycles whose diagonal is any prescribed signed target. -/
theorem mono_sparse (A B : α→G) (c : G) (targets : τ→G) (r : ℕ)
    (hB : Function.Injective B) (hN : 0<Fintype.card α)
    (hr : 2*r≤Fintype.card α) (hbudget : Fintype.card τ*8^r<r.factorial) :
    ∃ σ : Equiv.Perm α, ∀ t : τ,
      (univ.filter (fun i=>diagonalHit (A i) (B (σ i)) c (targets t))).card<r := by
  let cand : τ→α→Finset α:=fun t i=>diagCandidates A B c (targets t) i
  have hC : ∀ t i,(cand t i).card≤4:=fun t i=>diagCandidates_card A B c (targets t) i hB
  obtain ⟨σ,hσ⟩:=oneSlot_sparse cand 4 r hN hC hr (by simpa using hbudget)
  exact ⟨σ,fun t=>by simpa [cand,diagCandidates] using hσ t⟩

#print axioms diagCandidates_card
#print axioms mono_sparse
end MonoPairExposure
