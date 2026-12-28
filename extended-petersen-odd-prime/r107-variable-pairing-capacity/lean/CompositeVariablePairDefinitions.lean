/- SPDX-License-Identifier: MIT -/
import CompositeReserveCompletion
import CompositeSupportBridge

namespace CompositeVariablePairCapacity
open Finset

def PrimeCapacity (n : ℕ) (X : Finset ℕ) : Prop :=
  ∀ p∈n.primeFactors,(X.filter (fun a=>p∣a)).card≤X.card/2
instance (n : ℕ) (X : Finset ℕ) : Decidable (PrimeCapacity n X) := by unfold PrimeCapacity; infer_instance

/-- Pair all lengths except a parity reserve of zero or one units. -/
def CoprimeGrouping (n : ℕ) (X : Finset ℕ) : Prop :=
  ∃ R A B : Finset ℕ,R⊆X ∧ R.card=X.card%2 ∧
    (∀ a∈R,n.Coprime a) ∧ A∪B=X\R ∧ Disjoint A B ∧
    ∃ e:A≃B,∀ a:A,n.gcd (a.val.gcd (e a).val)=1

theorem primeCapacity_iff_double (n : ℕ) (X : Finset ℕ) :
    PrimeCapacity n X ↔ ∀ p∈n.primeFactors,2*(X.filter (fun a=>p∣a)).card≤X.card-X.card%2 := by
  unfold PrimeCapacity
  constructor
  · intro h p hp
    have := h p hp
    omega
  · intro h p hp
    have := h p hp
    omega

#print axioms primeCapacity_iff_double
end CompositeVariablePairCapacity
