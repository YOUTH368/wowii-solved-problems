/- SPDX-License-Identifier: MIT -/
import ParityFlowCertificate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityFiveState

instance : Fintype St where
  elems := {St.untouched,St.middleEven,St.middleOdd,St.last,St.exhausted}
  complete s := by cases s <;> simp

theorem state_card : Fintype.card St=5 := by decide

variable {ι : Type*} (n : ι→ℕ)

/-- A transition is determined by its source vector, deleted class, and
target state at that one class. All other target coordinates are unchanged. -/
def transitionCode (e : Transition n) : (ι→St) × ι × St :=
  (e.src,e.label,e.dst e.label)

theorem transitionCode_injective : Function.Injective (transitionCode n) := by
  classical
  intro a b h
  cases a with
  | mk aSrc aDst aLabel aStep aFrame =>
    cases b with
    | mk bSrc bDst bLabel bStep bFrame =>
      simp only [transitionCode,Prod.mk.injEq] at h
      obtain ⟨hs,hl,hd⟩ := h
      subst bSrc bLabel
      have he : aDst=bDst := by
        funext j
        by_cases hj : j=aLabel
        · subst j
          exact hd
        · rw [aFrame j hj,bFrame j hj]
      subst bDst
      rfl

variable [Fintype ι] [DecidableEq ι]

noncomputable instance : Fintype (Transition n) :=
  Fintype.ofInjective (transitionCode n) (transitionCode_injective n)

/-- Explicit finite-state bound, sufficient for the fixed-dimensional ILP
argument. This coarse bound uses five target symbols (rather than at most
two actual choices), keeping the same exponential dependence on k. -/
theorem transition_card_bound :
    Fintype.card (Transition n) ≤ 5^(Fintype.card ι)*Fintype.card ι*5 := by
  classical
  have h := Fintype.card_le_of_injective (transitionCode n) (transitionCode_injective n)
  simpa [Fintype.card_prod,Fintype.card_fun,state_card,Nat.mul_assoc] using h

#print axioms state_card
#print axioms transitionCode_injective
#print axioms transition_card_bound
end ParityFiveState
