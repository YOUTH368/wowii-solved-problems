/- SPDX-License-Identifier: MIT -/
import FiniteRowFlow

namespace DirectedEuler

variable {E V : Type}

/-- For a fixed finite support, test the closed-subset condition by explicit
enumeration of all subsets of the parameter-bounded state universe. This
exponential-in-state-count test is independent of graph multiplicities. -/
def closedSubsetCheck [DecidableEq V] (src dst : E→V) (s : V)
    (es : List E) (P : List V) : Bool :=
  if decide (s∈P) && es.all (fun e => decide ((src e∈P) ↔ (dst e∈P))) then
    es.all (fun e => decide (src e∈P ∧ dst e∈P))
  else true

def connectedSupportCheck [DecidableEq V] (src dst : E→V) (s : V)
    (es : List E) (states : List V) : Bool :=
  (allSupports states).all (closedSubsetCheck src dst s es)

theorem closedSubsetCheck_iff [DecidableEq V] (src dst : E→V) (s : V)
    (es : List E) (P : List V) :
    closedSubsetCheck src dst s es P=true ↔
      s∈P → (∀ e∈es, (src e∈P) ↔ (dst e∈P)) →
      ∀ e∈es, src e∈P ∧ dst e∈P := by
  unfold closedSubsetCheck
  by_cases h : s∈P
  · by_cases hcl : ∀ e∈es, (src e∈P) ↔ (dst e∈P)
    · have ht : es.all (fun e => decide ((src e∈P) ↔ (dst e∈P)))=true := by
        rw [List.all_eq_true]
        exact fun e he => decide_eq_true (hcl e he)
      rw [show decide (s∈P)=true from decide_eq_true h,ht]
      simp only [Bool.true_and,if_true,List.all_eq_true,decide_eq_true_eq]
      exact ⟨fun hh _ _ => hh, fun hh => hh h hcl⟩
    · have hf : es.all (fun e => decide ((src e∈P) ↔ (dst e∈P)))=false := by
        cases he : es.all (fun e => decide ((src e∈P) ↔ (dst e∈P))) with
        | false => rfl
        | true =>
          exact (hcl (fun e hm => of_decide_eq_true ((List.all_eq_true.mp he) e hm))).elim
      rw [show decide (s∈P)=true from decide_eq_true h,hf]
      simp [hcl]
  · simp [h]

theorem connectedSupportCheck_iff [DecidableEq V] (src dst : E→V) (s : V)
    (es : List E) (states : List V) (hs : s∈states)
    (he : ∀ e∈es, src e∈states ∧ dst e∈states) :
    connectedSupportCheck src dst s es states=true ↔ SupportConnected src dst s es := by
  unfold connectedSupportCheck
  rw [List.all_eq_true]
  constructor
  · intro h P hPs hP
    classical
    let Q := states.filter (fun v => decide (P v))
    have hQ : ∀ v∈states, v∈Q ↔ P v := by
      intro v hv
      simp [Q,hv]
    have hmem : Q∈allSupports states :=
      (allSupports_exact _ _).mpr List.filter_sublist
    have htest := (closedSubsetCheck_iff src dst s es Q).mp (h Q hmem)
    have hcl : ∀ e∈es, (src e∈Q) ↔ (dst e∈Q) := by
      intro e hm
      rw [hQ _ (he e hm).1,hQ _ (he e hm).2]
      exact hP e hm
    intro e hm
    obtain ⟨hx,hy⟩ := htest ((hQ s hs).mpr hPs) hcl e hm
    exact ⟨(hQ _ (he e hm).1).mp hx,(hQ _ (he e hm).2).mp hy⟩
  · intro h P _
    exact (closedSubsetCheck_iff src dst s es P).mpr (h (fun v => v∈P))

#print axioms closedSubsetCheck_iff
#print axioms connectedSupportCheck_iff
end DirectedEuler
