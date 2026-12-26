/- SPDX-License-Identifier: MIT -/
import HallDefect
import SignatureBuckets
set_option warningAsError true
open Finset
namespace ParityBlock
variable {X Y B : Type*} [Fintype X] [Fintype B]
  [DecidableEq B]

def cheapMask (m : X → ℕ) (g : X → B → ℕ) (x : X) : Finset B :=
  univ.filter (fun b => g x b = m x)

/-- A unit-span cost profile is exactly its baseline plus a bad-slot indicator. -/
theorem cost_eq_baseline_add_defect (m : X → ℕ) (g : X → B → ℕ)
    (bin : Y → B) (e : X ≃ Y)
    (h : ∀ x b, m x ≤ g x b ∧ g x b ≤ m x + 1) :
    (∑ x, g x (bin (e x))) = Finset.univ.sum m + defect (cheapMask m g) bin e := by
  classical
  have hp : ∀ x, g x (bin (e x)) =
      m x + if bin (e x) ∉ cheapMask m g x then 1 else 0 := by
    intro x
    have hx := h x (bin (e x))
    by_cases hq : g x (bin (e x)) = m x
    · simp [cheapMask,hq]
    · simp [cheapMask,hq]
      omega
  simp_rw [hp, Finset.sum_add_distrib]
  congr 1
  unfold defect
  rw [← Finset.sum_filter]
  simp

variable [Fintype Y] [DecidableEq Y]
/-- Exact attained minimum for arbitrary unit-span cost profiles and slots. -/
theorem profile_attained_min (m : X → ℕ) (g : X → B → ℕ) (bin : Y → B)
    (hc : Fintype.card X = Fintype.card Y)
    (h : ∀ x b, m x ≤ g x b ∧ g x b ≤ m x + 1) :
    (∃ e : X ≃ Y, (∑ x, g x (bin (e x))) =
      Finset.univ.sum m + hallDeficiency (cheapMask m g) bin) ∧
    ∀ e : X ≃ Y, Finset.univ.sum m + hallDeficiency (cheapMask m g) bin ≤
      ∑ x, g x (bin (e x)) := by
  obtain ⟨⟨e,he⟩,hl⟩ := assignment_attained_min (cheapMask m g) bin hc
  refine ⟨⟨e,by rw [cost_eq_baseline_add_defect m g bin e h,he]⟩,?_⟩
  intro e'
  rw [cost_eq_baseline_add_defect m g bin e' h]
  exact Nat.add_le_add_left (hl e') _

/-- Clique rank signature profiles reduce exactly to four bins, including
after deleting any particular parent's rank. The remaining slots type Y
may be any type enumerating those ranks (e.g. the subtype). -/
theorem clique_profile_attained_min (m : X → ℕ) (g : X → Fin 4 → ℕ)
    (s : ℕ) (rank : Y → ℕ)
    (hc : Fintype.card X = Fintype.card Y)
    (h : ∀ x b, m x ≤ g x b ∧ g x b ≤ m x + 1) :
    (∃ e : X ≃ Y, (∑ x, g x (bucket s (rank (e x)))) =
      Finset.univ.sum m + hallDeficiency (cheapMask m g) (fun y => bucket s (rank y))) ∧
    ∀ e : X ≃ Y, Finset.univ.sum m + hallDeficiency (cheapMask m g) (fun y => bucket s (rank y)) ≤
      ∑ x, g x (bucket s (rank (e x))) :=
  profile_attained_min m g (fun y => bucket s (rank y)) hc h

#print axioms cost_eq_baseline_add_defect
#print axioms profile_attained_min
#print axioms clique_profile_attained_min
end ParityBlock
