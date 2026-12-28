/- SPDX-License-Identifier: MIT -/
import MixedEightClosure

namespace MixedEightPartialSums
open Finset BigOperators MixedEightWindows MixedEightAntiConcentration MixedEightClosure
variable {R : Type*} [Ring R]

def before (s : Fin 8) : Finset (Fin 8) := univ.filter (fun j=>j.val<s.val)
def vertex (c : Fin 4→Bool) (x : Fin 4→R) (s : Fin 8) : R :=
  ∑ j∈before s,step c x j

theorem before_mono : ∀ (s t : Fin 8),s.val≤t.val→before s⊆before t := by decide

theorem interval_nowrap : ∀ s l : Fin 8,s.val+l.val<8 →
    window s l=before (s+l)\before s := by decide

theorem interval_wrap : ∀ s l : Fin 8,8≤s.val+l.val →
    window s l=(univ\before s)∪before (s+l) := by decide

theorem wrap_order : ∀ s l : Fin 8,8≤s.val+l.val → (s+l).val≤s.val := by decide

theorem nowrap_order : ∀ s l : Fin 8,s.val+l.val<8 → s.val≤(s+l).val := by decide

/-- The full closed-walk identity reduces each cyclic interval sum to a
difference of partial-sum vertices, also for an interval crossing the origin. -/
theorem interval_vertex (c : Fin 4→Bool) (x : Fin 4→R) (s l : Fin 8) :
    intervalSum c x s l=vertex c x (s+l)-vertex c x s := by
  unfold intervalSum vertex
  by_cases h : s.val+l.val<8
  · rw [interval_nowrap s l h]
    have he := sum_sdiff (f:=step c x) (before_mono s (s+l) (nowrap_order s l h))
    rw [←he]
    abel
  · have hw : 8≤s.val+l.val := by omega
    have hd : Disjoint (univ\before s) (before (s+l)) := by
      apply disjoint_left.mpr
      intro j hj hk
      exact (mem_sdiff.mp hj).2 (before_mono (s+l) s (wrap_order s l hw) hk)
    rw [interval_wrap s l hw,sum_union hd]
    have he := sum_sdiff (f:=step c x) (subset_univ (before s))
    rw [step_sum_zero] at he
    have hh : (∑ j∈(univ\before s),step c x j)= -(∑ j∈before s,step c x j) := eq_neg_of_add_eq_zero_left he
    rw [hh]
    abel

/-- The only obstruction to this signed eight-walk being a simple cycle
is a zero sum on a proper nonempty cyclic window. -/
theorem vertex_inj_iff (c : Fin 4→Bool) (x : Fin 4→R) :
    Function.Injective (vertex c x) ↔ ∀ s l : Fin 8,l≠0→intervalSum c x s l≠0 := by
  constructor
  · intro hi s l hl he
    rw [interval_vertex,sub_eq_zero] at he
    have hh := hi he
    have h0 : s+l=s+0 := by simpa using hh
    exact hl (add_left_cancel h0)
  · intro h s t he
    by_contra hne
    let l := t-s
    have hl : l≠0 := by
      intro h0
      exact hne (sub_eq_zero.mp h0).symm
    apply h s l hl
    rw [interval_vertex,show s+l=t by dsimp [l]; abel,he,sub_self]

#print axioms interval_nowrap
#print axioms interval_wrap
#print axioms interval_vertex
#print axioms vertex_inj_iff
end MixedEightPartialSums
