
import AlwaysCapNumeric
import Near37Structural

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

/-- Availability may exclude a genuinely unusable marked neighbor of a
near center. The omission still uses the original graph, and every
remaining virtual witness must satisfy the actual closed-link inclusion. -/
theorem omitMarked_available_subset_always (N D : V → Finset V) (L C K : Finset V)
    (hDis : Disjoint K C) (hSub : ∀ v, D v ⊆ N v)
    (hLink : ∀ v c, c ∈ C → c ∈ D v → N c ⊆ insert v (N v)) :
    omitMarked D K ⊆ alwaysOmit N L C K := by
  classical
  intro w hw
  obtain ⟨hwK,hcard⟩ := mem_filter.mp hw
  have hMark : w ∈ K∪C := mem_union_left _ hwK
  by_cases h : 2 ≤ (N w\(K∪C)).card
  · exact augment_subset_withCapOmissions N L C (K∪C) (mem_union_left _ (mem_filter.mpr ⟨hMark,h⟩))
  · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card_iff_nontrivial.mp (show 1 < (D w\K).card from hcard)
    have hWC : w ∉ C := fun h => (Finset.disjoint_left.mp hDis) hwK h
    have hSafe {v : V} (hv : v ∈ D w\K) : capSafe N C (K∪C) v := by
      obtain ⟨hvN,hvK⟩ := mem_sdiff.mp hv
      by_cases hvC : v ∈ C
      · exact capSafe_of_link N C (K∪C) w v hMark hvC (hLink w v hvC hvN) (by omega)
      · exact Or.inl (fun h => (mem_union.mp h).elim hvK hvC)
    exact mem_union_right _ (mem_filter.mpr
      ⟨hMark,hWC,a,b,hSub w (mem_sdiff.mp ha).1,hSub w (mem_sdiff.mp hb).1,hab,hSafe ha,hSafe hb⟩)

/-- Exact lexicographic profile for the two-center near-cap residual. -/
def near37Degree (i : ℕ) : ℕ :=
  caps39Degree (fun j => decide (j.val ≠ 0)) i +
    if i=18 ∨ i=25 ∨ i=33 then 1 else 0

def roleEffectiveDegree (i : ℕ) (s : Fin 3) : ℕ :=
  (max (near37Degree i) (if s=0 then 0 else if s=1 then 6 else 5)) -
    if s=2 then 1 else 0

def role37FastScore (i : ℕ) (s : Fin 3) (small : Bool) : ℕ :=
  if s=1 ∧ small then fastGuarded 32 20 1
  else if s=1 ∨ small then fastCapOne 33 (roleEffectiveDegree i s) 20
  else fastNominal 33 (roleEffectiveDegree i s) 20

def role37Score (i : ℕ) (s : Fin 3) (small : Bool) : ℕ :=
  if s=1 ∧ small then guardedChoose 32 20 1
  else if s=1 ∨ small then oneFixedNumerator 33 (roleEffectiveDegree i s) 20
  else nominalNumerator 33 (roleEffectiveDegree i s) 20

theorem role37FastScore_eq (i : ℕ) (s : Fin 3) (small : Bool) :
    role37FastScore i s small = role37Score i s small := by
  simp [role37FastScore,role37Score,fastGuarded_eq,fastCapOne_eq,fastNominal_eq]

def near37GoodPrice : ℤ := 10816624
def near37BadPrice : ℤ := -52151580
def near37SmallPrice : ℤ := 2496144

def role37Price (s : Fin 3) (small : Bool) : ℤ :=
  (if s=1 then near37GoodPrice else if s=2 then near37BadPrice else 0) +
    if small then near37SmallPrice else 0

def near37DualTerm (i : ℕ) (s : Fin 3) (b : Bool) : ℤ :=
  (role37FastScore i s b : ℤ)-role37Price s b

def near37DualFloor (i : ℕ) : ℤ :=
  min (near37DualTerm i 0 false) (min (near37DualTerm i 0 true)
    (min (near37DualTerm i 1 false) (min (near37DualTerm i 1 true)
      (min (near37DualTerm i 2 false) (near37DualTerm i 2 true)))))

theorem near37_role_floor (i : ℕ) (s : Fin 3) (b : Bool) :
    near37DualFloor i + role37Price s b ≤ (role37Score i s b : ℤ) := by
  have hcases : s=0 ∨ s=1 ∨ s=2 := by
    have hc : s.val=0 ∨ s.val=1 ∨ s.val=2 := by have := s.isLt; omega
    exact hc.elim (fun h => Or.inl (Fin.ext h))
      (fun h => h.elim (fun h1 => Or.inr (Or.inl (Fin.ext h1)))
        (fun h2 => Or.inr (Or.inr (Fin.ext h2))))
  have h : near37DualFloor i ≤ near37DualTerm i s b := by
    rcases hcases with hs | hs | hs <;> subst s <;> cases b <;>
      simp [near37DualFloor,inf_le_iff]
  rw [near37DualTerm,role37FastScore_eq] at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem near37_dual_total :
    (∑ i : Fin 35, if i.val=1 ∨ i.val=12 then 0 else near37DualFloor i.val) =
      (9710175696 : ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem near37_fast_two_center_scores :
    ∀ (q : Bool),
      let g := if q then 4 else 6
      let b := if q then 2 else 0
      (fastChoose 33 20 * 18 : ℤ) <
        9710175696 + g * near37GoodPrice + b * near37BadPrice + 3*near37SmallPrice +
          (fastAlwaysCenter 33 3 20 : ℤ) + (fastAlwaysCenter 33 6 20 : ℤ) + fastChoose 31 20 := by
  decide +kernel

theorem near37_two_center_scores (q : Bool) :
    let g := if q then 4 else 6
    let b := if q then 2 else 0
    ((33 : ℕ).choose 20 * 18 : ℤ) <
      9710175696 + g * near37GoodPrice + b * near37BadPrice + 3*near37SmallPrice +
        (alwaysCenterNumerator 33 3 20 : ℤ) + (alwaysCenterNumerator 33 6 20 : ℤ) + (31 : ℕ).choose 20 := by
  simpa only [fastChoose_eq,fastAlwaysCenter_eq] using near37_fast_two_center_scores q

theorem near37_effective_bounds (i : Fin 35) (s : Fin 3) :
    2 ≤ roleEffectiveDegree i.val s ∧ roleEffectiveDegree i.val s ≤ 10 := by
  have h : ∀ (i : Fin 35) (s : Fin 3), 2 ≤ roleEffectiveDegree i.val s ∧
      roleEffectiveDegree i.val s ≤ 10 := by decide +kernel
  exact h i s

#print axioms omitMarked_available_subset_always
#print axioms near37_dual_total
#print axioms near37_fast_two_center_scores
end Wowii384b.Marking
