import Cap61Forced35
import LowNeighborRank35

namespace Wowii384b.Marking
open Finset

def cap63Mask : Caps39 := fun _ => true

def cap63Up (i : ℕ) : Prop := i=0 ∨ i=3 ∨ i=7

instance (i : ℕ) : Decidable (cap63Up i) :=
  inferInstanceAs (Decidable (i=0 ∨ i=3 ∨ i=7))

def cap63Nom (i : ℕ) : ℕ :=
  caps39Degree cap63Mask i+(if cap63Up i then 1 else 0)

/-- Least nominal degree among 3,…,11 with enough neighbor pairs after
one actual low support has been removed. -/
def lowRankDegree (n spill : ℕ) : ℕ :=
  if n≤1+spill then 3 else if n≤3+spill then 4 else if n≤6+spill then 5 else
  if n≤10+spill then 6 else if n≤15+spill then 7 else if n≤21+spill then 8 else
  if n≤28+spill then 9 else if n≤36+spill then 10 else 11

set_option maxHeartbeats 0 in
set_option maxRecDepth 21000 in
theorem lowRankDegree_le_fin :
    ∀ (i : Fin 33) (d : Fin 36) (b : Bool), 3≤d.val →
      i.val+2≤(d.val-1).choose 2+(if b then 1 else 0) →
      lowRankDegree (i.val+2) (if b then 1 else 0)≤d.val := by decide +kernel

def cap63Effective (i : ℕ) (x z : Bool) : ℕ :=
  max (cap63Nom i)
    (max (if x then lowRankDegree (i+2) 1 else 0) (if z then lowRankDegree (i+2) 0 else 0))

def cap63Fast (i : ℕ) (x z : Bool) : ℕ :=
  if x && z then fastGuarded 32 20 1 else if x || z then fastCapOne 33 (cap63Effective i x z) 20
  else fastNominal 33 (cap63Effective i x z) 20

def cap63Price (x z : Bool) : ℤ :=
  (if x then 10816624 else 0)+(if z then 2496144 else 0)

def cap63Floor (i : ℕ) : ℤ :=
  min ((cap63Fast i false false : ℤ)-cap63Price false false)
    (min ((cap63Fast i true false : ℤ)-cap63Price true false)
      (min ((cap63Fast i false true : ℤ)-cap63Price false true)
        ((cap63Fast i true true : ℤ)-cap63Price true true)))

def cap63Sum : ℤ := ∑ i : Fin 33,cap63Floor i.val

theorem cap63_floor_le (i : ℕ) (x z : Bool) :
    cap63Floor i+cap63Price x z≤
      (availableSlotWeight 33 (cap63Effective i x z) 20
        ((if x then 1 else 0)+(if z then 1 else 0)) : ℤ) := by
  have h : cap63Floor i+cap63Price x z≤(cap63Fast i x z : ℤ) := by
    cases x <;> cases z <;> simp only [cap63Floor,←le_sub_iff_add_le,inf_le_iff,le_refl,true_or,or_true]
  cases x <;> cases z <;> simpa [cap63Fast,availableSlotWeight,fastGuarded_eq,fastCapOne_eq,fastNominal_eq] using h

set_option maxRecDepth 21000 in
set_option maxHeartbeats 0 in
theorem cap63_exact_score :
    (fastChoose 33 20*17 : ℤ) < cap63Sum+2*10816624+2496144+fastChoose 31 20 := by
  decide +kernel

theorem cap63_effective_bounds :
    ∀ (i : Fin 33) (x z : Bool), 3≤cap63Effective i.val x z ∧ cap63Effective i.val x z≤10 :=
  by decide +kernel

#print axioms cap63_exact_score
#print axioms lowRankDegree_le_fin
end Wowii384b.Marking
