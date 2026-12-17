import Near36Numeric

namespace Wowii384b.Marking
open Finset

def near36DualDegree (i : ℕ) : ℕ :=
  caps39Degree (nearCapMask false) i + if i=18 ∨ i=25 ∨ i=32 then 1 else 0

def near36DualEff (i : ℕ) (s : Fin 3) : ℕ :=
  max (near36DualDegree i) (if s=1 then 6 else if s=2 then 5 else 0) - if s=2 then 1 else 0

def near36DualFast (i : ℕ) (s : Fin 3) (b : Bool) : ℕ :=
  let d := near36DualEff i s
  if s=1 ∧ b then fastGuarded 30 19 1
  else if s=1 ∨ b then fastCapOne 31 d 19
  else fastNominal 31 d 19

def near36DualRole (i : ℕ) (s : Fin 3) (b : Bool) : ℕ :=
  let d := near36DualEff i s
  if s=1 ∧ b then guardedChoose 30 19 1
  else if s=1 ∨ b then oneFixedNumerator 31 d 19
  else nominalNumerator 31 d 19

theorem near36DualFast_eq (i : ℕ) (s : Fin 3) (b : Bool) :
    near36DualFast i s b=near36DualRole i s b := by
  simp only [near36DualFast,near36DualRole,fastGuarded_eq,fastCapOne_eq,fastNominal_eq]

def near36GoodPrice : ℤ := 2821728
def near36BadPrice : ℤ := -13075040
def near36SmallPrice : ℤ := 646646

def near36Price (s : Fin 3) (b : Bool) : ℤ :=
  (if s=1 then near36GoodPrice else if s=2 then near36BadPrice else 0) +
    if b then near36SmallPrice else 0

def near36DualTerm (i : ℕ) (s : Fin 3) (b : Bool) : ℤ :=
  (near36DualFast i s b : ℤ)-near36Price s b

def near36DualFloor (i : ℕ) : ℤ :=
  min (near36DualTerm i 0 false) (min (near36DualTerm i 0 true)
    (min (near36DualTerm i 1 false) (min (near36DualTerm i 1 true)
      (min (near36DualTerm i 2 false) (near36DualTerm i 2 true)))))

theorem near36_role_floor (i : ℕ) (s : Fin 3) (b : Bool) :
    near36DualFloor i+near36Price s b≤(near36DualRole i s b : ℤ) := by
  rw [←near36DualFast_eq]
  have hs : s=0 ∨ s=1 ∨ s=2 := by
    fin_cases s <;> decide
  rcases hs with hs | hs | hs <;> subst s <;> cases b <;>
    simp only [near36DualFloor,← le_sub_iff_add_le,near36DualTerm,inf_le_iff,le_refl,true_or,or_true]

def near36DualSum : ℤ :=
  ∑ i : Fin 33, if i.val=1 ∨ i.val=12 then 0 else near36DualFloor i.val

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem near36_dual_scores :
    ∀ (q : Bool),
      let gg := if q then 4 else 6
      let bb := if q then 2 else 0
      (fastChoose 31 19*17 : ℤ) <
        near36DualSum + gg*near36GoodPrice + bb*near36BadPrice + 3*near36SmallPrice +
          (fastAlwaysCenter 31 3 19 : ℤ) + (fastAlwaysCenter 31 6 19 : ℤ)+
          2*(fastChoose 29 19 : ℤ) := by decide +kernel

theorem near36_dual_exception_rank :
    ∀ m : NearMask, nearCode m=112 → ∀ i : Fin 33,
      near36DNom false m i.val=near36DualDegree i.val := by decide +kernel

#print axioms near36_role_floor
#print axioms near36_dual_scores
#print axioms near36_dual_exception_rank
end Wowii384b.Marking
