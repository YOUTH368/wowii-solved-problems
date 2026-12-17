import Near36Numeric

namespace Wowii384b.Marking
open Finset

def near36Effective (j : Fin 9) (d : ℕ) (s : Fin 3) : ℕ :=
  if s=1 then max (nearPickD j) d
  else if s=2 then max (nearPickD j-near36Defect j) d - 1 else d

def near36FastRole (p k : ℕ) (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) : ℕ :=
  let eff := near36Effective j d s
  if s=1 ∧ leaf then fastGuarded (p-1) k 1
  else if s=1 ∨ leaf then fastCapOne p eff k
  else fastNominal p eff k

def near36Role (p k : ℕ) (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) : ℕ :=
  let eff := near36Effective j d s
  if s=1 ∧ leaf then guardedChoose (p-1) k 1
  else if s=1 ∨ leaf then oneFixedNumerator p eff k
  else nominalNumerator p eff k

theorem near36FastRole_eq (p k : ℕ) (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) :
    near36FastRole p k j d s leaf=near36Role p k j d s leaf := by
  simp only [near36FastRole,near36Role,fastGuarded_eq,fastCapOne_eq,fastNominal_eq]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem near36_fast_role_le :
    ∀ (extra : Bool) (k0 : Fin 6) (j : Fin 9) (rank : Fin 8) (s : Fin 3) (leaf : Bool),
      (j≠0 ∨ s=0) →
      let p := near36P extra j
      let k := k0.val+18
      let d := rank.val+3
      let e := nearPickD j
      fastNominal p d k + (if s=1 then near36Good p e k else 0) +
        (if leaf then near36Leaf p k j else 0) ≤
        near36FastRole p k j d s leaf +
          (if s=2 then near36Bad p e k (near36Defect j) else 0) +
          (if s=1 ∧ d=10 then near36GoodExcess p e k else 0) := by
  decide +kernel

theorem near36_role_le (extra : Bool) (j : Fin 9) (k d : ℕ) (s : Fin 3) (leaf : Bool)
    (hk : 18≤k ∧ k≤23) (hd : 3≤d ∧ d≤10) (hCase : j≠0 ∨ s=0) :
    let p := near36P extra j
    let e := nearPickD j
    nominalNumerator p d k + (if s=1 then near36Good p e k else 0) +
      (if leaf then near36Leaf p k j else 0) ≤
      near36Role p k j d s leaf +
        (if s=2 then near36Bad p e k (near36Defect j) else 0) +
        (if s=1 ∧ d=10 then near36GoodExcess p e k else 0) := by
  dsimp only
  have h := near36_fast_role_le extra ⟨k-18,by omega⟩ j ⟨d-3,by omega⟩ s leaf hCase
  dsimp only at h
  rwa [show k-18+18=k by omega,show d-3+3=d by omega,fastNominal_eq,near36FastRole_eq] at h

set_option maxRecDepth 15000 in
theorem near36_role_bounds :
    ∀ (j : Fin 9) (d : Fin 8) (s : Fin 3),
      2≤near36Effective j (d.val+3) s ∧ near36Effective j (d.val+3) s≤10 :=
  by decide +kernel

set_option maxRecDepth 18000 in
theorem near36_picker_bounds :
    ∀ (extra upper : Bool) (m : NearMask),
      18≤near36PickK extra upper m ∧ near36PickK extra upper m≤23 :=
  by decide +kernel

#print axioms near36_fast_role_le
end Wowii384b.Marking
