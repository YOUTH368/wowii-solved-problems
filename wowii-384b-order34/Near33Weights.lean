import Near33Numeric

namespace Wowii384b.Marking
open Finset

def near33Effective (j : Fin 9) (d : ℕ) (s : Fin 3) : ℕ :=
  if s=1 then max (nearPickD j) d
  else if s=2 then max (nearPickD j-near33Defect j) d - 1 else d

def near33FastRole (p k : ℕ) (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) : ℕ :=
  let eff := near33Effective j d s
  if s=1 ∧ leaf then fastGuarded (p-1) k 1
  else if s=1 ∨ leaf then fastCapOne p eff k
  else fastNominal p eff k

def near33Role (p k : ℕ) (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) : ℕ :=
  let eff := near33Effective j d s
  if s=1 ∧ leaf then guardedChoose (p-1) k 1
  else if s=1 ∨ leaf then oneFixedNumerator p eff k
  else nominalNumerator p eff k

theorem near33FastRole_eq (p k : ℕ) (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) :
    near33FastRole p k j d s leaf=near33Role p k j d s leaf := by
  simp only [near33FastRole,near33Role,fastGuarded_eq,fastCapOne_eq,fastNominal_eq]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem near33_fast_role_le :
    ∀ (extra : Bool) (k0 : Fin 3) (j : Fin 9) (rank : Fin 8) (s : Fin 3) (leaf : Bool),
      (j≠0 ∨ s=0) →
      let p := near33P extra j
      let k := k0.val+17
      let d := rank.val+3
      let e := nearPickD j
      fastNominal p d k + (if s=1 then near33Good p e k else 0) +
        (if leaf then near33Leaf p k j else 0) ≤
        near33FastRole p k j d s leaf +
          (if s=2 then near33Bad p e k (near33Defect j) else 0) +
          (if s=1 ∧ d=10 then near33GoodExcess p e k else 0) := by
  decide +kernel

theorem near33_role_le (extra : Bool) (j : Fin 9) (k d : ℕ) (s : Fin 3) (leaf : Bool)
    (hk : 17≤k ∧ k≤19) (hd : 3≤d ∧ d≤10) (hCase : j≠0 ∨ s=0) :
    let p := near33P extra j
    let e := nearPickD j
    nominalNumerator p d k + (if s=1 then near33Good p e k else 0) +
      (if leaf then near33Leaf p k j else 0) ≤
      near33Role p k j d s leaf +
        (if s=2 then near33Bad p e k (near33Defect j) else 0) +
        (if s=1 ∧ d=10 then near33GoodExcess p e k else 0) := by
  dsimp only
  have h := near33_fast_role_le extra ⟨k-17,by omega⟩ j ⟨d-3,by omega⟩ s leaf hCase
  dsimp only at h
  rwa [show k-17+17=k by omega,show d-3+3=d by omega,fastNominal_eq,near33FastRole_eq] at h

set_option maxRecDepth 15000 in
theorem near33_role_bounds :
    ∀ (j : Fin 9) (d : Fin 8) (s : Fin 3),
      2≤near33Effective j (d.val+3) s ∧ near33Effective j (d.val+3) s≤10 :=
  by decide +kernel

set_option maxRecDepth 18000 in
theorem near33_picker_bounds :
    ∀ (extra upper : Bool) (m : NearMask),
      17≤near33PickK extra upper m ∧ near33PickK extra upper m≤19 :=
  by decide +kernel

#print axioms near33_fast_role_le
end Wowii384b.Marking
