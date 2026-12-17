import Near37Profile

namespace Wowii384b.Marking
open Finset

def single37Effective (j : Fin 9) (d : ℕ) (s : Fin 3) : ℕ :=
  if s=1 then max (nearPickD j) d
  else if s=2 then max (nearPickD j-1) d - 1 else d

def single37FastRole (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) : ℕ :=
  let p := nearPickP j
  let eff := single37Effective j d s
  if s=1 ∧ leaf then fastGuarded (p-1) 21 1
  else if s=1 ∨ leaf then fastCapOne p eff 21
  else fastNominal p eff 21

def single37Role (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) : ℕ :=
  let p := nearPickP j
  let eff := single37Effective j d s
  if s=1 ∧ leaf then guardedChoose (p-1) 21 1
  else if s=1 ∨ leaf then oneFixedNumerator p eff 21
  else nominalNumerator p eff 21

theorem single37FastRole_eq (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool) :
    single37FastRole j d s leaf = single37Role j d s leaf := by
  simp only [single37FastRole,single37Role,fastGuarded_eq,fastCapOne_eq,fastNominal_eq]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem single37_fast_role_le :
    ∀ (j : Fin 9) (rank : Fin 8) (s : Fin 3) (leaf : Bool), (j≠0 ∨ s=0) →
      let p := nearPickP j
      let d := rank.val+3
      fastNominal p d 21 + (if s=1 then nearGoodGainFast p (nearPickD j) else 0) +
        (if leaf then nearLeafGainFast j else 0) ≤
        single37FastRole j d s leaf + (if s=2 then nearBadLossFast p (nearPickD j) else 0) := by
  decide +kernel

theorem single37_role_le (j : Fin 9) (d : ℕ) (s : Fin 3) (leaf : Bool)
    (hd : 3≤d) (hD : d≤10) (hCase : j≠0 ∨ s=0) :
    let p := nearPickP j
    nominalNumerator p d 21 + (if s=1 then nearGoodGainFast p (nearPickD j) else 0) +
      (if leaf then nearLeafGainFast j else 0) ≤
      single37Role j d s leaf + (if s=2 then nearBadLossFast p (nearPickD j) else 0) := by
  dsimp only
  have h := single37_fast_role_le j ⟨d-3,by omega⟩ s leaf hCase
  dsimp only at h
  rwa [show d-3+3=d by omega,fastNominal_eq,single37FastRole_eq] at h

set_option maxRecDepth 14000 in
theorem single37_profile_bounds :
    ∀ (j : Fin 9), 34≤nearPickP j ∧ nearPickD j≤9 ∧
      ∀ (d : Fin 8) (s : Fin 3), 2≤single37Effective j (d.val+3) s ∧
        single37Effective j (d.val+3) s≤10 := by decide +kernel

#print axioms single37_fast_role_le
end Wowii384b.Marking
