
import Near37MixedDual

namespace Wowii384b.Marking
open Finset
abbrev NearMask := Fin 7 → Bool

def nearRank (j : Fin 7) : ℕ := (j.val+3).choose 2-3

def nearCode (m : NearMask) : ℕ :=
  (if m 0 then 1 else 0)+(if m 1 then 2 else 0)+(if m 2 then 4 else 0)+
  (if m 3 then 8 else 0)+(if m 4 then 16 else 0)+(if m 5 then 32 else 0)+
  (if m 6 then 64 else 0)

def nearCapMask (upper : Bool) : Caps39 := fun j => if j=0 then upper else true

def nearFullDegree (upper : Bool) (m : NearMask) (i : ℕ) : ℕ :=
  caps39Degree (nearCapMask upper) i +
    if (List.finRange 7).any (fun j => decide (nearRank j=i) && m j) then 1 else 0

def nearPickRank (j : Fin 9) : ℕ :=
  if j=0 then 100 else if j=1 then 1 else nearRank ⟨j.val-2,by have := j.isLt; omega⟩

def nearPickD (j : Fin 9) : ℕ :=
  if j=0 then 0 else if j=1 then 3 else j.val+1

def nearPickP (j : Fin 9) : ℕ := if j=0 then 35 else 34

def nearPickAllowed (upper : Bool) (m : NearMask) (j : Fin 9) : Prop :=
  j=0 ∨ j=1 ∧ upper=false ∨
    ∃ i : Fin 7, j.val=i.val+2 ∧ m i=false

instance (upper : Bool) (m : NearMask) (j : Fin 9) : Decidable (nearPickAllowed upper m j) :=
  inferInstanceAs (Decidable (j=0 ∨ j=1 ∧ upper=false ∨
    ∃ i : Fin 7, j.val=i.val+2 ∧ m i=false))

def nearPickLossCount (j : Fin 9) : ℕ := if 2 ≤ j.val then 2 else 0

def nearPickGainCount (j : Fin 9) : ℕ := nearPickD j-nearPickLossCount j

def nearPickWeak (j : Fin 9) : Bool := decide (j.val=2)

def nearGoodGainFast (p d : ℕ) : ℕ :=
  ((List.range 8).map (fun i =>
    fastCapOne p (max d (i+3)) 21 - fastNominal p (i+3) 21)).foldl min 100000000000

def nearBadLossFast (p d : ℕ) : ℕ :=
  ((List.range 8).map (fun i =>
    fastNominal p (i+3) 21 - fastNominal p (max (d-1) (i+3)-1) 21)).foldl max 0

def nearLeafGainFast (j : Fin 9) : ℕ :=
  let p := nearPickP j
  ((List.range 9).map (fun i => if j=0
    then fastCapOne p (i+2) 21-fastNominal p (i+2) 21
    else min (fastCapOne p (i+2) 21-fastNominal p (i+2) 21)
      (fastGuarded (p-1) 21 1-fastCapOne p (i+2) 21))).foldl min 100000000000

def nearPickFastBase (upper : Bool) (m : NearMask) (j : Fin 9) : ℕ :=
  ((List.range 35).map (fun i =>
    if i=nearPickRank j then fastAlwaysCenter (nearPickP j) (nearPickD j) 21
    else fastNominal (nearPickP j) (nearFullDegree upper m i) 21)).sum

def nearPickFastLow (j : Fin 9) : ℕ :=
  if nearPickWeak j then 0 else fastChoose (nearPickP j-2) 21+nearLeafGainFast j

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem near37_single_choice_table :
    ∀ (upper : Bool) (m : NearMask), (upper=true ∨ nearCode m≠112) →
      ∃ j : Fin 9, nearPickAllowed upper m j ∧
        fastChoose (nearPickP j) 21*18 +
            nearPickLossCount j*nearBadLossFast (nearPickP j) (nearPickD j) <
          nearPickFastBase upper m j + nearPickFastLow j +
            nearPickGainCount j*nearGoodGainFast (nearPickP j) (nearPickD j) := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem nearRank_info :
    ∀ j : Fin 7, nearRank j < 35 ∧
      nearRank j+2 = (j.val+3).choose 2-1 ∧ rankDegree (nearRank j+2)=j.val+3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem nearFullDegree_bounds :
    ∀ (upper : Bool) (m : NearMask) (i : Fin 35),
      3 ≤ nearFullDegree upper m i.val ∧ nearFullDegree upper m i.val ≤ 10 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem near37Code112_bits :
    ∀ m : NearMask, nearCode m=112 →
      m 0=false ∧ m 1=false ∧ m 2=false ∧ m 3=false ∧ m 4=true ∧ m 5=true ∧ m 6=true := by
  decide +kernel

#print axioms near37_single_choice_table
end Wowii384b.Marking
