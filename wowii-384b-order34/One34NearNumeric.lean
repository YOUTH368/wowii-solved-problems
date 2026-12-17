import Near36Weights
import One34Close

namespace Wowii384b.Marking
open Finset

def one34NearRank (i : Fin 7) : ℕ := near36Rank i+1

def one34NearNom (m : NearMask) (i : ℕ) : ℕ :=
  high36Degree true (fun _=>true) i +
    if (List.finRange 7).any (fun j => decide (one34NearRank j=i) && m j) then 1 else 0

def one34NearPickRank (j : Fin 9) : ℕ := if j=0 then 100
  else one34NearRank ⟨j.val-2,by have := j.isLt; omega⟩

def one34NearBase (m : NearMask) (j : Fin 9) (k : ℕ) : ℕ :=
  let p := near36P true j
  ((List.range 34).map (fun i =>
    if i=one34NearPickRank j then fastAlwaysCenter p (nearPickD j) k
    else fastNominal p (one34NearNom m i) k)).sum

def one34NearTable : List ℕ := [187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,185,185,185,185,185,185,185,185,184,189,189,189,189,189,189,189]

def pickOne34Near (m : NearMask) : ℕ := one34NearTable[nearCode m]?.getD 0

def pickOne34NearJ (m : NearMask) : Fin 9 := ⟨pickOne34Near m % 9,Nat.mod_lt _ (by decide)⟩

def pickOne34NearK (m : NearMask) : ℕ := pickOne34Near m / 9

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem one34_near_numeric :
    ∀ m : NearMask,
      let j := pickOne34NearJ m
      let k := pickOne34NearK m
      let p := near36P true j
      let d := nearPickD j
      let g := near36GainCount j
      nearPickAllowed true m j ∧ (j=0 ∨ 4≤j.val) ∧ (18≤k ∧ k≤23) ∧
      fastChoose p k*17 + near36LossCount j*near36Bad p d k (near36Defect j) +
          (if m 6 ∧ 0<g then near36GoodExcess p d k else 0) <
        one34NearBase m j k + (fastCapOne p 3 k - fastNominal p 3 k) + g*near36Good p d k := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem one34_near_bounds :
    ∀ (m : NearMask) (i : Fin 34),
      3≤one34NearNom m i.val ∧ one34NearNom m i.val≤10 ∧
      (9<one34NearNom m i.val → i.val=33 ∧ m 6=true) := by decide +kernel

set_option maxRecDepth 18000 in
theorem one34_near_rank_info :
    ∀ j : Fin 7, one34NearRank j<34 ∧
      one34NearRank j+1=(j.val+3).choose 2-(if j=6 then 2 else 1) ∧
      high36Degree true (fun _=>true) (one34NearRank j)=j.val+3 := by decide +kernel

#print axioms one34_near_numeric
end Wowii384b.Marking
