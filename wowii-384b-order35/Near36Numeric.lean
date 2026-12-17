import AlwaysCap36Screen

namespace Wowii384b.Marking
open Finset

def near36Rank (i : Fin 7) : ℕ := nearRank i - (if i=6 then 1 else 0)

def near36DNom (upper : Bool) (m : NearMask) (i : ℕ) : ℕ :=
  (if i<33 then caps39Degree (nearCapMask upper) i else 3) +
    if (List.finRange 7).any (fun j => decide (near36Rank j=i) && m j) then 1 else 0

def near36H (extra : Bool) : ℕ := if extra then 34 else 33

def near36P (extra : Bool) (j : Fin 9) : ℕ := near36H extra-(if j=0 then 0 else 1)

def near36PickRank (j : Fin 9) : ℕ := if j=0 then 100 else if j=1 then 1
  else near36Rank ⟨j.val-2,by have := j.isLt; omega⟩

def near36Defect (j : Fin 9) : ℕ := if j=8 then 2 else if 2≤j.val then 1 else 0

def near36LossCount (j : Fin 9) : ℕ := 2*near36Defect j

def near36GainCount (j : Fin 9) : ℕ := nearPickD j-near36LossCount j

def near36Good (p d k : ℕ) : ℕ :=
  ((List.range 7).map (fun i =>
    fastCapOne p (max d (i+3)) k - fastNominal p (i+3) k)).foldl min 100000000000

def near36GoodExcess (p d k : ℕ) : ℕ :=
  near36Good p d k - (fastCapOne p (max d 10) k - fastNominal p 10 k)

def near36Bad (p d k q : ℕ) : ℕ :=
  ((List.range 8).map (fun i =>
    fastNominal p (i+3) k - fastNominal p (max (d-q) (i+3)-1) k)).foldl max 0

def near36Leaf (p k : ℕ) (j : Fin 9) : ℕ :=
  ((List.range 9).map (fun i =>
    let old := fastCapOne p (i+2) k-fastNominal p (i+2) k
    if j=0 then old else min old (fastGuarded (p-1) k 1-fastCapOne p (i+2) k))).foldl min 100000000000

def near36Base (extra upper : Bool) (m : NearMask) (j : Fin 9) (k : ℕ) : ℕ :=
  let p := near36P extra j
  ((List.range (near36H extra)).map (fun i =>
    if i=near36PickRank j then fastAlwaysCenter p (nearPickD j) k
    else fastNominal p (near36DNom upper m i) k)).sum

def near36Low (extra : Bool) (j : Fin 9) (k : ℕ) : ℕ :=
  let p := near36P extra j
  if nearPickWeak j then 0 else
    (35-near36H extra)*fastChoose (p-2) k+near36Leaf p k j

def near36Pick33_62 : List ℕ :=
  [178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,186,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,186,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,181,176,181,176,181,176,176,176,181,181,181,172,181,172,172,172]

def near36Pick33_63 : List ℕ :=
  [178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,179,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,178,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,176,176,176,176,176,176,176,176,184,175,175,180,180,180,180,180]

def near36Pick34_62 : List ℕ :=
  [187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,188,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,187,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,185,185,185,185,185,185,185,185,181,181,181,181,181,181,181,181]

def near36Pick34_63 : List ℕ :=
  [187,187,187,187,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,179,188,188,188,188,188,188,188,179,188,188,188,188,188,188,188,179,187,187,187,187,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,187,187,187,178,186,186,186,186,186,186,186,186,186,186,186,186,186,186,186,177,185,185,185,185,185,185,185,185,184,189,184,189,189,189,189,189]

def near36Pick (extra upper : Bool) (m : NearMask) : ℕ :=
  (if extra then if upper then near36Pick34_63 else near36Pick34_62
    else if upper then near36Pick33_63 else near36Pick33_62)[nearCode m]?.getD 0

def near36PickJ (extra upper : Bool) (m : NearMask) : Fin 9 :=
  ⟨near36Pick extra upper m % 9,Nat.mod_lt _ (by decide)⟩

def near36PickK (extra upper : Bool) (m : NearMask) : ℕ := near36Pick extra upper m / 9

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem near36SingleScores :
    ∀ (extra upper : Bool) (m : NearMask), (extra=true ∨ upper=true ∨ nearCode m≠112) →
      let j := near36PickJ extra upper m
      let k := near36PickK extra upper m
      let p := near36P extra j
      let d := nearPickD j
      let g := near36GainCount j
      nearPickAllowed upper m j ∧ p-1≤2*k ∧
        fastChoose p k*17 + near36LossCount j*near36Bad p d k (near36Defect j) +
          (if m 6 ∧ 0<g then near36GoodExcess p d k else 0) <
        near36Base extra upper m j k + near36Low extra j k + g*near36Good p d k := by
  decide +kernel

theorem near36_nominal_exception :
    ∀ (upper : Bool) (m : NearMask) (i : Fin 34),
      3≤near36DNom upper m i.val ∧ near36DNom upper m i.val≤10 ∧
      (9<near36DNom upper m i.val → i.val=32 ∧ m 6=true) := by
  decide +kernel

set_option maxRecDepth 17000 in
theorem near36_rank_info :
    ∀ i : Fin 7, near36Rank i<33 ∧
      near36Rank i+2=(i.val+3).choose 2-(if i=6 then 2 else 1) ∧
      rankDegree (near36Rank i+2)=i.val+3 := by decide +kernel

#print axioms near36SingleScores
#print axioms near36_nominal_exception
end Wowii384b.Marking
