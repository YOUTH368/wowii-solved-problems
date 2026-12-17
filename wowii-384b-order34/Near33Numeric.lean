import AlwaysCap35Screen

namespace Wowii384b.Marking
open Finset

def near33Rank (i : Fin 7) : ℕ := nearRank i - (if i=6 then 3 else 0)

def near33DNom (upper : Bool) (m : NearMask) (i : ℕ) : ℕ :=
  (if i<31 then caps39Degree (nearCapMask upper) i else 3) +
    if (List.finRange 7).any (fun j => decide (near33Rank j=i) && m j) then 1 else 0

def near33H (extra : Bool) : ℕ := if extra then 32 else 31

def near33P (extra : Bool) (j : Fin 9) : ℕ := near33H extra-(if j=0 then 0 else 1)

def near33PickRank (j : Fin 9) : ℕ := if j=0 then 100 else if j=1 then 1
  else near33Rank ⟨j.val-2,by have := j.isLt; omega⟩

def near33Defect (j : Fin 9) : ℕ := if j=8 then 4 else if 2≤j.val then 1 else 0

def near33LossCount (j : Fin 9) : ℕ := 2*near33Defect j

def near33GainCount (j : Fin 9) : ℕ := nearPickD j-near33LossCount j

def near33Good (p d k : ℕ) : ℕ :=
  ((List.range 7).map (fun i =>
    fastCapOne p (max d (i+3)) k - fastNominal p (i+3) k)).foldl min 100000000000

def near33GoodExcess (p d k : ℕ) : ℕ :=
  near33Good p d k - (fastCapOne p (max d 10) k - fastNominal p 10 k)

def near33Bad (p d k q : ℕ) : ℕ :=
  ((List.range 8).map (fun i =>
    fastNominal p (i+3) k - fastNominal p (max (d-q) (i+3)-1) k)).foldl max 0

def near33Leaf (p k : ℕ) (j : Fin 9) : ℕ :=
  ((List.range 9).map (fun i =>
    let old := fastCapOne p (i+2) k-fastNominal p (i+2) k
    if j=0 then old else min old (fastGuarded (p-1) k 1-fastCapOne p (i+2) k))).foldl min 100000000000

def near33Base (extra upper : Bool) (m : NearMask) (j : Fin 9) (k : ℕ) : ℕ :=
  let p := near33P extra j
  ((List.range (near33H extra)).map (fun i =>
    if i=near33PickRank j then fastAlwaysCenter p (nearPickD j) k
    else fastNominal p (near33DNom upper m i) k)).sum

def near33Low (extra : Bool) (j : Fin 9) (k : ℕ) : ℕ :=
  let p := near33P extra j
  if nearPickWeak j then 0 else
    (34-near33H extra)*fastChoose (p-2) k+near33Leaf p k j

def near33Pick31_62 : List ℕ :=
  [169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,167,167,167,167,167,167,167,167,163,163,163,163,163,163,163,163,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,167,167,167,167,167,167,167,167,163,163,163,163,163,163,163,163]

def near33Pick31_63 : List ℕ :=
  [169,169,169,169,169,169,169,160,169,169,169,160,169,169,169,160,169,169,169,169,169,169,169,160,169,169,169,160,169,169,169,160,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,167,167,167,167,167,167,167,167,166,166,166,171,171,171,171,171,169,169,169,169,169,169,169,160,169,169,169,160,169,169,169,160,169,169,169,169,169,169,169,160,169,169,169,160,169,169,169,160,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,167,167,167,167,167,167,167,167,166,166,166,171,171,171,171,171]

def near33Pick32_62 : List ℕ :=
  [169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,177,168,168,168,168,168,168,168,177,168,168,168,168,168,168,168,176,167,176,167,176,167,167,167,172,172,172,163,172,172,172,163,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,177,168,168,168,168,168,168,168,177,168,168,168,168,168,168,168,176,167,176,167,176,167,167,167,172,172,172,163,172,172,172,163]

def near33Pick32_63 : List ℕ :=
  [169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,167,167,167,167,167,167,167,167,175,171,175,171,171,171,171,171,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,169,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,168,167,167,167,167,167,167,167,167,175,171,171,171,171,171,171,171]

def near33Pick (extra upper : Bool) (m : NearMask) : ℕ :=
  (if extra then if upper then near33Pick32_63 else near33Pick32_62
    else if upper then near33Pick31_63 else near33Pick31_62)[nearCode m]?.getD 0

def near33PickJ (extra upper : Bool) (m : NearMask) : Fin 9 :=
  ⟨near33Pick extra upper m % 9,Nat.mod_lt _ (by decide)⟩

def near33PickK (extra upper : Bool) (m : NearMask) : ℕ := near33Pick extra upper m / 9

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem near33SingleScores :
    ∀ (extra upper : Bool) (m : NearMask),
      let j := near33PickJ extra upper m
      let k := near33PickK extra upper m
      let p := near33P extra j
      let d := nearPickD j
      let g := near33GainCount j
      nearPickAllowed upper m j ∧ p-1≤2*k ∧
        fastChoose p k*16 + near33LossCount j*near33Bad p d k (near33Defect j) +
          (if m 6 ∧ 0<g then near33GoodExcess p d k else 0) <
        near33Base extra upper m j k + near33Low extra j k + g*near33Good p d k := by
  decide +kernel

theorem near33_nominal_exception :
    ∀ (upper : Bool) (m : NearMask) (i : Fin 32),
      3≤near33DNom upper m i.val ∧ near33DNom upper m i.val≤10 ∧
      (9<near33DNom upper m i.val → i.val=30 ∧ m 6=true) := by
  decide +kernel

set_option maxRecDepth 17000 in
theorem near33_rank_info :
    ∀ i : Fin 7, near33Rank i<31 ∧
      near33Rank i+2=(i.val+3).choose 2-(if i=6 then 4 else 1) ∧
      rankDegree (near33Rank i+2)=i.val+3 := by decide +kernel

#print axioms near33SingleScores
#print axioms near33_nominal_exception
end Wowii384b.Marking
