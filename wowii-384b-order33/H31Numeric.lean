import H31NumRows
import Max35Numeric

namespace Wowii384b.Marking
open Finset

structure H31Case where
  a : Fin 8
  b : Fin 8
  k : ℕ
  pa : ℤ
  ba : ℤ
  pb : ℤ
  bb : ℤ
  px : ℤ
  py : ℤ
  pz : ℤ

def h31P (r : H31Case) : ℕ := 31-(if r.a=0 then 0 else 1)-(if r.b=0 then 0 else 1)

abbrev H31Near := Fin 5 → Bool

def h31NearRank (j : Fin 5) : ℕ := (j.val+3).choose 2-3

def h31Front (j : Fin 6) : H31Near := fun b => decide (j.val≤b.val)

def h31NearMask (m : H31Near) : NearMask :=
  fun i => if h : i.val<5 then m ⟨i.val,h⟩ else true

def h31Nom (m : Caps39) (n : H31Near) (i : ℕ) : ℕ :=
  caps39Degree m i +
    if i=25 ∨ i=30 ∨ (List.finRange 5).any (fun j=>decide (h31NearRank j=i) && n j) then 1 else 0

def h31Status (a : Fin 8) (i : ℕ) (s : Fin 3) : Bool :=
  if s=0 then true else if a=0 then false else if s=1 then decide (max35Rank a < i)
  else decide (max35Defect a=1 ∧ max35Rank a - (max35Deg a-2) ≤ i)

def h31X (x : Fin 3) (y : Bool) : ℕ := x.val+if y then 2 else 0

def h31LowDegree (q x z : ℕ) : ℕ :=
  x+z+(if q≤x then 0 else if q=x+1 then 2 else rankDegree (q-x))

def h31Eff (r : H31Case) (i d : ℕ) (s t : Fin 3) (x : Fin 3) (y z : Bool) : ℕ :=
  max (max d (max (max35RoleDeg r.a s) (max35RoleDeg r.b t)))
    (h31LowDegree (i+2) (h31X x y) (if z then 1 else 0)) -
    ((if s=2 then 1 else 0)+(if t=2 then 1 else 0))

def h31Known (s t : Fin 3) (x : Fin 3) (y z : Bool) : ℕ :=
  (if s=1 then 1 else 0)+(if t=1 then 1 else 0)+h31X x y+(if z then 1 else 0)

def h31Score (p k d g : ℕ) (bad : Bool) : ℕ :=
  let a := h31Nums p k d
  if 2≤g then fastGuarded (p-1) k 1
  else if g=1 then a.a+(if bad then a.rescue1 else 0)
  else a.h+(if bad then a.rescue0 else 0)

def h31Price (r : H31Case) (s t : Fin 3) (x : Fin 3) (y z : Bool) : ℤ :=
  (if s≠0 then r.pa else 0)+(if s=2 then r.ba else 0)+
  (if t≠0 then r.pb else 0)+(if t=2 then r.bb else 0)+
  (x.val : ℤ)*r.px+(if y then r.py else 0)+(if z then r.pz else 0)

abbrev H31Tag := Fin 3 × Fin 3 × Fin 3 × Bool × Bool

def h31Tags : List H31Tag :=
  (List.finRange 3).flatMap fun a=>
    (List.finRange 3).flatMap fun b=>
      (List.finRange 3).flatMap fun x=>
        [false,true].flatMap fun y=>[false,true].map fun z=>(a,b,x,y,z)

def h31ValidTag (r : H31Case) (pair : Bool) (i : ℕ) (t : H31Tag) : Bool :=
  let (a,b,x,y,_) := t
  h31Status r.a i a && h31Status r.b i b && (if pair then decide (x=0) else !y)

def h31Floor (r : H31Case) (m : Caps39) (n : H31Near) (pair : Bool) (i : ℕ) : ℤ :=
  ((h31Tags.filter (h31ValidTag r pair i)).map fun (a,b,x,y,z)=>
      (h31Score (h31P r) r.k (h31Eff r i (h31Nom m n i) a b x y z)
        (h31Known a b x y z) (decide (a=2 ∨ b=2)) : ℤ)-h31Price r a b x y z).foldl min 1000000000000000

def h31FloorSum (r : H31Case) (m : Caps39) (n : H31Near) (pair : Bool) : ℤ :=
  ((List.range 31).map fun i =>
    if i=max35Rank r.a ∨ i=max35Rank r.b then 0 else h31Floor r m n pair i).sum

def h31CountBase (r : H31Case) (pair : Bool) : ℤ :=
  (max35Deg r.a : ℤ)*r.pa+((2*max35Defect r.a : ℕ):ℤ)*r.ba+
  (max35Deg r.b : ℤ)*r.pb+((2*max35Defect r.b : ℕ):ℤ)*r.bb+
  (if pair then r.py else 4*r.px)+r.pz

def h31CenterVal (r : H31Case) (a : Fin 8) : ℕ :=
  if a=0 then 0 else fastAlwaysCenter (h31P r) (max35Deg a) r.k

def h31LowVal (r : H31Case) (pair : Bool) : ℕ :=
  if pair then fastChoose (h31P r-1) r.k else 2*fastChoose (h31P r-2) r.k

def h31Valid (r : H31Case) (m : Caps39) (n : H31Near) (pair : Bool) : Prop :=
  max35Allowed m (h31NearMask n) r.a ∧ max35Allowed m (h31NearMask n) r.b ∧
  max35Compatible r.a r.b ∧ r.a.val<7 ∧ r.b.val<7 ∧
  (17≤r.k ∧ r.k≤19) ∧ r.ba≤0 ∧ r.bb≤0 ∧
  (fastChoose (h31P r) r.k*16 : ℤ) <
    h31FloorSum r m n pair+h31CountBase r pair+
      (h31CenterVal r r.a : ℤ)+(h31CenterVal r r.b : ℤ)+h31LowVal r pair

instance (r : H31Case) (m : Caps39) (n : H31Near) (pair : Bool) : Decidable (h31Valid r m n pair) :=
  by unfold h31Valid; infer_instance

def h31Menu : List H31Case := [
  ⟨2,0,18,1343680,0,0,0,146965,0,0⟩,
  ⟨2,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨2,0,18,1343680,0,0,0,146965,0,0⟩,
  ⟨2,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨1,0,18,1343680,0,0,0,146965,0,0⟩,
  ⟨1,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨0,0,19,0,0,0,0,1734187,0,0⟩,
  ⟨0,0,19,0,0,0,0,0,293930,1511640⟩,
  ⟨2,0,18,1343680,0,0,0,146965,0,0⟩,
  ⟨2,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨2,0,18,1343680,0,0,0,146965,0,0⟩,
  ⟨2,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨1,0,18,1343680,0,0,0,146965,0,0⟩,
  ⟨1,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨0,0,19,0,0,0,0,1734187,0,0⟩,
  ⟨0,0,19,0,0,0,0,0,293930,1511640⟩,
  ⟨1,2,18,167960,0,739024,0,0,0,0⟩,
  ⟨2,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨2,0,18,1343680,0,0,0,146965,0,0⟩,
  ⟨2,0,18,1343680,0,0,0,0,125970,0⟩,
  ⟨3,0,18,0,(-134368),0,0,818805,0,0⟩,
  ⟨3,0,18,1343680,(-1478048),0,0,0,125970,0⟩,
  ⟨3,0,18,0,(-134368),0,0,818805,0,0⟩,
  ⟨3,0,18,1343680,(-1478048),0,0,0,125970,0⟩,
  ⟨1,4,18,722228,0,184756,(-184756),0,0,0⟩,
  ⟨4,0,18,1343680,(-1478048),0,0,0,0,125970⟩,
  ⟨4,0,18,1343680,(-1478048),0,0,146965,0,0⟩,
  ⟨4,0,18,1343680,(-1478048),0,0,0,0,125970⟩,
  ⟨4,0,18,1343680,(-1478048),0,0,146965,0,0⟩,
  ⟨4,0,18,1343680,(-1478048),0,0,0,0,125970⟩,
  ⟨4,0,18,1343680,(-1478048),0,0,146965,0,0⟩,
  ⟨4,0,18,1343680,(-1478048),0,0,0,0,125970⟩,
  ⟨2,5,17,604656,0,125970,(-260338),0,0,0⟩,
  ⟨5,0,18,1343680,(-1478048),0,0,0,125970,0⟩,
  ⟨5,0,18,1343680,(-1478048),0,0,146965,0,0⟩,
  ⟨5,0,18,1343680,(-1478048),0,0,0,125970,0⟩,
  ⟨5,0,18,1343680,(-1478048),0,0,146965,0,0⟩,
  ⟨5,0,18,1343680,(-1478048),0,0,0,125970,0⟩,
  ⟨5,0,18,1343680,(-1478048),0,0,146965,0,0⟩,
  ⟨5,0,18,1343680,(-1478048),0,0,0,125970,0⟩,
  ⟨2,6,17,125970,0,621452,(-739024),0,0,0⟩,
  ⟨6,0,18,1478048,(-1478048),0,0,0,125970,0⟩,
  ⟨6,0,18,1478048,(-1478048),0,0,146965,0,0⟩,
  ⟨6,0,18,1478048,(-1478048),0,0,0,125970,0⟩,
  ⟨6,0,18,1478048,(-1478048),0,0,146965,0,0⟩,
  ⟨6,0,18,1478048,(-1478048),0,0,0,125970,0⟩,
  ⟨6,0,18,1478048,(-1478048),0,0,146965,0,0⟩,
  ⟨6,0,18,1478048,(-1478048),0,0,0,125970,0⟩
]

def h31Pick (j : Fin 6) (m : Fin 4) (pair : Bool) : H31Case :=
  h31Menu[(j.val*4+m.val)*2+(if pair then 1 else 0)]?.getD ⟨0,0,18,0,0,0,0,0,0,0⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem h31_exact_numeric : ∀ (j : Fin 6) (m : Fin 4) (pair : Bool),
    h31Valid (h31Pick j m pair) (max35Mask m) (h31Front j) pair := by decide +kernel

#print axioms h31_exact_numeric
end Wowii384b.Marking

