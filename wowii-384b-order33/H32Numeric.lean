import H32NumRows
import H31Numeric

namespace Wowii384b.Marking
open Finset

def h32P (r : H31Case) : ℕ := 32-(if r.a=0 then 0 else 1)-(if r.b=0 then 0 else 1)

abbrev H32Near := Fin 6 → Bool

def h32NearRank (j : Fin 6) : ℕ := (j.val+3).choose 2-3

def h32Front (j : Fin 7) : H32Near := fun b => decide (j.val≤b.val)

def h32NearMask (m : H32Near) : NearMask :=
  fun i => if h : i.val<6 then m ⟨i.val,h⟩ else true

def h32Nom (m : Caps39) (n : H32Near) (i : ℕ) : ℕ :=
  if i=31 then (if n 5 then 3 else 8) else caps39Degree m i +
    if i=30 ∨ (List.finRange 6).any (fun j=>decide (h32NearRank j=i) && n j) then 1 else 0

def h32Status (a : Fin 8) (i : ℕ) (s : Fin 3) : Bool :=
  if s=0 then true else if a=0 then false else if s=1 then decide (max35Rank a < i)
  else decide (max35Defect a=1 ∧ max35Rank a - (max35Deg a-2) ≤ i)

def h32X (x : Fin 3) (y : Bool) : ℕ := h31X x y

def h32LowDegree (q x z : ℕ) : ℕ :=
  x+z+(if q≤x then 0 else if q=x+1 then 2 else rankDegree (q-x))

def h32RoleDeg (a : Fin 8) (s : Fin 3) : ℕ :=
  if s=1 then max35Deg a else if s=2 then max35Deg a-1 else 0

def h32Eff (r : H31Case) (i d : ℕ) (s t : Fin 3) (x : Fin 3) (y z : Bool) : ℕ :=
  max (max d (max (h32RoleDeg r.a s) (h32RoleDeg r.b t)))
    (h32LowDegree (if i=31 then 1 else i+2) (h32X x y) (if z then 1 else 0)) -
    ((if s=2 then 1 else 0)+(if t=2 then 1 else 0))

def h32Known (s t : Fin 3) (x : Fin 3) (y z : Bool) : ℕ :=
  (if s=1 then 1 else 0)+(if t=1 then 1 else 0)+h32X x y+(if z then 1 else 0)

def h32Score (p k d g : ℕ) (bad : Bool) : ℕ :=
  let a := h32Nums p k d
  if 2≤g then fastGuarded (p-1) k 1
  else if g=1 then a.a+(if bad then a.rescue1 else 0)
  else a.h+(if bad then a.rescue0 else 0)

def h32Price (r : H31Case) (s t : Fin 3) (x : Fin 3) (y z : Bool) : ℤ :=
  (if s≠0 then r.pa else 0)+(if s=2 then r.ba else 0)+
  (if t≠0 then r.pb else 0)+(if t=2 then r.bb else 0)+
  (x.val : ℤ)*r.px+(if y then r.py else 0)+(if z then r.pz else 0)

def h32Tags : List H31Tag :=
  (List.finRange 3).flatMap fun a=>
    (List.finRange 3).flatMap fun b=>
      (List.finRange 3).flatMap fun x=>
        [false,true].flatMap fun y=>[false,true].map fun z=>(a,b,x,y,z)

def h32ValidTag (r : H31Case) (pair : Bool) (i : ℕ) (t : H31Tag) : Bool :=
  let (a,b,x,y,_) := t
  h32Status r.a i a && h32Status r.b i b && (if pair then decide (x=0) else (decide (x.val≤1) && !y))

def h32Floor (r : H31Case) (m : Caps39) (n : H32Near) (pair : Bool) (i : ℕ) : ℤ :=
  ((h32Tags.filter (h32ValidTag r pair i)).map fun (a,b,x,y,z)=>
      (h32Score (h32P r) r.k (h32Eff r i (h32Nom m n i) a b x y z)
        (h32Known a b x y z) (decide (a=2 ∨ b=2)) : ℤ)-h32Price r a b x y z).foldl min 1000000000000000

def h32FloorSum (r : H31Case) (m : Caps39) (n : H32Near) (pair : Bool) : ℤ :=
  ((List.range 32).map fun i =>
    if i=max35Rank r.a ∨ i=max35Rank r.b then 0 else h32Floor r m n pair i).sum

def h32CountBase (r : H31Case) (pair : Bool) : ℤ :=
  (max35Deg r.a : ℤ)*r.pa+((2*max35Defect r.a : ℕ):ℤ)*r.ba+
  (max35Deg r.b : ℤ)*r.pb+((2*max35Defect r.b : ℕ):ℤ)*r.bb+
  (if pair then r.py else 2*r.px)+r.pz

def h32CenterVal (r : H31Case) (a : Fin 8) : ℕ :=
  if a=0 then 0 else fastAlwaysCenter (h32P r) (max35Deg a) r.k

def h32LowVal (r : H31Case) (pair : Bool) : ℕ :=
  if pair then fastChoose (h32P r-1) r.k else fastChoose (h32P r-2) r.k

def h32Valid (r : H31Case) (m : Caps39) (n : H32Near) (pair : Bool) : Prop :=
  max35Allowed m (h32NearMask n) r.a ∧ max35Allowed m (h32NearMask n) r.b ∧
  max35Compatible r.a r.b ∧
  (18≤r.k ∧ r.k≤20) ∧ r.ba≤0 ∧ r.bb≤0 ∧
  (fastChoose (h32P r) r.k*16 : ℤ) <
    h32FloorSum r m n pair+h32CountBase r pair+
      (h32CenterVal r r.a : ℤ)+(h32CenterVal r r.b : ℤ)+h32LowVal r pair

instance (r : H31Case) (m : Caps39) (n : H32Near) (pair : Bool) : Decidable (h32Valid r m n pair) :=
  by unfold h32Valid; infer_instance

def h32Menu : List H31Case := [
  ⟨2,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨2,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨1,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨0,0,19,0,0,0,0,5173168,0,497420⟩,
  ⟨2,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨2,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨1,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨0,0,20,0,0,0,0,5643456,0,646646⟩,
  ⟨2,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨2,0,19,2821728,0,0,0,646646,0,0⟩,
  ⟨3,0,19,705432,(-705432),0,0,2762942,0,0⟩,
  ⟨3,0,19,705432,(-705432),0,0,2762942,0,0⟩,
  ⟨1,4,18,1343680,0,293930,(-428298),0,0,0⟩,
  ⟨4,0,19,2821728,(-2821728),0,0,646646,0,0⟩,
  ⟨4,0,19,2821728,(-2821728),0,0,646646,0,0⟩,
  ⟨4,0,19,2821728,(-2821728),0,0,646646,0,0⟩,
  ⟨5,0,19,2821728,(-2821728),0,0,646646,0,0⟩,
  ⟨5,0,19,2821728,(-2821728),0,0,646646,0,0⟩,
  ⟨5,0,19,2821728,(-2821728),0,0,646646,0,0⟩,
  ⟨5,0,19,2821728,(-2821728),0,0,646646,0,0⟩,
  ⟨6,0,19,3233230,(-2821728),0,0,646646,0,0⟩,
  ⟨6,0,19,3233230,(-2821728),0,0,646646,0,0⟩,
  ⟨6,0,19,3233230,(-2821728),0,0,646646,0,0⟩,
  ⟨6,0,19,3233230,(-2821728),0,0,646646,0,0⟩,
  ⟨7,0,19,4938024,(-4526522),0,0,646646,0,0⟩,
  ⟨7,0,18,4526522,(-4938024),0,0,497420,0,0⟩,
  ⟨7,0,18,4526522,(-4938024),0,0,497420,0,0⟩,
  ⟨7,0,18,4526522,(-4938024),0,0,497420,0,0⟩
]

def h32Pick (j : Fin 7) (m : Fin 4) : H31Case :=
  h32Menu[j.val*4+m.val]?.getD ⟨0,0,18,0,0,0,0,0,0,0⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem h32_exact_numeric : ∀ (j : Fin 7) (m : Fin 4),
    h32Valid (h32Pick j m) (max35Mask m) (h32Front j) false := by decide +kernel

#print axioms h32_exact_numeric
end Wowii384b.Marking

