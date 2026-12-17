import T31NumRows
import H31NumericLemmas
import Near33Numeric

namespace Wowii384b.Marking
open Finset

def t31H (extra : Bool) : ℕ := if extra then 30 else 29
def t31P (extra : Bool) (r : H31Case) : ℕ := t31H extra-(if r.a=0 then 0 else 1)

def t31Nom (upper : Bool) (n : H31Near) (i : ℕ) : ℕ :=
  if i=29 then 3 else caps39Degree (nearCapMask upper) i +
    if i=25 ∨ (List.finRange 5).any (fun j=>decide (h31NearRank j=i) && n j) then 1 else 0

def t31Eff (r : H31Case) (i d : ℕ) (s : Fin 3) (z : Bool) : ℕ :=
  max (max d (max35RoleDeg r.a s)) (h31LowDegree (if i=29 then 1 else i+2) 0 (if z then 1 else 0))-
    (if s=2 then 1 else 0)

def t31Known (s : Fin 3) (z : Bool) : ℕ := (if s=1 then 1 else 0)+(if z then 1 else 0)

def t31Score (p k d g : ℕ) (bad : Bool) : ℕ :=
  let a := t31Nums p k d
  if 2≤g then fastGuarded (p-1) k 1
  else if g=1 then a.a+(if bad then a.rescue1 else 0)
  else a.h+(if bad then a.rescue0 else 0)

def t31Price (r : H31Case) (s : Fin 3) (z : Bool) : ℤ :=
  (if s≠0 then r.pa else 0)+(if s=2 then r.ba else 0)+(if z then r.pz else 0)

def t31Tags : List (Fin 3×Bool) :=
  (List.finRange 3).flatMap fun a => [false,true].map fun z => (a,z)

def t31Floor (extra upper : Bool) (r : H31Case) (n : H31Near) (i : ℕ) : ℤ :=
  ((t31Tags.filter (fun s => h31Status r.a i s.1)).map fun (s,z)=>
    (t31Score (t31P extra r) r.k (t31Eff r i (t31Nom upper n i) s z)
      (t31Known s z) (decide (s=2)) : ℤ)-t31Price r s z).foldl min 1000000000000000

def t31FloorSum (extra upper : Bool) (r : H31Case) (n : H31Near) : ℤ :=
  ((List.range (t31H extra)).map fun i=>
    if i=max35Rank r.a then 0 else t31Floor extra upper r n i).sum

def t31CountBase (r : H31Case) : ℤ :=
  (max35Deg r.a : ℤ)*r.pa+((2*max35Defect r.a : ℕ):ℤ)*r.ba+r.pz

def t31CenterVal (extra : Bool) (r : H31Case) : ℕ :=
  if r.a=0 then 0 else fastAlwaysCenter (t31P extra r) (max35Deg r.a) r.k

def t31LowVal (extra : Bool) (r : H31Case) : ℕ :=
  (33-t31H extra)*fastChoose (t31P extra r-2) r.k

def t31Valid (extra upper : Bool) (r : H31Case) (n : H31Near) : Prop :=
  max35Allowed (nearCapMask upper) (h31NearMask n) r.a ∧ r.a.val<7 ∧
  (r.a=0 ∨ max35Defect r.a≠0 ∨ extra=false) ∧
  (16≤r.k ∧ r.k≤18) ∧ r.ba≤0 ∧ (t31P extra r-1≤2*r.k) ∧
  (fastChoose (t31P extra r) r.k*15 : ℤ) <
    t31FloorSum extra upper r n+t31CountBase r+
      (t31CenterVal extra r : ℤ)+t31LowVal extra r

instance (extra upper : Bool) (r : H31Case) (n : H31Near) : Decidable (t31Valid extra upper r n) :=
  by unfold t31Valid; infer_instance

def t31Menu : List H31Case := [
  ⟨1,0,16,254592,0,0,0,0,0,50388⟩,
  ⟨0,0,17,0,0,0,0,0,0,604656⟩,
  ⟨1,0,17,350064,0,0,0,0,0,75582⟩,
  ⟨0,0,17,0,0,0,0,0,0,604656⟩,
  ⟨3,0,16,254592,(-372164),0,0,0,0,50388⟩,
  ⟨3,0,16,254592,(-372164),0,0,0,0,50388⟩,
  ⟨4,0,16,254592,(-372164),0,0,0,0,50388⟩,
  ⟨4,0,16,254592,(-372164),0,0,0,0,50388⟩,
  ⟨5,0,16,254592,(-372164),0,0,0,0,50388⟩,
  ⟨5,0,16,254592,(-372164),0,0,0,0,50388⟩,
  ⟨6,0,16,529074,(-646646),0,0,0,0,50388⟩,
  ⟨6,0,16,529074,(-646646),0,0,0,0,50388⟩,
  ⟨0,0,18,0,0,0,0,0,0,0⟩,
  ⟨0,0,18,0,0,0,0,0,0,1343680⟩,
  ⟨0,0,18,0,0,0,0,0,0,0⟩,
  ⟨0,0,18,0,0,0,0,0,0,1343680⟩,
  ⟨0,0,18,0,0,0,0,0,0,0⟩,
  ⟨3,0,17,604656,(-739024),0,0,0,0,125970⟩,
  ⟨0,0,18,0,0,0,0,0,0,0⟩,
  ⟨4,0,17,621452,(-739024),0,0,0,0,125970⟩,
  ⟨0,0,18,0,0,0,0,0,0,0⟩,
  ⟨5,0,17,621452,(-739024),0,0,0,0,125970⟩,
  ⟨0,0,18,0,0,0,0,0,0,0⟩,
  ⟨6,0,17,1175720,(-1293292),0,0,0,0,125970⟩
]

def t31Pick (extra upper : Bool) (j : Fin 6) : H31Case :=
  t31Menu[(if extra then 12 else 0)+j.val*2+(if upper then 1 else 0)]?.getD ⟨0,0,17,0,0,0,0,0,0,0⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem t31_exact_numeric : ∀ (extra upper : Bool) (j : Fin 6), (extra=true → upper=true) →
    t31Valid extra upper (t31Pick extra upper j) (h31Front j) := by decide +kernel

#print axioms t31_exact_numeric
end Wowii384b.Marking

