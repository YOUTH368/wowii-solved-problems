import Lean
namespace MiddleZ
def add : List Int → List Int → List Int
 | [], q => q
 | p, [] => p
 | a::p,b::q => (a+b)::add p q
def sc (a : Int) (p : List Int) := p.map (a*·)
def lin (a b : Int) (p : List Int) := add (sc a p) (0 :: sc b p)
def hom (a b d : Int) : List Int → List Int × List Int
 | [] => ([],[1])
 | c::cs =>
   let (p,w) := hom a b d cs
   (add (sc c w) (lin a b p), lin d d w)
def checks (p : List Int) (a b d : Int) : Bool :=
  (hom a b d p).1.all (fun x => decide (0≤x))
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def derv (p : List Int) : List Int := p.tail.zipIdx.map fun (x,k) => (k+1 : Nat) * x

def transformStep (a b d c : Int) : Int × Int → List (Int × Int) → List (Int × Int)
 | prev, [] => [(b*prev.1,d*prev.2)]
 | prev, q::qs =>
    (c*q.2+a*q.1+b*prev.1,d*(q.2+prev.2)) :: transformStep a b d c q qs
def homFast (a b d : Int) : List Int → List (Int × Int)
 | [] => [(0,1)]
 | c::cs => transformStep a b d c (0,0) (homFast a b d cs)
def checkFast (p : List Int) (a b d : Int) : Bool :=
   (homFast a b d p).all (fun q => decide (0≤q.1))

def coeffCap (p : List Int) (a b d : Int) : Nat :=
  1+a.natAbs+b.natAbs+2*d.natAbs+(p.map Int.natAbs).sum
def radius (p : List Int) (a b d : Int) : Nat := (coeffCap p a b d)^p.length
def radix (p : List Int) (a b d : Int) : Int := (2*radius p a b d+1 : Nat)
def evalZHorner (q : List Int) (B : Int) : Int :=
  q.reverse.foldl (fun s c=> c+B*s) 0
def numHom (a b d B : Int) : List Int → Int×Int
 | [] => (0,1)
 | c::cs =>
   let (f,w) := numHom a b d B cs
   (c*w+(a+b*B)*f,d*(1+B)*w)
def radixCheck (p cert : List Int) (a b d : Int) : Bool :=
  decide (cert.length = p.length+1) &&
  cert.all (fun x => decide (0≤x) && decide (x.natAbs≤radius p a b d)) &&
  decide (evalZHorner cert (radix p a b d) = (numHom a b d (radix p a b d) p).1)

def ratAdd : List Rat → List Rat → List Rat
 | [], q => q
 | p, [] => p
 | a::p,b::q => (a+b)::ratAdd p q
def ratScale (p : List Rat) (a : Rat) : List Rat := p.map (a*·)
def ratMul : List Rat → List Rat → List Rat
 | [], _ => []
 | a::p, q => ratAdd (ratScale q a) (0::ratMul p q)
def ratMono (n : Nat) (a : Rat) : List Rat := List.replicate n 0 ++ [a]
def ratDerv (p : List Rat) : List Rat :=
  p.tail.zipIdx.map fun (v,i) => (i+1 : Nat) * v
def coef (d : Nat) : Nat → Rat
 | 0 => 1
 | j+1 => (coef d j) * (((2:Rat)*j-1)*(2*(j:Rat)-d+1)) / (2*(2*(j:Rat)+d)*(j+1))
def wTerm (d j : Nat) : List Rat :=
  let q := coef d j * (2*(d:Rat)^2/(d+2*(j:Rat)))
  let k := (d:Rat)+1-2*j
  ratAdd (ratMono 0 (q/(2*(d:Rat)+1)))
     (ratAdd (ratMono (d+2*j) (-q/k))
             (ratMono (2*d+1) (q/k-q/(2*(d:Rat)+1))))
def wTrunc (d : Nat) : List Rat := (List.range 25).foldl (fun acc j => ratAdd acc (wTerm d j)) [0]
def nTrunc (d : Nat) : List Rat :=
 let u := ratAdd [1] (ratMono d (-1))
 let v := ratAdd [1] (ratMono (d+2) (-1))
 ratAdd (ratScale (ratMul v (ratMul u (ratMul u u))) (2*(d:Rat)/(d+2)))
        (ratScale (ratMul (wTrunc d) (wTrunc d)) (-1))
def fTrunc (d : Nat) : List Rat :=
 let u := ratAdd [1] (ratMono d (-1))
 ratAdd (ratMul u ((ratDerv (nTrunc d)).drop (d-1))) (ratScale (nTrunc d) (4*(d:Rat)+2))
def exactRow (d : Nat) (p : List Int) (k : Int) : Prop :=
  (fTrunc d).take p.length = p.map (fun x : Int => Rat.ofInt x/(500*(k:Rat))) ∧
  ((fTrunc d).drop p.length).all (fun b => b == 0) = true ∧
  ((ratDerv (nTrunc d)).take (d-1)).all (fun b => b == 0) = true
instance (d : Nat) (p : List Int) (k : Int) : Decidable (exactRow d p k) := by
  unfold exactRow
  infer_instance

open Lean Meta Elab Tactic

syntax (name := radixCert) "radix_cert " term:max term:max term:max term:max : tactic

@[tactic radixCert] unsafe def radixCertImpl : Tactic := fun stx => withMainContext do
  let listTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Int)
  let intTy := mkConst ``Int
  let p ← Elab.Term.elabTerm stx[1] (some listTy)
  let a ← Elab.Term.elabTerm stx[2] (some intTy)
  let b ← Elab.Term.elabTerm stx[3] (some intTy)
  let d ← Elab.Term.elabTerm stx[4] (some intTy)
  let pv ← evalExpr (List Int) listTy p
  let av ← evalExpr Int intTy a
  let bv ← evalExpr Int intTy b
  let dv ← evalExpr Int intTy d
  let cv := (homFast av bv dv pv).map Prod.fst
  let witness ← mkListLit intTy (cv.map Lean.mkIntLit)
  let g ← getMainGoal
  let ty ← g.getType
  let args := ty.getAppArgs
  if !ty.isAppOfArity ``Exists 2 then throwError "expected an existential certificate"
  let pred := args[1]!
  let proof ← mkFreshExprSyntheticOpaqueMVar (mkApp pred witness)
  let newTerm := mkAppN (mkConst ``Exists.intro [Level.succ Level.zero]) #[listTy,pred,witness,proof]
  g.assign newTerm
  replaceMainGoal [proof.mvarId!]
  evalTactic (← `(tactic| decide +kernel))
end MiddleZ
