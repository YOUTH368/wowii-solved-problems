import EvenMiddleRaw
namespace MiddleZ.Odd
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def wExact (d : Nat) : List Rat := (List.range ((d+1)/2)).foldl (fun acc j => ratAdd acc (wTerm d j)) [0]
def nExact (d : Nat) : List Rat :=
 let q := ratAdd [1] (ratMono d (-1))
 let v := ratAdd [1] (ratMono (d+2) (-1))
 ratAdd (ratScale (ratMul v (ratMul q (ratMul q q))) (2*(d:Rat)/(d+2)))
        (ratScale (ratMul (wExact d) (wExact d)) (-1))
def fExact (d : Nat) : List Rat :=
 let q := ratAdd [1] (ratMono d (-1))
 ratAdd (ratMul q ((ratDerv (nExact d)).drop (d-1))) (ratScale (nExact d) (4*(d:Rat)+2))
def exactOddRow (d : Nat) (p : List Int) (k : Int) : Prop :=
  (fExact d).take p.length = p.map (fun x : Int => Rat.ofInt x/(500*(k:Rat))) ∧
  ((fExact d).drop p.length).all (fun b => b == 0) = true ∧
  ((ratDerv (nExact d)).take (d-1)).all (fun b => b == 0) = true
instance (d : Nat) (p : List Int) (k : Int) : Decidable (exactOddRow d p k) := by
  unfold exactOddRow
  infer_instance
def factor4 (p : List Int) : List Int := lin 1 (-1) (lin 1 (-1) (lin 1 (-1) (lin 1 (-1) p)))
def mob (p : List Int) : List Int := (homFast 0 1 1 p).map Prod.fst
def splitSign (p : List Int) (n : Nat) : Bool :=
  (p.take n).all (fun a => decide (a<0)) &&
  (p.drop n).all (fun a => decide (0<a)) &&
  decide (0<n) && decide (n<p.length)
def signedHash (p cert : List Int) : Bool :=
  decide (cert.length = p.length+1) &&
  cert.all (fun x => decide (x.natAbs≤radius p 0 1 1)) &&
  decide (evalZHorner cert (radix p 0 1 1) = (numHom 0 1 1 (radix p 0 1 1) p).1)

def signRadix (p cert : List Int) (n : Nat) : Bool :=
  signedHash p cert &&
  splitSign (cert.take p.length) n &&
  (cert.drop p.length).all (· == 0)

def ratEvalZ (p : List Int) (a b : Int) : Int × Int :=
  match p with
  | [] => (0,1)
  | c::cs => let (v,w) := ratEvalZ cs a b
             (c*b*w+a*v,b*w)
end MiddleZ.Odd
