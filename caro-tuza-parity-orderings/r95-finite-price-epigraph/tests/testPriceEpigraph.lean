import FiniteAssignmentOptimum
import AffineCoefficientBounds

namespace TestPriceEpigraph
open AssignmentPrices

def cs : List Bool := [false,true]
def vs : List Nat := [0,1]
def cost (v : Nat) (c : Bool) : Int :=
  if v=0 then (if c then 9 else 1) else (if c then 5 else 2)

def a (v : Nat) : Bool := v != 0

def prices := universalPriceCandidates cost vs cs

#eval prices.length
#eval (prices.map (fun p=>affinePrice cost p cs vs (quota a vs))).foldl max (-100)
#eval charge cost a vs
#eval affinePrice cost (fun c=>if c then 0 else -3) cs vs (quota a vs)

-- Signed costs, all feasible quotas, deterministic finite graphs of cost matrices.
def check (n seed : Nat) : Bool :=
  let vs := List.range n
  let h := fun v (c : Bool) => (Int.ofNat ((v*13+seed*5+(if c then v*seed+9 else 3))%17))-8
  let prices := universalPriceCandidates h vs cs
  let assignments := assignmentCandidates (fun _=>false) vs cs
  (List.range (n+1)).all (fun q=>
    let p := fun v=>decide (v<q)
    let quota := quota p vs
    let best := ((assignments.filter (fun a=>cs.all (fun c=>quota c==AssignmentPrices.quota a vs c))).map
      (fun a=>charge h a vs)).foldl min 100000
    let dual := (prices.map (fun r=>affinePrice h r cs vs quota)).foldl max (-100000)
    best==dual)

#eval (List.range 6).all (fun n=>(List.range 10).all (check n))

def check3 (n seed : Nat) : Bool :=
  let cs : List (Fin 3) := [0,1,2]
  let vs := List.range n
  let h := fun v (c : Fin 3) => (Int.ofNat ((v*13+seed*5+c.val*(v*seed+9))%17))-8
  let prices := universalPriceCandidates h vs cs
  let assignments := assignmentCandidates (fun _=>0) vs cs
  (List.range (n+1)).all (fun q=>(List.range (n-q+1)).all (fun r=>
    let p : Nat→Fin 3 := fun v=>if v<q then 0 else if v<q+r then 1 else 2
    let quota := quota p vs
    let best := ((assignments.filter (fun a=>cs.all (fun c=>quota c==AssignmentPrices.quota a vs c))).map
      (fun a=>charge h a vs)).foldl min 100000
    let dual := (prices.map (fun p=>affinePrice h p cs vs quota)).foldl max (-100000)
    best==dual))

#eval (List.range 5).all (fun n=>(List.range 5).all (check3 n))
end TestPriceEpigraph
