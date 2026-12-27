import HeterogeneousRecognize
namespace Test
open ComponentOrderCost SixSignatureDP GraphDeletionBridge

def graph (i j : Nat) : Bool :=
  i != j && ((i==0 || j==0) || ((i+j)%3==0))
def penalty (i : Nat) (f : Flag) : Nat :=
  let a := match f.1 with
    | .zero => 0 | .positiveEven => 1 | .odd => 2
  (11*i + 7*a + (if f.2 then 23 else 3)) % 17

def brute (vs : List Nat) : Nat :=
  ((ParityAutomaton.allPermutations vs).map (rawSignatureCost graph penalty [])).foldl min 1000000

def check (n k t : Nat) : Bool :=
  let vs := List.range n
  match rawHeterogeneousRecognize 0 graph vs t k penalty with
  | none => false
  | some ord => rawSignatureCost graph penalty [] ord == brute vs && ord.length==n

#eval [(0,0,1),(1,0,1),(2,0,2),(3,1,2),(4,1,2),(5,2,2),(6,2,2),(7,3,2)].map
  (fun (n,k,t)=> (n,check n k t))
#eval (rawHeterogeneousRecognize 0 graph (List.range 4) 0 0 penalty).isNone

def seededGraph (seed i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  i != j && ((seed*193 + a*31 + b*47 + a*b*7 + seed*a*b*3)%19 < seed%13+2)
def seededPenalty (seed i : Nat) (f : Flag) : Nat :=
  let a := match f.1 with
    | .zero => 0 | .positiveEven => 1 | .odd => 2
  (11*i + 7*a + seed*19 + seed*i*a + (if f.2 then 23 else 3)) % 29

def testOne (seed n : Nat) : Bool :=
  let vs := List.range n
  let G := seededGraph seed
  let pen := seededPenalty seed
  let t := n
  let k := 0
  match rawHeterogeneousRecognize 0 G vs t k pen with
  | none => false
  | some ord =>
    let opt := ((ParityAutomaton.allPermutations vs).map (rawSignatureCost G pen [])).foldl min 1000000
    rawSignatureCost G pen [] ord == opt && ord.length==n

#eval (List.range 15).all (fun seed=>(List.range 7).all (testOne seed))
end Test
