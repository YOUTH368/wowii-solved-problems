import ExecutableBoundedOracle
open GraphDeletionBridge CertifiedDeletion
def path (u v : Nat) : Bool := decide (u+1=v ∨ v+1=u)
def clique (u v : Nat) : Bool := u != v
def cycle5 (u v : Nat) : Bool := path u v || ((u==0)&&(v==4)) || ((u==4)&&(v==0))
def outcome (A : Nat→Nat→Bool) (t k n : Nat) (expected : Bool) : Bool :=
  let vs := List.range n
  let whole := recognizeWhole A t k vs
  let bounded := search (boundedOracle A t) k vs
  let fast := search (fastBoundedOracle A t) k vs
  whole.isSome == expected && bounded.isSome == expected && fast.isSome==expected &&
    fast.all (fun ds=>(wholeComponentOracle A t (survivors vs ds)).isNone) &&
    (whole.all (fun ds=> (wholeComponentOracle A t (survivors vs ds)).isNone)) &&
    (bounded.all (fun ds=> (wholeComponentOracle A t (survivors vs ds)).isNone))
#eval outcome path 1 0 4 false
#eval outcome path 1 1 4 true
#eval outcome clique 1 0 7 true
#eval outcome path 0 3 3 true
#eval outcome path 0 2 3 false
#eval outcome cycle5 1 1 5 false
#eval outcome cycle5 1 2 5 true
#eval outcome path 0 0 0 true
#eval outcome path 2 0 3 true
