import ExecutableBoundedOracle
open GraphDeletionBridge CertifiedDeletion

def testGraph (n seed : Nat) (u v : Nat) : Bool :=
  let a:=min u v
  let b:=max u v
  (u != v) && decide ((((seed+3)*(a+11)*(b+7)+a*b+19*seed+7*n) % (5+(seed%7))) < (2+(seed%4)))

def checkOne (n seed t k : Nat) : Bool :=
  let A:=testGraph n seed
  let vs:=List.range n
  let expected := (subsetLists vs).any (fun ds=>ds.length≤k && (wholeComponentOracle A t (survivors vs ds)).isNone)
  let ans:=search (fastBoundedOracle A t) k vs
  ans.isSome==expected && ans.all (fun ds=>ds.length≤k && (wholeComponentOracle A t (survivors vs ds)).isNone)

def cases := (List.range 6).flatMap (fun n=>(List.range 8).flatMap (fun seed=>
  (List.range 4).flatMap (fun t=>(List.range 3).map (fun k=>(n+1,seed,t,k)))))
#eval cases.length
#eval cases.all (fun (n,s,t,k)=>checkOne n s t k)
