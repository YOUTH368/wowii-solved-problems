import ExecutableBoundedOracle
open GraphDeletionBridge CertifiedDeletion NeighborhoodObstruction
namespace FastOracleAudit
abbrev Edge := Nat × Nat

def edgeTypes (n : Nat) : List Edge :=
  (List.range n).flatMap (fun u => ((List.range n).filter (fun v => decide (u<v))).map (fun v => (u,v)))

def graphAdj (es : List Edge) (u v : Nat) : Bool := es.contains (min u v,max u v)

def bruteAccept (A : Nat→Nat→Bool) (vs : List Nat) (t k : Nat) : Bool :=
  (subsetLists vs).any (fun ds => decide (ds.length≤k) &&
    (wholeComponentOracle A t (survivors vs ds)).isNone)

def witnessCheck (A : Nat→Nat→Bool) (vs : List Nat) (t k : Nat) : Bool :=
  let expected := bruteAccept A vs t k
  let oracle := fastBoundedOracle A t
  let found := search oracle k vs
  let correctObs := match oracle vs with
    | none => (wholeComponentOracle A t vs).isNone
    | some W => W.all vs.contains && decide (W.length≤obstructionBound t) && badB A t W
  correctObs && (found.isSome==expected) &&
    (found.all (fun ds=> ds.all vs.contains && decide (ds.length≤k) &&
      (wholeComponentOracle A t (survivors vs ds)).isNone))

def audit : Nat × Nat := Id.run do
  let mut tests := 0
  let mut failures := 0
  for n in List.range 6 do
    for es in subsetLists (edgeTypes n) do
      let vs := List.range n
      let A := graphAdj es
      for t in List.range 4 do
        for k in List.range 3 do
          tests := tests+1
          if !witnessCheck A vs t k then failures := failures+1
  return (tests,failures)

#eval audit
end FastOracleAudit
