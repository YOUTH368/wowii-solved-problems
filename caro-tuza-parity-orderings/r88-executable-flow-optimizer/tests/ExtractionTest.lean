import CheckedExtraction
open DirectedEuler

namespace ExtractionTest

abbrev Arc := Nat × Nat
def arcs : List Arc := (List.range 3).flatMap (fun u => (List.range 3).map (fun v => (u,v)))

/-- Count vectors with total at most the budget. -/
def countVectors : Nat → Nat → List (List Nat)
  | 0,_ => [[]]
  | n+1,b => (List.range (b+1)).flatMap (fun c => (countVectors n (b-c)).map (c::·))

def countFn (xs : List Nat) (e : Arc) : Nat :=
  match (arcs.zip xs).find? (fun p => p.1==e) with
  | none => 0
  | some p => p.2

def label (e : Arc) : Nat := (e.1+e.2)%3
def weight (e : Arc) : Nat := (2*e.1+e.2)%4

def walkBool (t : Nat) : Nat → List Arc → Bool
  | s, [] => s==t
  | s,e::es => e.1==s && walkBool t e.2 es

/-- Independent brute path search: choose any remaining actual occurrence,
    not the deterministic greedy/splice algorithm. -/
def bruteWalk (t : Nat) : Nat → Nat → List Arc → Bool
  | 0,s,es => es.isEmpty && (s==t)
  | n+1,s,es =>
    if es.isEmpty then s==t
    else (List.range es.length).any (fun i => match es[i]? with
      | none => false
      | some e => e.1==s && bruteWalk t n e.2 (es.take i++es.drop (i+1)))

def witnessOK (es : List Arc) (s t : Nat) : Option (List Arc) → Bool
  | none => !(bruteWalk t es.length s es)
  | some w => walkBool t s w && es.length==w.length &&
      arcs.all (fun e => es.count e==w.count e) &&
      (List.range 3).all (fun a => labelCount label a es==labelCount label a w) &&
      weighted weight es==weighted weight w

def testOne (counts : List Nat) (s t : Nat) : Bool :=
  let x := countFn counts
  let es := expandCounts arcs x
  let multiplicity := fun a => labelCount label a es
  let charge := weighted weight es
  witnessOK es s t (eulerExec Prod.fst Prod.snd es s t) &&
    witnessOK es s t
      (checkedExtract Prod.fst Prod.snd label weight arcs (List.range 3)
        (List.range 3) x s t multiplicity charge)

def cases : List (List Nat × Nat × Nat) :=
  (countVectors 9 5).flatMap (fun x =>
    (List.range 3).flatMap (fun s => (List.range 3).map (fun t => (x,s,t))))

#eval (cases.length, (cases.filter (fun (x,s,t) => !(testOne x s t))).length)

-- Initial greedy traversal closes 0→1→0, then the unused loop at 1
-- must be spliced into the interior of this trail.
#eval eulerExec Prod.fst Prod.snd ([(0,1),(1,0),(1,1)] : List Arc) 0 0
-- Disconnected balanced cycles are rejected.
#eval eulerExec Prod.fst Prod.snd ([(0,0),(1,1)] : List Arc) 0 0
-- Exact edge, label and cost certificate accepted; incorrect cost rejected.
#eval checkedExtract Prod.fst Prod.snd label weight arcs (List.range 3) (List.range 3)
  (fun e => if e=(0,1) then 1 else if e=(1,0) then 1 else if e=(1,1) then 1 else 0)
  0 0 (fun a => if a=1 then 2 else if a=2 then 1 else 0) 6
#eval checkedExtract Prod.fst Prod.snd label weight arcs (List.range 3) (List.range 3)
  (fun e => if e=(0,1) then 1 else if e=(1,0) then 1 else if e=(1,1) then 1 else 0)
  0 0 (fun a => if a=1 then 2 else if a=2 then 1 else 0) 7

end ExtractionTest
