import ExecutableGraphWitness

open ComponentOrderCost ParityAutomaton

def key : Vertex → Nat
  | .cover u => u
  | .outside j u => 8 + 8*j + u

def directCheck (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (ids : List Nat) (vs : List Vertex) (typeB : Bool) : Bool :=
  match fullOptimalOrder B A C typeB ids vs with
  | none => false
  | some w =>
    let cost := maskCost B A C typeB (fun _ => true) [] w
    (w.length == vs.length) &&
      ((w.map key).mergeSort == (vs.map key).mergeSort) &&
      (allPermutations vs).all (fun u => cost ≤ maskCost B A C typeB (fun _ => true) [] u)

def coverAdj (u v : Nat) : Bool := u != v
def outsideAdj (j v u : Nat) : Bool := (j+v+u)%2==0
def internalAdj (j u v : Nat) : Bool := u != v && (j+u+v)%3 != 0

#eval directCheck coverAdj outsideAdj internalAdj [] [] false
#eval directCheck coverAdj outsideAdj internalAdj [] [.cover 0,.cover 1,.cover 2] true
#eval directCheck coverAdj outsideAdj internalAdj [0,1] [.outside 0 0,.outside 0 1,.outside 1 0,.outside 1 1] false
#eval directCheck coverAdj outsideAdj internalAdj [0,1] [.cover 0,.cover 1,.outside 0 0,.outside 0 1,.outside 1 0,.outside 1 1] false
#eval directCheck coverAdj outsideAdj internalAdj [0,1] [.cover 0,.cover 1,.outside 0 0,.outside 0 1,.outside 1 0,.outside 1 1] true
#eval directCheck coverAdj outsideAdj internalAdj [0,1,2] [.cover 0,.cover 1,.outside 0 0,.outside 0 1,.outside 1 0,.outside 1 1] true
