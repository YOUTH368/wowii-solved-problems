import EmbeddedGlobalOptimizer
namespace R88TypedTests
open GlobalTypedBridge ComponentOrderCost ParityAutomaton

def family (j : Nat) : TypedComponent 0 :=
  let m := if j=0 then 2 else 1
  {m := m, t := 1,
   base := fun _=>0, B := fun _ _=>false, X := fun _ _=>false,
   E := fun u v => (j==0) && (u.val != v.val),
   D := fun _ _ => j==0,
   emb := fun v => match v with
     | .inl i => Fin.elim0 i
     | .inr i => .outside j i.val,
   coverOrder := fun _ => []}

def vertices : List Vertex := [.outside 0 0,.outside 0 1,.outside 1 0]
def GB : Nat→Nat→Bool := fun _ _=>false
def GA : Nat→Nat→Nat→Bool := fun _ _ _=>false
def GC : Nat→Nat→Nat→Bool := fun j u v=> (j==0)&&(u != v)
def score (b : Bool) (w : List Vertex) : Nat := maskCost GB GA GC b (fun _=>true) [] w
def key : Vertex→Nat
  | .cover a => a+100
  | .outside j a => 10*j+a
def check (b : Bool) : Bool :=
  match typedReferenceOrder family GB GA GC b [0,1] vertices with
  | none => false
  | some order =>
    let all := allPermutations vertices
    let actual := (all.map (score b)).foldl min 100
    all.any (fun w => w.map key == order.map key) && (score b order==actual)
#eval (typedReferenceOrder family GB GA GC false [0,1] vertices).map (fun w => w.map key)
#eval check false
#eval check true
end R88TypedTests
