import RawActualOptimizer
open GraphDeletionBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def noEdge (_ _ : Nat) : Bool := false
def edge (u v : Nat) : Bool := u != v
def path (u v : Nat) : Bool := decide (u+1=v ∨ v+1=u)
#eval rawActualOptimize noEdge [] 0 0 false
#eval rawActualOptimize noEdge [0] 1 0 false
#eval rawActualOptimize edge [0,1] 1 0 false
#eval rawActualOptimize edge [0,1] 1 0 true
#eval rawActualOptimize noEdge [0,1] 1 0 false
#eval rawActualOptimize path [0,1,2,3] 1 0 true
#eval rawActualOptimize noEdge [0] 0 0 true
