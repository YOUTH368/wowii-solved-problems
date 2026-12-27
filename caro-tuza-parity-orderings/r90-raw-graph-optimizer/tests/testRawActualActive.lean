import RawActualOptimizer
open GraphDeletionBridge
def path (u v : Nat) : Bool := decide (u+1=v ∨ v+1=u)
def C := components path [0,1,3,4]
#eval rawActualOptimize path [] 0 0 false
#eval rawActualOptimize path [0,1,2,3] 1 0 false
#eval rawActualOptimize path [0] 0 1 false
#eval rawActualOptimize path [0,1] 0 2 true
#eval (actualTypedFamily path [2] C 0).t
#eval (actualTypedFamily path [2] C 1).t
#eval rawActualOptimize path [0] 1 0 false
#eval rawActualOptimize path [0,1] 1 0 false
#eval rawActualOptimize path [0,1] 1 0 true
