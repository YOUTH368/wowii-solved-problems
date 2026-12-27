import RawObjectiveBridge
open GraphDeletionBridge ComponentOrderCost CertifiedDeletion
def path (u v : Nat) : Bool := decide (u+1=v ∨ v+1=u)
def C := components path (survivors [0,1,2,3,4] [2])
def S := [2]
#eval C
#eval (tags S C).map (decodeDefault 99 S C)
#eval let ts:=tags S C
      ts.all (fun u=>ts.all (fun v=>adj (coverAdj path S) (crossAdj path S C) (internalAdj path S C) u v ==
        path (decodeDefault 99 S C u) (decodeDefault 99 S C v)))
#eval let ts := tags S C
      maskCost (coverAdj path S) (crossAdj path S C) (internalAdj path S C) true (fun _=>true) [] ts ==
        rawCost path true [] (ts.map (decodeDefault 99 S C))
