import AffineCoefficientBounds
open AssignmentPrices
def costs (v : Fin 3) (c : Bool) : Int :=
  match v.val,c with
  | 0,false=>3 | 0,true=>9
  | 1,false=> -2 | 1,true=>5
  | _,false=>6 | _,true=> -4
def vertices := List.finRange 3
def categories : List Bool := [false,true]
def prices := universalPriceCandidates costs vertices categories

#eval prices.length
#eval prices.map (fun p=>[p false,p true])
#eval (List.range 4).map (fun q=>
  ((prices.map (fun p=>affinePrice costs p categories vertices (fun c=>if c then q else 3-q))).foldl max (-1000)))
-- direct physical assignment optimum [7,-3,3,10], by choosing q smallest cost increments (-10,6,7).
#eval prices.all (fun p=>Int.natAbs (p false)≤36 && Int.natAbs (p true)≤36)
