import WeightedSlotAssignment
open ParityWeights
def flags : List Bool := [false,true,true,false]
def vs : List Nat := [2,4,9,13]
def order := fillSlots flags (vs.take (badCount flags)) (vs.drop (badCount flags))
#eval order
#eval weightedSlots Int.ofNat flags order
#eval weightedSlots Int.ofNat flags [2,9,13,4]
#eval prefixCost [2,4,9,13] 2
#eval fillSlots [false,false] ([] : List Nat) [7,8]
#eval fillSlots [true,true] [7,8] ([] : List Nat)
#eval fillSlots [] ([] : List Nat) []
