/- SPDX-License-Identifier: MIT -/
import OddT33BothCleanSmallFiveEdges
import OddT33BothCleanSmallSixEdgesExcluded
import OddT33BothCleanSmallFiveEdgesExcluded

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem oddu_no_actual_both_clean_t33_high31
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c) (q : Bool)
    (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q,3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q),3≤((cutNbrs G b)\highSide G c (!q)).card) :
    False := by
  have hLo := t33lo_both_clean_small_side_at_least_five_edges
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hHi := (oddu_both_clean_split_support_matching_budget
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB).1
  have hNe6 := oddu_both_clean_small_side_not_six_edges
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hNe5 := oddu_both_clean_small_side_not_five_edges
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  omega

#print axioms oddu_no_actual_both_clean_t33_high31
end Wowii384b.Kernel
