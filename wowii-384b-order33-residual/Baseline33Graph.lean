import Baseline33Num0
import Baseline33Num1
import Baseline33Num2
import Baseline33Combinatorics
namespace Wowii384b.Marking
open Finset
theorem baseline33Score (t h : ℕ) (m : Caps39) (ht17 : 17≤t) (ht34 : t<34)
    (hOdd : t%2=1) (hh : h=t-2 ∨ h=t-1) (hExc : ¬ baselineResidual33 t h m) :
    let p := alwaysP t h m
    let k := baselineK33 p
    p.choose k*((t+1)/2-1) <
      alwaysHighAt t h m k+(32-h)*(p-2).choose k+caps39High (alwaysMask t m)*capMinGain p k := by
  have haux (b : Bool) : Baseline33Num t b m := by
    have hp : t=17 ∨ t=19 ∨ t=21 ∨ t=23 ∨ t=25 ∨ t=27 ∨ t=29 ∨ t=31 ∨ t=33 := by omega
    rcases hp with e|e|e|e|e|e|e|e|e <;> subst t
    exacts [base33_num17 b m,base33_num19 b m,base33_num21 b m,base33_num23 b m,base33_num25 b m,
      base33_num27 b m,base33_num29 b m,base33_num31 b m,base33_num33 b m]
  have hAux (b : Bool) (he : baselineH t b=h) :
      let p := alwaysP t h m
      let k := baselineK33 p
      p.choose k*((t+1)/2-1) <
        alwaysHighAt t h m k+(32-h)*(p-2).choose k+caps39High (alwaysMask t m)*capMinGain p k := by
    have hs := haux b
    unfold Baseline33Num at hs
    dsimp only at hs
    rw [he] at hs
    simpa only [fastChoose_eq,fastAlwaysHighAt_eq] using hs hExc
  exact hh.elim (fun h=>hAux false (by simp [baselineH,h]))
    (fun h=>hAux true (by unfold baselineH; simp only [if_true]; omega))

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem baseline_ranked_omission33 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=33)
    (ht17 : 17≤(countSet G).card) (ht34 : (countSet G).card<34)
    (hMod : (countSet G).card%2=1)
    (hh : (highVertices G).card=(countSet G).card-2 ∨ (highVertices G).card=(countSet G).card-1)
    (r : AlwaysRanked G)
    (hExc : ¬baselineResidual33 (countSet G).card (highVertices G).card r.mask) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2≤T.card :=
  baseline_ranked_score_omission33 G hc hshape hn ht17 ht34 hMod hh r
    (baseline33Score _ _ r.mask ht17 ht34 hMod hh hExc)

#print axioms baseline_ranked_omission33
end Wowii384b.Kernel

