import Order32ResidualCore
import Baseline33Graph

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem exists_catalog_counterexample_le_32_or_rich_order33 (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G)
    :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card V ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤32 ∨
        @Fintype.card X fX=33 ∧ @CanonicalShape X fX dX J ∧
        (let t := (@countSet X fX dX J).card
         let h := (@highVertices X fX J).card
         (t=31 ∨ t=33) ∧ (h=t-2 ∨ h=t-1) ∧ 0∈@countSet X fX dX J ∧
           (∃ r : @AlwaysRanked X fX dX J, baselineResidual33 t h r.mask) ∧
           (h=t-1 → ∃ v∈@highVertices X fX J,(@cutNbrs X fX J v).card=3 ∧ ¬∃ z : X,@cutNbrs X fX J z={v}))) :=
  exists_catalog_counterexample_le_32_or_rich_order33_of_screen G hc hn hfail baseline33Score

#print axioms exists_catalog_counterexample_le_32_or_rich_order33
end Wowii384b.Kernel

