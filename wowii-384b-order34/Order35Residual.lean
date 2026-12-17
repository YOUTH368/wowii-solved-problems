import AlwaysCap35Screen
import Pos32Close

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Testable shape of any remaining order-35 witness. -/
structure Order35ResidualData (G : SimpleGraph V) where
  r : AlwaysRanked G
  screen : alwaysResidual35 (countSet G).card (highVertices G).card r.mask
  highs : (highVertices G).card=(countSet G).card-2 ∨ (highVertices G).card=(countSet G).card-1
  hasZeroLeaf : ∃ z w, triangleCount G z=0 ∧ w∈highVertices G ∧ cutNbrs G z={w}
  high34_forces_count_one : (highVertices G).card=34 → ∃ w∈highVertices G, triangleCount G w=1

theorem order35_failure_profile (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hOdd : Odd (countSet G).card)
    (hn : Fintype.card V=35) (hF : Fails G) :
    Nonempty (Order35ResidualData G) := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  have hH : ¬ t≤h := fun he => hF (omission_of_high_enough G he)
  have hS : ¬ t≤17 := fun he => hF (canonical_omission_order35_small G hc hshape hn he)
  have hOdd' : t%2=1 := by
    obtain ⟨b,hb⟩ := hOdd
    change t=2*b+1 at hb
    omega
  have ht : t≤35 := by
    rw [←hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have hge : t-2≤h := highVertices_card_ge_countSet_sub_two G
  have hh : h=t-2 ∨ h=t-1 := by omega
  obtain ⟨r,_⟩ := exists_always_ranked_with_lower G (by omega) (by omega) (by omega)
  have hR : alwaysResidual35 t h r.mask := by
    by_contra he
    exact hF (always_ranked_omission35 G hc hshape hn (by omega) (by omega) hOdd' hh r he)
  refine ⟨⟨r,hR,hh,?_,?_⟩⟩
  · rcases hshape with ⟨_,hPos⟩ | ⟨z,w,hz,hw,hzw,_,_,hN⟩
    · exfalso
      have hPosBound := countSet_le_high_add_one G hPos
      change t≤h+1 at hPosBound
      rcases hR with ⟨ht33,_⟩ | ⟨ht35,_⟩
      · have hh32 : h=32 := by omega
        obtain ⟨T,hT,hs⟩ := order35_all_positive_high32 G hn hPos ht33 hh32
        exact hF ⟨T,hT,by simpa only [show (countSet G).card=33 from ht33] using hs⟩
      · have hh34 : h=34 := by omega
        obtain ⟨T,hT,hs⟩ := order36_all_positive_high34 G hPos ht35 hh34
        exact hF ⟨T,hT,by simpa only [show (countSet G).card=35 from ht35] using hs⟩
    · exact ⟨z,w,hz,(canonical_leaf_support G hz hw hzw hN).2,by
        ext v
        rw [mem_cutNbrs,mem_singleton,hN]⟩
  · intro hh34
    by_contra hNone
    have hLarge (w : V) (hw : w∈highVertices G) : 2≤triangleCount G w := by
      have hp := high_pos_of_canonical G hshape hw
      have he : triangleCount G w≠1 := fun h => hNone ⟨w,hw,h⟩
      omega
    have ht35 : (countSet G).card=35 := by
      change h=34 at hh34
      change t=35
      omega
    obtain ⟨T,hT,hs⟩ := order35_high34_counts_ge_two G hn ht35 hh34 hLarge
    exact hF ⟨T,hT,by simpa only [ht35] using hs⟩

section Global
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_catalog_counterexample_le_34_or_residual35 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2<Fintype.card W)
    (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤34 ∨ @Fintype.card X fX=35 ∧ Nonempty (@Order35ResidualData X fX dX J)) := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_35 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  refine ⟨X,fX,dX,J,hX,hXW,hJC,(@fails_iff_gammaTwo_gt X fX dX J).mp hJF,?_⟩
  by_cases he : @Fintype.card X fX≤34
  · exact Or.inl he
  · have h35 : @Fintype.card X fX=35 := by omega
    exact Or.inr ⟨h35,@order35_failure_profile X fX dX J hJC hJs hJo h35 hJF⟩

end Global

#print axioms order35_failure_profile
#print axioms exists_catalog_counterexample_le_34_or_residual35
end Wowii384b.Kernel
