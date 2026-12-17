import AlwaysCap34Graph
import HighImageBudget34
import LowNeighborsBudget34
import PositiveHigh30Close
import PositiveHigh32Any

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem order34_high_two_budget (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=34) (ht : (countSet G).card≤33)
    (hh : (highVertices G).card=(countSet G).card-2)
    (hT : 19≤(countSet G).card) :
    0∈countSet G ∧ (∀ w∈highVertices G, 2≤triangleCount G w) ∧
      Set.InjOn (triangleCount G) (highVertices G:Set V) := by
  apply canonical_high_two_below_count G hshape <;> omega

theorem order34_high_one_budget (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=34) (ht : (countSet G).card≤33)
    (hh : (highVertices G).card=(countSet G).card-1) (hT : 19≤(countSet G).card) :
    let H := highVertices G
    let I := H.image (triangleCount G)
    (0∈countSet G ∧ 1∉I ∧ H.card-I.card=1) ∨ H.card-I.card=0 := by
  apply canonical_high_one_below_count G hshape <;> omega

theorem order34_failure_profile (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hOdd : Odd (countSet G).card)
    (hn : Fintype.card V=34) (hF : Fails G) :
    let t := (countSet G).card
    let h := (highVertices G).card
    (h=t-2 ∨ h=t-1) ∧
      ∃ r : AlwaysRanked G, alwaysResidual34 t h r.mask ∧
        (∀ i : Fin h, i.val<t-2 → i.val+2≤triangleCount G (r.e i).val) ∧
        (∀ i j : Fin h, i<j → j.val<t-2 → triangleCount G (r.e i).val<triangleCount G (r.e j).val) := by
  dsimp only
  let t := (countSet G).card
  let h := (highVertices G).card
  have hH : ¬ t≤h := fun he => hF (omission_of_high_enough G he)
  have hS : ¬ t≤17 := fun he => hF (canonical_omission_order34_small G hc hshape hn he)
  have hOdd' : t%2=1 := by
    obtain ⟨b,hb⟩ := hOdd
    change t=2*b+1 at hb
    omega
  have ht : t≤34 := by
    rw [←hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have hge : t-2≤h := highVertices_card_ge_countSet_sub_two G
  have hh : h=t-2 ∨ h=t-1 := by omega
  obtain ⟨r,hRank,hMono⟩ := exists_always_ranked_sorted G (by omega) (by omega) (by omega)
  have hR : alwaysResidual34 t h r.mask := by
    by_contra he
    exact hF (always_ranked_omission34 G hc hshape hn (by omega) (by omega) hOdd' hh r he)
  exact ⟨hh,r,hR,hRank,hMono⟩

theorem order34_failure_has_zero (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hOdd : Odd (countSet G).card)
    (hn : Fintype.card V=34) (hF : Fails G) : 0∈countSet G := by
  obtain ⟨hh,r,hR,_,_⟩ := order34_failure_profile G hc hshape hOdd hn hF
  by_contra hZero
  have hPos (w : V) : 0<triangleCount G w := by
    by_contra hw
    exact hZero (mem_image.mpr ⟨w,mem_univ _,by omega⟩)
  have hBound := countSet_le_high_add_one G hPos
  have hOne : (highVertices G).card=(countSet G).card-1 := by
    rcases hh with hh | hh <;> omega
  rcases hR with h31 | h33
  · have ht := h31.1
    obtain ⟨T,hT,hs⟩ := all_positive_high30_omission G (by omega) hPos ht (by omega)
    exact hF ⟨T,hT,by simpa only [ht] using hs⟩
  · have ht := h33.1
    obtain ⟨T,hT,hs⟩ := all_positive_high32_omission G (by omega) hPos ht (by omega)
    exact hF ⟨T,hT,by simpa only [ht] using hs⟩

theorem exists_catalog_counterexample_le_33_or_residual34 (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card V ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤33 ∨ @Fintype.card X fX=34 ∧ @CanonicalShape X fX dX J ∧
        (0∈@countSet X fX dX J) ∧ ((@highVertices X fX J).card=(@countSet X fX dX J).card-2 ∨
          (@highVertices X fX J).card=(@countSet X fX dX J).card-1) ∧
        ∃ r : @AlwaysRanked X fX dX J, alwaysResidual34 (@countSet X fX dX J).card
          (@highVertices X fX J).card r.mask) := by
  obtain ⟨X,fX,dX,J,hX,hB,hXV,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_35 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  have hB34 : @Fintype.card X fX≤34 := by
    by_contra he
    have h35 : @Fintype.card X fX=35 := by omega
    exact @order35_no_canonical_failure X fX dX J hJC h35 hJs hJo hJF
  refine ⟨X,fX,dX,J,hX,hXV,hJC,(@fails_iff_gammaTwo_gt X fX dX J).mp hJF,?_⟩
  by_cases he : @Fintype.card X fX≤33
  · exact Or.inl he
  · have h34 : @Fintype.card X fX=34 := by omega
    obtain ⟨hh,r,hR,_,_⟩ := @order34_failure_profile X fX dX J hJC hJs hJo h34 hJF
    exact Or.inr ⟨h34,hJs,@order34_failure_has_zero X fX dX J hJC hJs hJo h34 hJF,hh,r,hR⟩

#print axioms exists_catalog_counterexample_le_33_or_residual34
end Wowii384b.Kernel

