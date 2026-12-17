import Pos34Close
import Near36DoubleActual
import Single36Close

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canonical_omission_order36 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=36) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2≤T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  by_cases hBig : t≤h
  · exact omission_of_high_enough G hBig
  by_cases hSmall : t≤17
  · exact canonical_omission_order36_small G hc hshape hn hSmall
  have hOdd' : t%2=1 := by
    obtain ⟨b,hb⟩ := hOdd
    change t=2*b+1 at hb
    omega
  have ht : t≤36 := by
    rw [←hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have hge : t-2≤h := highVertices_card_ge_countSet_sub_two G
  have hh : h=t-2 ∨ h=t-1 := by omega
  obtain ⟨r,hRank⟩ := exists_always_ranked_with_lower G (by omega) (by omega) (by omega)
  by_cases hExc : alwaysResidual36 t h r.mask
  · obtain ⟨ht35,hhi,hm⟩ := hExc
    change (countSet G).card=35 at ht35
    have hm' : caps39Code (alwaysMask 35 r.mask)=62 ∨ caps39Code (alwaysMask 35 r.mask)=63 := by
      simpa only [t,ht35] using hm
    rw [ht35]
    have hshape' := hshape
    rcases hshape' with ⟨_,hPos⟩ | ⟨z,ell,hz0,hell,hze,_,_,hzN⟩
    · have hLow := countSet_le_high_add_one G hPos
      have hh34 : (highVertices G).card=34 := by change h=34; omega
      exact order36_all_positive_high34 G hPos ht35 hh34
    · rcases hhi with h33 | h34
      · obtain ⟨q⟩ := exists_near36_profile G r false ht35 h33 hm' hRank
        by_cases hb : q.upper=true ∨ nearCode q.near≠112
        · exact canonical_single36_branch G hc hshape hn (extra := false) h33 q (Or.inr hb) z ell hz0 hell hze hzN
        · have h0 : q.upper=false := Bool.eq_false_iff.mpr (fun h => hb (Or.inl h))
          have h112 : nearCode q.near=112 := Classical.byContradiction (fun h => hb (Or.inr h))
          exact canonical_near36_double_branch G hc hshape hn h33 q h0 h112
      · obtain ⟨q⟩ := exists_near36_profile G r true ht35 h34 hm' hRank
        exact canonical_single36_branch G hc hshape hn (extra := true) h34 q (Or.inl rfl) z ell hz0 hell hze hzN
  · exact always_ranked_omission36 G hc hshape hn (by omega) (by omega) hOdd' hh r hExc

section Bound35
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_35 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2<Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤35 ∧
      @Fintype.card X fX≤Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_36 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  have h36 : @Fintype.card X fX=36 := by omega
  exact hJF (@canonical_omission_order36 X fX dX J hJC hJs h36 hJo)

/-- If the original catalog inequality fails, it fails on a connected
finite simple graph of order 3..35. No search of those orders is asserted. -/
theorem exists_catalog_counterexample_le_35 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2<Fintype.card W)
    (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤35 ∧
      @Fintype.card X fX≤Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_35 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound35

#print axioms canonical_omission_order36
#print axioms exists_canonical_failure_le_35
#print axioms exists_catalog_counterexample_le_35
end Wowii384b.Kernel
