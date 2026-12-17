import Order37Reduction
import High36Close
import Single37Close

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canonical_omission_order37 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=37) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2≤T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  by_cases hBig : t≤h
  · exact omission_of_high_enough G hBig
  by_cases hSmall : t≤17
  · exact canonical_omission_order37_small G hc hshape hn hSmall
  have hOdd' : t%2=1 := by
    obtain ⟨b,hb⟩ := hOdd
    change t=2*b+1 at hb
    omega
  have ht : t≤37 := by
    rw [←hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have hge : t-2≤h := highVertices_card_ge_countSet_sub_two G
  have hh : h=t-2 ∨ h=t-1 := by omega
  obtain ⟨r,hRank⟩ := exists_always_ranked_with_lower G (by omega) (by omega) (by omega)
  by_cases hExc : alwaysResidual37 t h r.mask
  · obtain ⟨ht37,hhi,hm⟩ := hExc
    change (countSet G).card=37 at ht37
    rw [ht37]
    rcases hhi with hh35 | hh36
    · obtain ⟨q⟩ := exists_near37_profile G r ht37 hh35 (by simpa only [t,ht37] using hm) hRank
      by_cases hu : q.upper=true ∨ nearCode q.near≠112
      · exact canonical_single37_branch G hshape hn ht37 hh35 q hu
      · have h0 : q.upper=false := Bool.eq_false_iff.mpr (fun h => hu (Or.inl h))
        have h112 : nearCode q.near=112 := Classical.byContradiction (fun h => hu (Or.inr h))
        exact canonical_near37_double_branch G hshape hn ht37 hh35 q h0 h112
    · exact canonical_order37_high36 G hshape hn ht37 hh36
  · exact always_ranked_omission37 G hc hshape hn (by omega) (by omega) hOdd' hh r hExc

section Bound36
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_36 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 36 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_37 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  have h37 : @Fintype.card X fX=37 := by omega
  exact hJF (@canonical_omission_order37 X fX dX J hJC hJs h37 hJo)

/-- If the catalog inequality fails, it fails for a connected finite
simple graph of order 3..36. This is a reduction, not a finite search
of the remaining orders and not a full solution of the conjecture. -/
theorem exists_catalog_counterexample_le_36 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 36 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_36 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound36

#print axioms canonical_omission_order37
#print axioms exists_canonical_failure_le_36
#print axioms exists_catalog_counterexample_le_36
end Wowii384b.Kernel
