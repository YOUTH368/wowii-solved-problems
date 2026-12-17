import H31Close
import Order34Residual

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem order34_h31_count33_omission (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=34) (ht : (countSet G).card=33)
    (hh : (highVertices G).card=31) : ∃ T : Finset V, CanOmit G T ∧ 17≤T.card := by
  classical
  obtain ⟨hZero,_,hInj⟩ := canonical_high_two_below_count G hshape (by omega) (by omega)
  obtain ⟨F⟩ := exists_low31_shape G hc hshape (by omega) (by omega) hZero
  obtain ⟨r,hRank,hMono⟩ := exists_always_ranked_sorted G (by omega) (by omega) (by omega)
  by_cases hCase : alwaysResidual34 (countSet G).card (highVertices G).card r.mask
  · have hM : 60≤caps39Code (alwaysMask 33 r.mask) := by
      simpa only [alwaysResidual34,ht,show ¬ ((33:ℕ)=31) by decide,
        false_and,false_or,eq_self_iff_true,true_and] using hCase
    obtain ⟨d⟩ := exists_h31_profile G r ht hh hM hRank hMono
    let R := h31Pick (h31FrontIndex d.near) d.m F.pair
    have hCert : h31Valid R (max35Mask d.m) d.near F.pair := h31_exact_for_actual d.m d.near F.pair
    obtain ⟨a⟩ := exists_h31_cone d R.a hCert.2.2.2.1 hCert.1
    obtain ⟨b⟩ := exists_h31_cone d R.b hCert.2.2.2.2.1 hCert.2.1
    let K : H31Frame a b := ⟨hCert.2.2.1,F⟩
    obtain ⟨T,hT,hs⟩ := K.close hInj hCert
    exact ⟨T,hT,by omega⟩
  · obtain ⟨T,hT,hs⟩ := always_ranked_omission34 G hc hshape hn (by omega) (by omega)
      (by rw [ht]) (Or.inl (by omega)) r hCase
    exact ⟨T,hT,by simpa only [ht] using hs⟩

theorem exists_catalog_counterexample_le_33_or_narrow34 (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card V ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤33 ∨ @Fintype.card X fX=34 ∧ @CanonicalShape X fX dX J ∧
        (0∈@countSet X fX dX J) ∧
        (¬ ((@countSet X fX dX J).card=33 ∧ (@highVertices X fX J).card=31)) ∧
        ((@highVertices X fX J).card=(@countSet X fX dX J).card-2 ∨
          (@highVertices X fX J).card=(@countSet X fX dX J).card-1) ∧
        ∃ r : @AlwaysRanked X fX dX J, alwaysResidual34 (@countSet X fX dX J).card
          (@highVertices X fX J).card r.mask) := by
  obtain ⟨X,fX,dX,J,hX,hXV,hJC,hJF,hC⟩ :=
    exists_catalog_counterexample_le_33_or_residual34 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,hXV,hJC,hJF,?_⟩
  rcases hC with h33 | ⟨h34,hJs,hz,hh,r,hR⟩
  · exact Or.inl h33
  · refine Or.inr ⟨h34,hJs,hz,?_,hh,r,hR⟩
    rintro ⟨ht,hHigh⟩
    have hF := (@fails_iff_gammaTwo_gt X fX dX J).2 hJF
    obtain ⟨T,hT,hs⟩ := @order34_h31_count33_omission X fX dX J hJC hJs h34 ht hHigh
    exact hF ⟨T,hT,by simpa only [ht] using hs⟩

#print axioms order34_h31_count33_omission
#print axioms exists_catalog_counterexample_le_33_or_narrow34
end Wowii384b.Kernel

