import H32Close
import H31Final

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem order34_h32_count33_omission (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=34) (ht : (countSet G).card=33)
    (hh : (highVertices G).card=32) : ∃ T : Finset V, CanOmit G T ∧ 17≤T.card := by
  classical
  by_cases hz : 0∈countSet G
  · obtain ⟨F⟩ := exists_low32_shape G hshape (by omega) hz
    obtain ⟨r,hRank,hMono⟩ := exists_always_ranked_sorted G (by omega) (by omega) (by omega)
    by_cases hCase : alwaysResidual34 (countSet G).card (highVertices G).card r.mask
    · have hM : 60≤caps39Code (alwaysMask 33 r.mask) := by
        simpa only [alwaysResidual34,ht,show ¬ ((33:ℕ)=31) by decide,
          false_and,false_or,eq_self_iff_true,true_and] using hCase
      obtain ⟨d⟩ := exists_h32_profile G hshape r ht hh hM hRank hMono
      let R := h32Pick (h32FrontIndex d.near) d.m
      have hCert : h32Valid R (max35Mask d.m) d.near false := h32_exact_for_actual d.m d.near
      obtain ⟨a⟩ := exists_h32_cone d R.a hCert.1
      obtain ⟨b⟩ := exists_h32_cone d R.b hCert.2.1
      let K : H32Frame a b := ⟨hCert.2.2.1,F⟩
      obtain ⟨T,hT,hs⟩ := K.close hCert
      exact ⟨T,hT,by omega⟩
    · obtain ⟨T,hT,hs⟩ := always_ranked_omission34 G hc hshape hn (by omega) (by omega)
        (by rw [ht]) (Or.inr (by omega)) r hCase
      exact ⟨T,hT,by simpa only [ht] using hs⟩
  · have hPos (w : V) : 0<triangleCount G w := by
      by_contra hw
      exact hz (mem_image.mpr ⟨w,mem_univ _,by omega⟩)
    exact all_positive_high32_omission G (by omega) hPos ht hh

theorem exists_catalog_counterexample_le_33_or_count31_order34 (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card V ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤33 ∨ @Fintype.card X fX=34 ∧ @CanonicalShape X fX dX J ∧
        (0∈@countSet X fX dX J) ∧ (@countSet X fX dX J).card=31 ∧
        ∃ r : @AlwaysRanked X fX dX J,
          ((@highVertices X fX J).card=29 ∧ 62≤caps39Code (alwaysMask 31 r.mask)) ∨
          ((@highVertices X fX J).card=30 ∧ 63≤caps39Code (alwaysMask 31 r.mask))) := by
  obtain ⟨X,fX,dX,J,hX,hXV,hJC,hJF,hC⟩ :=
    exists_catalog_counterexample_le_33_or_narrow34 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,hXV,hJC,hJF,?_⟩
  rcases hC with h33 | ⟨h34,hJs,hz,hN,hh,r,hR⟩
  · exact Or.inl h33
  · rcases hR with ⟨ht,hC⟩ | ⟨ht,_⟩
    · exact Or.inr ⟨h34,hJs,hz,ht,r,by simpa only [ht] using hC⟩
    · have hH : (@highVertices X fX J).card=32 := by
        rcases hh with h | h
        · exact (hN ⟨ht,by omega⟩).elim
        · omega
      have hF := (@fails_iff_gammaTwo_gt X fX dX J).2 hJF
      obtain ⟨T,hT,hs⟩ := @order34_h32_count33_omission X fX dX J hJC hJs h34 ht hH
      exact (hF ⟨T,hT,by simpa only [ht] using hs⟩).elim

#print axioms order34_h32_count33_omission
#print axioms exists_catalog_counterexample_le_33_or_count31_order34
end Wowii384b.Kernel

