import Order35Residual
import Single33Close
import One34NearClose
import Cap59Actual35

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem order35_failure_high33_only (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=35)
    (hOdd : Odd (countSet G).card) (hF : Fails G) :
    (countSet G).card=35 ∧ (highVertices G).card=33 ∧
      ∃ r : AlwaysRanked G, 60≤caps39Code (alwaysMask 35 r.mask) := by
  classical
  obtain ⟨d⟩ := order35_failure_profile G hc hshape hOdd hn hF
  let t := (countSet G).card
  let h := (highVertices G).card
  have ht : t=33 ∨ t=35 := d.screen.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hh : h=t-2 ∨ h=t-1 := d.highs
  obtain ⟨r,hRank⟩ := exists_always_ranked_with_lower G (by omega) (by omega) (by omega)
  have hR : alwaysResidual35 t h r.mask := by
    by_contra he
    exact hF (always_ranked_omission35 G hc hshape hn (by omega) (by omega)
      (by change t%2=1; rcases ht with a | a <;> rw [a]) hh r he)
  have ht35 : t=35 := by
    rcases ht with ht | ht
    · exfalso
      have hcode : 62≤caps39Code (alwaysMask 33 r.mask) := by
        rcases hR with hR | hR
        · simpa only [ht] using hR.2
        · omega
      have hx : caps39Code (alwaysMask 33 r.mask)=62 ∨ caps39Code (alwaysMask 33 r.mask)=63 := by
        have hB : ∀ m : Caps39, caps39Code m≤63 := by decide +kernel
        have hb := hB (alwaysMask 33 r.mask)
        omega
      obtain ⟨z,w,hz,hw,hN⟩ := d.hasZeroLeaf
      have hzw : G.Adj z w := mem_cutNbrs.mp (hN.symm ▸ mem_singleton_self _)
      have hwp := high_pos_of_canonical G hshape hw
      have hzN (v : V) : G.Adj z v ↔ v=w := by rw [←mem_cutNbrs,hN,mem_singleton]
      have hh' : h=31 ∨ h=32 := by omega
      rcases hh' with h31 | h32
      · obtain ⟨p⟩ := exists_near33_profile G r false ht h31 hx hRank
        obtain ⟨T,hT,hs⟩ := canonical_single33_branch G hc hshape hn (extra := false) h31 p z w hz hwp hzw hzN
        exact hF ⟨T,hT,by simpa only [show (countSet G).card=33 from ht] using hs⟩
      · obtain ⟨p⟩ := exists_near33_profile G r true ht h32 hx hRank
        obtain ⟨T,hT,hs⟩ := canonical_single33_branch G hc hshape hn (extra := true) h32 p z w hz hwp hzw hzN
        exact hF ⟨T,hT,by simpa only [show (countSet G).card=33 from ht] using hs⟩
    · exact ht
  have hh33 : h=33 := by
    by_contra hh'
    have hh34 : (highVertices G).card=34 := by change h=34; omega
    have h1 := d.high34_forces_count_one hh34
    obtain ⟨r',hm⟩ := order35_high34_count_one_structure G hshape hn ht35 hh34 h1 hF
    obtain ⟨T,hT,hs⟩ := one34_unsaturated_omission G hshape hh34 r' hm
    exact hF ⟨T,hT,by simpa only [show (countSet G).card=35 from ht35] using hs⟩
  refine ⟨ht35,hh33,r,?_⟩
  have h59 : caps39Code (alwaysMask 35 r.mask)≠59 := by
    intro he
    obtain ⟨T,hT,hs⟩ := order35_high33_cap59 G hshape hn ht35 hh33 r he
    exact hF ⟨T,hT,by simpa only [show (countSet G).card=35 from ht35] using hs⟩
  rcases hR with hR | hR
  · omega
  · rcases hR.2 with hR | hR
    · have hh' : 59≤caps39Code (alwaysMask 35 r.mask) := by simpa only [ht35] using hR.2
      omega
    · omega

section Global
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_catalog_counterexample_le_34_or_maximal35 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2<Fintype.card W)
    (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤34 ∨ @Fintype.card X fX=35 ∧ @CanonicalShape X fX dX J ∧
        (@countSet X fX dX J).card=35 ∧ (@highVertices X fX J).card=33 ∧
          ∃ r : @AlwaysRanked X fX dX J, 60≤caps39Code (alwaysMask 35 r.mask)) := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_35 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  refine ⟨X,fX,dX,J,hX,hXW,hJC,(@fails_iff_gammaTwo_gt X fX dX J).mp hJF,?_⟩
  by_cases he : @Fintype.card X fX≤34
  · exact Or.inl he
  · have h35 : @Fintype.card X fX=35 := by omega
    exact Or.inr ⟨h35,hJs,@order35_failure_high33_only X fX dX J hJC hJs h35 hJo hJF⟩

end Global

#print axioms exists_catalog_counterexample_le_34_or_maximal35
end Wowii384b.Kernel
