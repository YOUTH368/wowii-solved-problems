import T31Close

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem order34_count31_omission (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V=34) (ht : (countSet G).card=31)
    (hz0 : 0∈countSet G) : ∃ T : Finset V, CanOmit G T ∧ 16≤T.card := by
  classical
  by_contra he
  have hF : Fails G := by
    intro h
    obtain ⟨T,hT,hC⟩ := h
    exact he ⟨T,hT,by simpa only [ht] using hC⟩
  have hOdd : Odd (countSet G).card := by rw [ht]; decide
  obtain ⟨_,rr,hCase,hRank,hMono⟩ := order34_failure_profile G hc hshape hOdd hn hF
  rcases hCase with ⟨_,hCase⟩ | ⟨hh,_⟩
  · have hCase : ((highVertices G).card=29 ∧ 62≤caps39Code (alwaysMask 31 rr.mask)) ∨
        ((highVertices G).card=30 ∧ 63≤caps39Code (alwaysMask 31 rr.mask)) := by
      simpa only [ht] using hCase
    obtain ⟨extra,hh,hm⟩ : ∃ extra : Bool, (highVertices G).card=t31H extra ∧
        ((caps39Code (alwaysMask 31 rr.mask)=62 ∧ extra=false) ∨ caps39Code (alwaysMask 31 rr.mask)=63) := by
      have hB : ∀ m : Caps39, caps39Code m≤63 := by decide +kernel
      have hLe := hB (alwaysMask 31 rr.mask)
      rcases hCase with ⟨hH,hM⟩ | ⟨hH,hM⟩
      · refine ⟨false,hH,?_⟩
        by_cases heq : caps39Code (alwaysMask 31 rr.mask)=62
        · exact Or.inl ⟨heq,rfl⟩
        · exact Or.inr (by omega)
      · exact ⟨true,hH,Or.inr (by omega)⟩
    obtain ⟨d⟩ := exists_t31_profile G hshape rr extra ht hh hm hRank hMono
    let R := t31Pick extra d.upper (h31FrontIndex d.near)
    have hCert : t31Valid extra d.upper R d.near := t31_exact_for_actual extra d.upper d.near d.upper_when_extra
    obtain ⟨c⟩ := exists_t31_cone d R.a hCert.2.1 hCert.1
    obtain ⟨L1,L2,hDisj,hLow,hInd,hDeg,hL1,hL2,hCard⟩ := exists_low_cover_of_canonical G hc (by omega) hshape
    have hCard' : 33-t31H extra≤L1.card+2*L2.card := by
      rw [hn,hh] at hCard
      omega
    have hInj (he : extra=false) : Set.InjOn (triangleCount G) (highVertices G:Set V) := by
      have hH : (highVertices G).card=29 := by simpa [he,t31H] using hh
      exact (order34_high_two_budget G hshape hn (by omega) (by omega) (by omega)).2.2
    rcases hshape with ⟨_,hAllPos⟩ | ⟨z,l,hz,hl,hzl,_,_,hZ⟩
    · obtain ⟨w,_,hw⟩ := mem_image.mp hz0
      have := hAllPos w
      omega
    · obtain ⟨hzH,hlH⟩ := canonical_leaf_support G hz hl hzl hZ
      have hzN : cutNbrs G z={l} := by ext v; rw [mem_cutNbrs,mem_singleton,hZ]
      let T : T31Frame c := ⟨z,l,hzH,hlH,hzN,L1,L2,hDisj,hLow,hInd,hDeg,hL1,hL2,hCard'⟩
      obtain ⟨S,hS,hs⟩ := T.close hInj hCert
      exact he ⟨S,hS,by omega⟩
  · omega

theorem exists_catalog_counterexample_le_33 (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤33 ∧ @Fintype.card X fX≤Fintype.card V ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hXV,hJC,hJF,hC⟩ :=
    exists_catalog_counterexample_le_33_or_count31_order34 G hc hn hfail
  rcases hC with h33 | ⟨h34,hJs,hz,ht,_⟩
  · exact ⟨X,fX,dX,J,hX,h33,hXV,hJC,hJF⟩
  · have hF := (@fails_iff_gammaTwo_gt X fX dX J).2 hJF
    obtain ⟨T,hT,hs⟩ := @order34_count31_omission X fX dX J hJC hJs h34 ht hz
    exact (hF ⟨T,hT,by simpa only [ht] using hs⟩).elim

#print axioms order34_count31_omission
#print axioms exists_catalog_counterexample_le_33
end Wowii384b.Kernel

