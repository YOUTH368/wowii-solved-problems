import Max35Close
import Max35NumericProof
import Order35Maximal

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem order35_maximal_residue_omission (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=35) (ht : (countSet G).card=35) (hh : (highVertices G).card=33)
    (d : Max35Profile G) : ∃ T : Finset V, CanOmit G T ∧ 18≤T.card := by
  classical
  have htimg : (Finset.univ.image (triangleCount G)).card=(Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hi : Function.Injective (triangleCount G) := fun _ _ h =>
    Finset.injOn_of_card_image_eq htimg (mem_univ _) (mem_univ _) h
  obtain ⟨z,x,l,a,b,hzx,hab,hzP,hxP,hlP,haP,hbP,hComp,hNz,hNx,_⟩ :=
    canonical_two_low_structure G hshape (by omega) hi
  let R := max35Pick d.m d.near
  have hCert : max35Valid R (max35Mask d.m) d.near := max35_exact_numeric d.m d.near
  obtain ⟨c⟩ := exists_max35_cone d R.a hCert.1
  obtain ⟨e⟩ := exists_max35_cone d R.b hCert.2.1
  let F : Max35Frame c e := ⟨hCert.2.2.1,z,x,hzx,hzP,hxP,hComp,by rw [hNz,card_singleton],
    by rw [hNx]; simp [hab],⟨by rw [hNz]; exact singleton_subset_iff.mpr hlP,
      by rw [hNx]; exact insert_subset haP (singleton_subset_iff.mpr hbP)⟩⟩
  obtain ⟨T,hT,h⟩ := F.close hn hi hCert
  exact ⟨T,hT,by omega⟩

theorem order35_no_canonical_failure (G : SimpleGraph V) (hc : G.Connected)
    (hn : Fintype.card V=35) (hshape : CanonicalShape G)
    (hOdd : Odd (countSet G).card) : ¬ Fails G := by
  intro hF
  obtain ⟨ht,hh,_⟩ := order35_failure_high33_only G hc hshape hn hOdd hF
  obtain ⟨r,hRank,hMono⟩ := exists_always_ranked_sorted G (by omega) (by omega) (by omega)
  have hR : alwaysResidual35 (countSet G).card (highVertices G).card r.mask := by
    by_contra he
    exact hF (always_ranked_omission35 G hc hshape hn (by omega) (by omega)
      (by rw [ht]) (Or.inl (by omega)) r he)
  have h59 : 59≤caps39Code (alwaysMask 35 r.mask) := by
    simpa only [alwaysResidual35,ht,hh,show ¬ ((35:ℕ)=33) by decide,show ¬ ((33:ℕ)=34) by decide,
      false_and,true_and,or_false,false_or,eq_self_iff_true] using hR
  have h60 : 60≤caps39Code (alwaysMask 35 r.mask) := by
    by_contra h
    have he : caps39Code (alwaysMask 35 r.mask)=59 := by omega
    obtain ⟨T,hT,hs⟩ := order35_high33_cap59 G hshape hn ht hh r he
    exact hF ⟨T,hT,by simpa only [ht] using hs⟩
  obtain ⟨d⟩ := exists_max35_profile G r ht hh h60 hRank hMono
  obtain ⟨T,hT,h⟩ := order35_maximal_residue_omission G hshape hn ht hh d
  exact hF ⟨T,hT,by simpa only [ht] using h⟩

theorem exists_catalog_counterexample_le_34 (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤34 ∧ @Fintype.card X fX≤Fintype.card V ∧
      J.Connected ∧ @catalogUpperBound X fX dX J<gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hB,hXV,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_35 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  have hX34 : @Fintype.card X fX≤34 := by
    by_contra he
    have h35 : @Fintype.card X fX=35 := by omega
    exact @order35_no_canonical_failure X fX dX J hJC h35 hJs hJo hJF
  exact ⟨X,fX,dX,J,hX,hX34,hXV,hJC,(@fails_iff_gammaTwo_gt X fX dX J).mp hJF⟩

#print axioms order35_maximal_residue_omission
#print axioms exists_catalog_counterexample_le_34
end Wowii384b.Kernel

