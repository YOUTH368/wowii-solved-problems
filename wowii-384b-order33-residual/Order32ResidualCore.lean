import Baseline33Combinatorics
import RankedSortedGeneral33
import T29Close33
import MaxCutAnyLeaf33

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def Baseline33Certified : Prop :=
  ∀ (t h : ℕ) (m : Caps39), 17≤t → t<34 → t%2=1 → (h=t-2 ∨ h=t-1) →
    ¬ baselineResidual33 t h m →
    let p := alwaysP t h m
    let k := baselineK33 p
    p.choose k*((t+1)/2-1) <
      alwaysHighAt t h m k+(32-h)*(p-2).choose k+caps39High (alwaysMask t m)*capMinGain p k

theorem order33_failure_narrow_of_screen (G : SimpleGraph V) (hc : G.Connected) (hshape : CanonicalShape G)
    (ho : Odd (countSet G).card) (hn : Fintype.card V=33) (hF : Fails G)
    (hNum : Baseline33Certified) :
    let t := (countSet G).card
    let h := (highVertices G).card
    (t=31 ∨ t=33) ∧ (h=t-2 ∨ h=t-1) ∧ 0∈countSet G ∧
      (∃ r : AlwaysRanked G, baselineResidual33 t h r.mask) ∧
      (h=t-1 → ∃ v∈highVertices G,(cutNbrs G v).card=3 ∧ ¬∃ z : V,cutNbrs G z={v}) := by
  dsimp only
  let t := (countSet G).card
  let h := (highVertices G).card
  have ht : t≤33 := by rw [←hn]; exact card_image_le.trans (le_of_eq card_univ)
  have hOdd : t%2=1 := by obtain ⟨k,hk⟩ := ho; change t=2*k+1 at hk; omega
  have hS : ¬ t≤15 := fun he => hF (canonical_omission_order33_small G hc hshape hn he)
  have hH : ¬ t≤h := fun he => hF (omission_of_high_enough G he)
  have hl := highVertices_card_ge_countSet_sub_two G
  have hR : h=t-2 ∨ h=t-1 := by change t-2≤h at hl; omega
  obtain ⟨rr,hRank,hMono⟩ := exists_always_ranked_sorted_general G (by omega) (by omega) (by omega)
  have hE : baselineResidual33 t h rr.mask := by
    by_contra he
    exact hF (baseline_ranked_score_omission33 G hc hshape hn (by omega) (by omega) hOdd hR rr
      (hNum t h rr.mask (by omega) (by omega) hOdd hR he))
  have hT : t=31 ∨ t=33 := by
    rcases hE with ⟨h29,hm⟩ | ⟨h31,_⟩ | ⟨h33,_⟩
    · have hh : h=27 ∨ h=28 := by rcases hR <;> omega
      have hm' : caps39Code (alwaysMask 29 rr.mask)=63 := by simpa only [h29] using hm
      obtain ⟨T,hT,hs⟩ := t29_order33_omission G hc hshape hn h29 rr hh hm'
        (fun i hi=>hRank i (by change i.val<t-2; omega))
        (fun i j hij hj=>hMono i j hij (by change j.val<t-2; omega))
      exact (hF ⟨T,hT,by change (t+1)/2≤T.card; omega⟩).elim
    · exact Or.inl h31
    · exact Or.inr h33
  refine ⟨hT,hR,?_,⟨rr,hE⟩,?_⟩
  · by_contra hz
    have hPos (v : V) : 0<triangleCount G v := by
      by_contra he
      exact hz (mem_image.mpr ⟨v,mem_univ _,by omega⟩)
    have hP := countSet_le_high_add_one G hPos
    change t≤h+1 at hP
    rcases hT with h31 | h33
    · obtain ⟨S,hO,hN⟩ := all_positive_high30_omission G (by omega) hPos h31 (by omega)
      exact hF ⟨S,hO,by change (t+1)/2≤S.card; omega⟩
    · obtain ⟨S,hO,hN⟩ := all_positive_high32_omission G (by omega) hPos h33 (by omega)
      exact hF ⟨S,hO,by change (t+1)/2≤S.card; omega⟩
  · intro he
    by_contra hnD
    have hD (v : V) (hv : v∈highVertices G) (h3 : (cutNbrs G v).card=3) :
        ∃ z : V,cutNbrs G z={v} := by
      by_contra h
      exact hnD ⟨v,hv,h3,h⟩
    rcases hT with h31 | h33
    · exact no_failure_even_high_low_degs_support_leaves G 15 (by omega) h31 (by omega) hD hF
    · exact no_failure_even_high_low_degs_support_leaves G 16 (by omega) h33 (by omega) hD hF

theorem exists_catalog_counterexample_le_32_or_rich_order33_of_screen (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G)
    (hNum : Baseline33Certified) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card V ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤32 ∨
        @Fintype.card X fX=33 ∧ @CanonicalShape X fX dX J ∧
        (let t := (@countSet X fX dX J).card
         let h := (@highVertices X fX J).card
         (t=31 ∨ t=33) ∧ (h=t-2 ∨ h=t-1) ∧ 0∈@countSet X fX dX J ∧
           (∃ r : @AlwaysRanked X fX dX J, baselineResidual33 t h r.mask) ∧
           (h=t-1 → ∃ v∈@highVertices X fX J,(@cutNbrs X fX J v).card=3 ∧ ¬∃ z : X,@cutNbrs X fX J z={v}))) := by
  obtain ⟨A,fA,dA,K,hA,hA33,hAV,hKC,hKF⟩ := exists_catalog_counterexample_le_33 G hc hn hfail
  obtain ⟨X,fX,dX,J,hX,hB,hXA,hJC,hJF,hJs,hJo⟩ :=
    @exists_canonical_failure_le_35 A fA dA K hKC hA ((@fails_iff_gammaTwo_gt A fA dA K).2 hKF)
  refine ⟨X,fX,dX,J,hX,hXA.trans hAV,hJC,(@fails_iff_gammaTwo_gt X fX dX J).mp hJF,?_⟩
  by_cases h32 : @Fintype.card X fX≤32
  · exact Or.inl h32
  · have h33 : @Fintype.card X fX=33 := by omega
    exact Or.inr ⟨h33,hJs,@order33_failure_narrow_of_screen X fX dX J hJC hJs hJo h33 hJF hNum⟩

#print axioms order33_failure_narrow_of_screen
#print axioms exists_catalog_counterexample_le_32_or_rich_order33_of_screen
end Wowii384b.Kernel

