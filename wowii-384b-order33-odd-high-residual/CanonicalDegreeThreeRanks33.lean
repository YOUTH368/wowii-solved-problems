import CanonicalCountOne33
import T29Profiles33

namespace Wowii384b.Marking

theorem alwaysMask_eq_of_29_le (t : ℕ) (m : Caps39) (ht : 29≤t) : alwaysMask t m=m := by
  funext j
  have h : ∀ j : Fin 6,caps39Rank j<27 := by decide +kernel
  have hj := h j
  exact if_pos (by omega)

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nonleaf_supported_degree_three_cap (G : SimpleGraph V) (hshape : CanonicalShape G)
    (v : V) (hv : v∈highVertices G) (hD : (cutNbrs G v).card=3)
    (hLeaf : ¬∃ z : V,cutNbrs G z={v}) :
    (capMissingPairs G v).card=0 ∨ (capMissingPairs G v).card=1 := by
  have ha := nonleaf_supported_degree_three_count_two_or_three G hshape v hv hD hLeaf
  rw [capMissingPairs_card,hD,show (3:ℕ).choose 2=3 by decide]
  rcases ha with h|h <;> omega

theorem nonleaf_supported_degree_three_rank (G : SimpleGraph V) (hshape : CanonicalShape G)
    (rr : AlwaysRanked G) (hh : (highVertices G).card=(countSet G).card-1)
    (hRank : ∀ i : Fin (highVertices G).card, i.val<(countSet G).card-2 →
      i.val+2≤triangleCount G (rr.e i).val)
    (v : V) (hv : v∈highVertices G) (hD : (cutNbrs G v).card=3)
    (hLeaf : ¬∃ z : V,cutNbrs G z={v}) :
    let i := rr.e.symm ⟨v,hv⟩
    i.val≤1 ∨ i.val=(countSet G).card-2 := by
  let i := rr.e.symm ⟨v,hv⟩
  change i.val≤1 ∨ i.val=(countSet G).card-2
  have he : (rr.e i).val=v := congrArg Subtype.val (rr.e.apply_symm_apply ⟨v,hv⟩)
  have hB := nonleaf_supported_degree_three_count_two_or_three G hshape v hv hD hLeaf
  by_cases hi : i.val<(countSet G).card-2
  · have h := hRank i hi
    rw [he] at h
    rcases hB <;> omega
  · have h := i.isLt
    omega

theorem nonleaf_supported_degree_three_rank_maximal_mask (G : SimpleGraph V)
    (hshape : CanonicalShape G) (rr : AlwaysRanked G) (ht : 29≤(countSet G).card)
    (hh : (highVertices G).card=(countSet G).card-1)
    (hm : caps39Code (alwaysMask (countSet G).card rr.mask)=63)
    (hRank : ∀ i : Fin (highVertices G).card, i.val<(countSet G).card-2 →
      i.val+2≤triangleCount G (rr.e i).val)
    (v : V) (hv : v∈highVertices G) (hD : (cutNbrs G v).card=3)
    (hLeaf : ¬∃ z : V,cutNbrs G z={v}) :
    let i := rr.e.symm ⟨v,hv⟩
    i.val=0 ∨ i.val=(countSet G).card-2 := by
  let i := rr.e.symm ⟨v,hv⟩
  change i.val=0 ∨ i.val=(countSet G).card-2
  have hi := nonleaf_supported_degree_three_rank G hshape rr hh hRank v hv hD hLeaf
  change i.val≤1 ∨ i.val=(countSet G).card-2 at hi
  rcases hi with h|h
  · left
    by_contra h0
    have h1 : i.val=1 := by omega
    have he : (rr.e i).val=v := congrArg Subtype.val (rr.e.apply_symm_apply ⟨v,hv⟩)
    have hd := rr.degree i
    rw [he,hD,h1,alwaysDegree,if_pos (show 1<(countSet G).card-2 by omega)] at hd
    have hMask : rr.mask=(fun _=>true) := by
      apply mask29_code63
      simpa only [alwaysMask_eq_of_29_le _ _ (by decide : 29≤29),
        alwaysMask_eq_of_29_le _ _ ht] using hm
    rw [hMask,show caps39Degree (fun _=>true) 1=4 by decide] at hd
    omega
  · exact Or.inr h

#print axioms nonleaf_supported_degree_three_rank_maximal_mask
end Wowii384b.Kernel

