import Cap61Upgrade35
import CapDefects36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cap61_forced_early_shape (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=35) (ht : (countSet G).card=35) (hh : (highVertices G).card=33)
    (r : AlwaysRanked G) (hm : caps39Code (alwaysMask 35 r.mask)=61) (hFail : Fails G)
    (hRank : ∀ i : Fin (highVertices G).card, i.val<(countSet G).card-2 →
      i.val+2≤triangleCount G (r.e i).val) :
    (∀ i : Fin (highVertices G).card, i.val=0 → (cutNbrs G (r.e i).val).card=3) ∧
    (∀ i : Fin (highVertices G).card, i.val=3 →
      (cutNbrs G (r.e i).val).card=4 ∧ (capMissingPairs G (r.e i).val).card=1) := by
  classical
  have hM : r.mask=cap61Mask := cap61_mask_of_code _ (by rwa [alwaysMask35_eq] at hm)
  have hN (i : Fin (highVertices G).card) (hi : i.val<33) :
      caps39Degree cap61Mask i.val≤(cutNbrs G (r.e i).val).card := by
    have h := r.degree i
    rwa [alwaysDegree,ht,hM,if_pos (show i.val<35-2 from hi)] at h
  have hNo (b : Bool) (i : Fin (highVertices G).card) (hi : i.val=cap61UpIndex b) :
      (cutNbrs G (r.e i).val).card<cap61Nom b i.val := by
    by_contra hn'
    have hUp (j : Fin (highVertices G).card) (hj : j.val=cap61UpIndex b) :
        cap61Nom b j.val≤(cutNbrs G (r.e j).val).card := by
      have h : j=i := Fin.ext (hj.trans hi.symm)
      subst j
      omega
    obtain ⟨T,hT,hs⟩ := order35_high33_cap61_upgrade G hshape hn ht hh r hm b hUp
    exact hFail ⟨T,hT,by simpa only [ht] using hs⟩
  constructor
  · intro i hi
    have hL := hN i (by omega)
    have hU := hNo false i hi
    rw [hi,show caps39Degree cap61Mask 0=3 by decide] at hL
    rw [hi,show cap61Nom false 0=4 by decide] at hU
    omega
  · intro i hi
    have hL := hN i (by omega)
    have hU := hNo true i hi
    rw [hi,show caps39Degree cap61Mask 3=4 by decide] at hL
    rw [hi,show cap61Nom true 3=5 by decide] at hU
    have hd : (cutNbrs G (r.e i).val).card=4 := by omega
    refine ⟨hd,?_⟩
    have hTc := hRank i (by omega)
    have hTU := triangleCount_le_choose_cutNbrs G (r.e i).val
    rw [hi] at hTc
    rw [hd,show (4:ℕ).choose 2=6 by decide] at hTU
    have hJ : (1 : Fin 6)∈alwaysIndices (countSet G).card r.mask := by rw [ht,hM]; decide
    obtain ⟨j,hj,heq⟩ := r.centerIndex 1 hJ
    have hJd := (r.cap 1 hJ).1
    have hJcl := (r.cap 1 hJ).2.1
    have hJL := clique_triangle_lower G _ (r.center 1) (mem_insert_self _ _) hJcl
    rw [card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)),hJd] at hJL
    have hCapT : triangleCount G (r.center 1)=6 := by
      have hCapU := triangleCount_le_choose_cutNbrs G (r.center 1)
      rw [hJd] at hCapU
      change 6≤triangleCount G (r.center 1) at hJL
      change triangleCount G (r.center 1)≤6 at hCapU
      omega
    have hTimg : (Finset.univ.image (triangleCount G)).card=(Finset.univ : Finset V).card := by
      rw [card_univ,hn]
      exact ht
    have hInj : Function.Injective (triangleCount G) := fun _ _ h =>
      Finset.injOn_of_card_image_eq hTimg (mem_univ _) (mem_univ _) h
    have hNe : triangleCount G (r.e i).val≠6 := by
      intro h
      have h' := hInj (h.trans hCapT.symm)
      have hf : i=j := r.e.injective (Subtype.ext (h'.trans heq))
      rw [hf,hj] at hi
      exact (by decide : caps39Rank (1:Fin 6)≠3) hi
    have hex : triangleCount G (r.e i).val=5 := by omega
    rw [capMissingPairs_card,hd,hex]
    decide

#print axioms cap61_forced_early_shape

end Wowii384b.Kernel
