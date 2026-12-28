/- SPDX-License-Identifier: MIT -/
import ThreeSupportCounts
import CompositeReserveCompletion

namespace ThreeSupportPeel
open Finset CompositeReserveCompletion CompositePairingAssembly

def cls (s : ℕ → Finset ℕ) (X T : Finset ℕ) : Finset ℕ :=
  X.filter (fun a => s a=T)

theorem cls_subset (s : ℕ → Finset ℕ) (X T : Finset ℕ) :
    cls s X T ⊆ X := filter_subset _ _

theorem cls_disjoint (s : ℕ → Finset ℕ) (X T V : Finset ℕ) (h : T≠V) :
    Disjoint (cls s X T) (cls s X V) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact h ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem cls_sdiff (s : ℕ → Finset ℕ) (X Y T : Finset ℕ) :
    cls s (X\Y) T = cls s X T \ Y := by
  ext a
  simp only [cls,mem_filter,mem_sdiff]
  tauto

/-- Pair off the largest possible part of two disjoint-support classes.
All other support-type multiplicities stay unchanged. -/
theorem peel_complement (s : ℕ → Finset ℕ) (X T V : Finset ℕ)
    (hne : T≠V) (hd : Disjoint T V) :
    ∃ Y ⊆ X, Pairing s Y ∧
      Y.card=2*min (cls s X T).card (cls s X V).card ∧
      (∀ W, (cls s (X\Y) W).card =
        (cls s X W).card - (if W=T ∨ W=V then min (cls s X T).card (cls s X V).card else 0)) := by
  classical
  let r := min (cls s X T).card (cls s X V).card
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq (Nat.min_le_left (cls s X T).card (cls s X V).card)
  obtain ⟨B,hB,hBc⟩ := exists_subset_card_eq (Nat.min_le_right (cls s X T).card (cls s X V).card)
  change A.card=r at hAc
  change B.card=r at hBc
  have hAB : Disjoint A B := (cls_disjoint s X T V hne).mono hA hB
  let e : A≃B := Finset.equivOfCardEq (hAc.trans hBc.symm)
  refine ⟨A∪B,union_subset (hA.trans (cls_subset s X T)) (hB.trans (cls_subset s X V)),?_,?_,?_⟩
  · refine ⟨A,B,rfl,hAB,e,?_⟩
    intro a
    rw [(mem_filter.mp (hA a.property)).2,(mem_filter.mp (hB (e a).property)).2]
    exact hd
  · rw [card_union_of_disjoint hAB,hAc,hBc]
    omega
  · intro W
    rw [cls_sdiff]
    by_cases hWT : W=T
    · subst W
      simp only [true_or,if_true]
      have hBd : Disjoint (cls s X T) B := (cls_disjoint s X T V hne).mono_right hB
      have hh : cls s X T \ (A∪B) = cls s X T \ A := by
        ext a
        simp only [mem_sdiff,mem_union,not_or]
        exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hB => disjoint_left.mp hBd h.1 hB⟩⟩
      rw [hh,card_sdiff_of_subset hA,hAc]
    · by_cases hWV : W=V
      · subst W
        simp only [or_true,if_true]
        have hAd : Disjoint (cls s X V) A := (cls_disjoint s X V T hne.symm).mono_right hA
        have hh : cls s X V \ (A∪B) = cls s X V \ B := by
          ext a
          simp only [mem_sdiff,mem_union,not_or]
          exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun hA => disjoint_left.mp hAd h.1 hA,h.2⟩⟩
        rw [hh,card_sdiff_of_subset hB,hBc]
      · simp only [hWT,hWV,false_or,if_false,Nat.sub_zero]
        have hAd : Disjoint (cls s X W) A := (cls_disjoint s X W T hWT).mono_right hA
        have hBd : Disjoint (cls s X W) B := (cls_disjoint s X W V hWV).mono_right hB
        congr 1
        ext a
        simp only [mem_sdiff,mem_union,not_or]
        exact ⟨And.left,fun ha => ⟨ha,fun hA => disjoint_left.mp hAd ha hA,fun hB => disjoint_left.mp hBd ha hB⟩⟩

theorem prepend_pairing (s : ℕ → Finset ℕ) (X Y : Finset ℕ) (hY : Y ⊆ X)
    (hp : Pairing s Y) (eps : ℕ) (hg : Grouping s (X\Y) eps) :
    Grouping s X eps := by
  obtain ⟨R,hR,hRc,hRu,hpair⟩ := hg
  have hRY : Disjoint Y ((X\Y)\R) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2 ha
  have hc : Y∪((X\Y)\R)=X\R := by
    ext a
    simp only [mem_union,mem_sdiff]
    have hxy : a∈Y → a∈X := fun ha => hY ha
    have hrx : a∈R → a∈X ∧ a∉Y := fun ha => mem_sdiff.mp (hR ha)
    tauto
  refine ⟨R,hR.trans sdiff_subset,hRc,hRu,?_⟩
  rw [←hc]
  exact pairing_union s Y ((X\Y)\R) hRY hp hpair

#print axioms peel_complement
#print axioms prepend_pairing
end ThreeSupportPeel
