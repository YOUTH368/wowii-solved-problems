
import Anchor41

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

noncomputable def alwaysOmit (N : V → Finset V) (L C K : Finset V) : Finset V :=
  withCapOmissions N L C (K∪C)

theorem omitMarked_subset_alwaysOmit (N : V → Finset V) (L C K : Finset V)
    (hD : Disjoint K C)
    (hlink : ∀ w c, c ∈ C → c ∈ N w → N c ⊆ insert w (N w)) :
    omitMarked N K ⊆ alwaysOmit N L C K := by
  classical
  intro w hw
  obtain ⟨hwK,hcard⟩ := mem_filter.mp hw
  have hwMark : w ∈ K∪C := mem_union_left _ hwK
  by_cases hc : 2 ≤ (N w \ (K∪C)).card
  · exact augment_subset_withCapOmissions N L C (K∪C) (mem_union_left _ (mem_filter.mpr ⟨hwMark,hc⟩))
  · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card_iff_nontrivial.mp (show 1 < (N w \ K).card from hcard)
    have hwC : w ∉ C := fun h => (Finset.disjoint_left.mp hD) hwK h
    have hSafe {v : V} (hv : v ∈ N w \ K) : capSafe N C (K∪C) v := by
      obtain ⟨hvN,hvK⟩ := mem_sdiff.mp hv
      by_cases hvC : v ∈ C
      · exact capSafe_of_link N C (K∪C) w v hwMark hvC (hlink w v hvC hvN) (by omega)
      · exact Or.inl (fun h => (mem_union.mp h).elim hvK hvC)
    exact mem_union_right _ (mem_filter.mpr
      ⟨hwMark,hwC,a,b,(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,hab,hSafe ha,hSafe hb⟩)

theorem augmentOmit_subset_alwaysOmit (N : V → Finset V) (L C K : Finset V)
    (hD : Disjoint K C)
    (hlink : ∀ w c, c ∈ C → c ∈ N w → N c ⊆ insert w (N w))
    (hL : ∀ v ∈ L, Disjoint (N v) C) :
    augmentOmit N L K ⊆ alwaysOmit N L C K := by
  classical
  intro v hv
  rcases mem_union.mp hv with hn | hl
  · exact omitMarked_subset_alwaysOmit N L C K hD hlink hn
  · obtain ⟨hvL,hN,hD2⟩ := mem_filter.mp hl
    have hh : v ∈ omitLow N L (K∪C) :=
      mem_filter.mpr ⟨hvL,Finset.disjoint_union_right.mpr ⟨hN,hL v hvL⟩,hD2⟩
    exact augment_subset_withCapOmissions N L C (K∪C) (mem_union_right _ hh)

def alwaysCenterNumerator (p d k : ℕ) : ℕ :=
  p.choose k - guardedChoose (p-d) k d - d*guardedChoose (p-d) k (d-1)

noncomputable def chosenPoolSuccess (P N : Finset V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact (P.powersetCard k).filter (fun K => 2 ≤ (N\K).card)

theorem mem_forced_unique_missing {P N K : Finset V} {y : V} {k : ℕ}
    (hy : y ∈ N) :
    K ∈ forced P (N.erase y) {y} k ↔ K ∈ P.powersetCard k ∧ N \ K = {y} := by
  classical
  constructor
  · rintro hf
    obtain ⟨hP,hA,hD⟩ := mem_forced.mp hf
    refine ⟨hP,?_⟩
    ext v
    simp only [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hv,hvK⟩
      by_contra he
      exact hvK (hA (mem_erase.mpr ⟨he,hv⟩))
    · rintro rfl
      exact ⟨hy,fun hK => (Finset.disjoint_left.mp hD) hK (mem_singleton_self _)⟩
  · rintro ⟨hP,he⟩
    have hyK : y ∉ K := (mem_sdiff.mp (he.symm ▸ mem_singleton_self y)).2
    refine mem_forced.mpr ⟨hP,?_,Finset.disjoint_left.mpr ?_⟩
    · intro v hv
      obtain ⟨hvY,hvN⟩ := mem_erase.mp hv
      by_contra h
      exact hvY (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨hvN,h⟩))
    · intro v hvK hv
      exact hyK (mem_singleton.mp hv ▸ hvK)

theorem alwaysCenterNumerator_card (P N : Finset V) (k : ℕ) (hN : N ⊆ P) :
    (chosenPoolSuccess P N k).card = alwaysCenterNumerator P.card N.card k := by
  classical
  let M := P.powersetCard k
  let Z := forced P N ∅ k
  let E := fun y => forced P (N.erase y) {y} k
  let O := N.biUnion E
  let A := chosenPoolSuccess P N k
  have memZ {K : Finset V} : K ∈ Z ↔ K ∈ M ∧ N \ K = ∅ := by
    simp [Z,M,mem_forced,sdiff_eq_empty_iff_subset]
  have memO {K : Finset V} : K ∈ O ↔ K ∈ M ∧ (N \ K).card = 1 := by
    constructor
    · intro hh
      obtain ⟨y,hy,hKy⟩ := mem_biUnion.mp hh
      obtain ⟨hP,he⟩ := (mem_forced_unique_missing hy).mp hKy
      exact ⟨hP,by simp [he]⟩
    · rintro ⟨hP,hcard⟩
      obtain ⟨y,hy⟩ := card_eq_one.mp hcard
      have hyMem : y ∈ N \ K := hy.symm ▸ mem_singleton_self y
      have hy' : y ∈ N := (mem_sdiff.mp hyMem).1
      exact mem_biUnion.mpr ⟨y,hy',(mem_forced_unique_missing hy').2 ⟨hP,hy⟩⟩
  have memA {K : Finset V} : K ∈ A ↔ K ∈ M ∧ 2 ≤ (N \ K).card := mem_filter
  have hu : M = (Z∪O)∪A := by
    ext K
    simp only [mem_union,memZ,memO,memA,← card_eq_zero]
    constructor
    · intro hP
      rcases Nat.eq_zero_or_pos (N \ K).card with h | h
      · exact Or.inl (Or.inl ⟨hP,h⟩)
      · by_cases hh : (N \ K).card = 1
        · exact Or.inl (Or.inr ⟨hP,hh⟩)
        · exact Or.inr ⟨hP,by omega⟩
    · rintro ((⟨hP,_⟩ | ⟨hP,_⟩) | ⟨hP,_⟩) <;> exact hP
  have dZO : Disjoint Z O := by
    apply Finset.disjoint_left.mpr
    intro K hZ hO
    have hz := (memZ.mp hZ).2
    have ho := (memO.mp hO).2
    simp [hz] at ho
  have dA : Disjoint (Z∪O) A := by
    apply Finset.disjoint_left.mpr
    intro K hz ha
    have hge := (memA.mp ha).2
    rcases mem_union.mp hz with hz | ho
    · simp [(memZ.mp hz).2] at hge
    · have h := (memO.mp ho).2
      omega
  have hZcard : Z.card = guardedChoose (P.card-N.card) k N.card := by
    rw [show Z = forced P N ∅ k from rfl,forced_card _ _ _ _ hN (by simp)]
    rw [union_empty,card_sdiff_of_subset hN]
  have hOcard : O.card = N.card * guardedChoose (P.card-N.card) k (N.card-1) := by
    have hp : (N : Set V).PairwiseDisjoint E := by
      intro y hy x hx hne
      apply Finset.disjoint_left.mpr
      intro K hyK hxK
      exact hne (Finset.singleton_injective (((mem_forced_unique_missing hy).1 hyK).2.symm.trans
        ((mem_forced_unique_missing hx).1 hxK).2))
    change (N.biUnion E).card = _
    rw [card_biUnion hp]
    calc
      _ = ∑ y ∈ N, guardedChoose (P.card-N.card) k (N.card-1) := by
        apply sum_congr rfl
        intro y hy
        have hA := (erase_subset y N).trans hN
        have hd : Disjoint (N.erase y) {y} := by simp
        have he : N.erase y ∪ {y} = N := by
          rw [union_singleton,insert_erase hy]
        change (forced P (N.erase y) {y} k).card = _
        rw [forced_card _ _ _ _ hA hd,he,card_sdiff_of_subset hN,card_erase_of_mem hy]
      _ = _ := by simp
  have hsum : M.card = Z.card + O.card + A.card := by
    rw [hu,card_union_of_disjoint dA,card_union_of_disjoint dZO]
  change A.card = _
  rw [show M.card = P.card.choose k from card_powersetCard k P,hZcard,hOcard] at hsum
  unfold alwaysCenterNumerator
  omega

theorem alwaysCenter_lower (P L C : Finset V) (N : V → Finset V) (v : V) (k : ℕ)
    (hv : v ∈ C) (hN : N v ⊆ P) (hD : Disjoint P C) :
    alwaysCenterNumerator P.card (N v).card k ≤
      ((P.powersetCard k).filter (fun K => v ∈ alwaysOmit N L C K)).card := by
  classical
  rw [← alwaysCenterNumerator_card P (N v) k hN]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨hp,hh⟩ := mem_filter.mp hK
  have he : N v \ (K∪C) = N v \ K := by
    ext a
    simp only [mem_sdiff,mem_union,not_or]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun ha =>
      (Finset.disjoint_left.mp hD) (hN h.1) ha⟩⟩
  exact mem_filter.mpr ⟨hp,augment_subset_withCapOmissions N L C (K∪C)
    (mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ hv,he.symm ▸ hh⟩))⟩

#print axioms omitMarked_subset_alwaysOmit
#print axioms alwaysCenterNumerator_card
#print axioms alwaysCenter_lower
end Wowii384b.Marking
