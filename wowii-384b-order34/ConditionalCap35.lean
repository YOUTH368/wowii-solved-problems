import AffineMulti35

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

/-- A near center is safe once all exceptional links are marked. -/
theorem capSafe_of_blockers_marked (N : V → Finset V) (C K F : Finset V) (w c : V)
    (hw : w∈K) (hc : c∈C) (hFK : F⊆K)
    (hL : N c⊆insert w (F∪N w)) (hsmall : (N w\K).card≤1) :
    capSafe N C K c := by
  classical
  by_cases hcK : c∈K
  · refine Or.inr ⟨hc,?_⟩
    intro h
    have hsub : N c\K⊆N w\K := by
      intro v hv
      obtain ⟨hvN,hvK⟩ := mem_sdiff.mp hv
      have hn := (mem_insert.mp (hL hvN)).resolve_left (fun he => hvK (he.symm ▸ hw))
      exact mem_sdiff.mpr ⟨(mem_union.mp hn).resolve_left (fun he => hvK (hFK he)),hvK⟩
    have hcard := card_le_card hsub
    have ht := (mem_filter.mp h).2
    omega
  · exact Or.inl hcK

theorem withCapOmissions_of_one_unmarked_if_blockers_marked
    (N : V → Finset V) (L C K F : Finset V)
    (w c b : V) (hw : w∈K) (hwC : w∉C) (hc : c∈C)
    (hcN : c∈N w) (hLink : N c⊆insert w (F∪N w)) (hF : F⊆K)
    (hb : b∈N w) (hbK : b∉K) (hbc : b≠c) :
    w∈withCapOmissions N L C K := by
  classical
  by_cases h : 2≤(N w\K).card
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,h⟩))
  · exact mem_union_right _ (mem_filter.mpr ⟨hw,hwC,b,c,hb,hcN,hbc,Or.inl hbK,
      capSafe_of_blockers_marked N C K F w c hw hc hF hLink (by omega)⟩)

def conditionalCapBonus (p d f k : ℕ) : ℕ :=
  d*guardedChoose (p-(d+f+1)) k (d+f)

theorem card_one_unmarked_with_marked_blockers (P Q F : Finset V) (w : V) (k : ℕ)
    (hQP : Q⊆P) (hFP : F⊆P) (hw : w∈P) (hwQ : w∉Q) (hwF : w∉F)
    (hFQ : Disjoint F Q) :
    ((P.powersetCard k).filter (fun K => w∈K ∧ F⊆K ∧ (Q\K).card=1)).card =
      conditionalCapBonus P.card Q.card F.card k := by
  classical
  let E (y : V) := forced P (insert w (F∪Q.erase y)) {y} k
  have hEm (y : V) (hy : y∈Q) (K : Finset V) :
      K∈E y ↔ K∈P.powersetCard k ∧ w∈K ∧ F⊆K ∧ Q\K={y} := by
    have h := mem_forced_one_missing (P:=P) (K:=K) (w:=w) (k:=k) hy
    change K∈forced P (insert w (F∪Q.erase y)) {y} k ↔ _
    constructor
    · intro hk
      obtain ⟨hK,hA,hB⟩ := mem_forced.mp hk
      have hK' : K∈forced P (insert w (Q.erase y)) {y} k :=
        mem_forced.mpr ⟨hK,insert_subset (hA (mem_insert_self _ _)) (fun _ h => hA (mem_insert_of_mem (mem_union_right _ h))),hB⟩
      obtain ⟨_,hw',hY⟩ := h.mp hK'
      exact ⟨hK,hw',fun _ h => hA (mem_insert_of_mem (mem_union_left _ h)),hY⟩
    · rintro ⟨hK,hw',hFK,hY⟩
      obtain ⟨_,hW,hB⟩ := mem_forced.mp (h.mpr ⟨hK,hw',hY⟩)
      exact mem_forced.mpr ⟨hK,insert_subset hw'
        (union_subset hFK (fun _ h => hW (mem_insert_of_mem h))),hB⟩
  have hEq : (P.powersetCard k).filter (fun K => w∈K ∧ F⊆K ∧ (Q\K).card=1)=Q.biUnion E := by
    ext K
    constructor
    · intro hK
      obtain ⟨hK,hwK,hFK,hQ⟩ := mem_filter.mp hK
      obtain ⟨y,hy⟩ := card_eq_one.mp hQ
      have hyQ : y∈Q := (mem_sdiff.mp (hy.symm ▸ mem_singleton_self y)).1
      exact mem_biUnion.mpr ⟨y,hyQ,(hEm y hyQ K).mpr ⟨hK,hwK,hFK,hy⟩⟩
    · intro hK
      obtain ⟨y,hy,hK⟩ := mem_biUnion.mp hK
      obtain ⟨hK,hwK,hFK,he⟩ := (hEm y hy K).mp hK
      exact mem_filter.mpr ⟨hK,hwK,hFK,he.symm ▸ card_singleton _⟩
  have hDis : (Q : Set V).PairwiseDisjoint E := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro K hA hB
    have hA' := ((hEm a ha K).mp hA).2.2.2
    have hB' := ((hEm b hb K).mp hB).2.2.2
    exact hab (singleton_injective (hA'.symm.trans hB'))
  rw [hEq,card_biUnion hDis]
  have hOne (y : V) (hy : y∈Q) :
      (E y).card=guardedChoose (P.card-(Q.card+F.card+1)) k (Q.card+F.card) := by
    have hD : Disjoint F (Q.erase y) := hFQ.mono_right (erase_subset _ _)
    have hwA : w∉F∪Q.erase y := fun h =>
      (mem_union.mp h).elim hwF (fun h => hwQ (erase_subset _ _ h))
    have hyF : y∉F := fun h => (Finset.disjoint_left.mp hFQ) h hy
    have hyA : y∉insert w (F∪Q.erase y) := by
      have hne : y≠w := fun he => hwQ (he ▸ hy)
      simp [hne,hyF]
    have hA : insert w (F∪Q.erase y)⊆P := insert_subset hw (union_subset hFP ((erase_subset _ _).trans hQP))
    have hAB : Disjoint (insert w (F∪Q.erase y)) {y} :=
      Finset.disjoint_left.mpr (fun z h hz => hyA ((mem_singleton.mp hz) ▸ h))
    have hU : insert w (F∪Q.erase y)∪{y}=insert w (F∪Q) := by
      ext a
      by_cases ha : a=y
      · subst a
        simp [hy]
      · simp [ha]
    have hwU : w∉F∪Q := by simp [hwF,hwQ]
    change (forced P (insert w (F∪Q.erase y)) {y} k).card=_
    rw [forced_card _ _ _ _ hA hAB,hU,card_sdiff_of_subset (insert_subset hw (union_subset hFP hQP)),
      card_insert_of_notMem hwU,card_union_of_disjoint hFQ,card_insert_of_notMem hwA,
      card_union_of_disjoint hD,card_erase_of_mem hy]
    have hh := card_pos.mpr ⟨y,hy⟩
    congr 1 <;> omega
  rw [show (∑ y ∈ Q,(E y).card)=∑ _y ∈ Q,guardedChoose (P.card-(Q.card+F.card+1)) k (Q.card+F.card)
      from sum_congr rfl hOne]
  simp [conditionalCapBonus]

#print axioms capSafe_of_blockers_marked
#print axioms card_one_unmarked_with_marked_blockers
/-- The nominal two-neighbor score and conditional center rescue count
disjoint marking configurations. Every credited selection has an actual
omission witness; the blocker set can have more than one vertex. -/
theorem conditional_cap_marginal (P C L F Q : Finset V) (N : V → Finset V)
    (w c : V) (k : ℕ) (hw : w∈P) (hc : c∈C) (hPC : Disjoint P C)
    (hcN : c∈N w) (hLink : N c⊆insert w (F∪N w))
    (hFP : F⊆P) (hQP : Q⊆P) (hwQ : w∉Q) (hwF : w∉F) (hFQ : Disjoint F Q)
    (hPad : ∀ K⊆P, (Q\K).card≤((N w\C)\K).card) :
    nominalNumerator P.card Q.card k+conditionalCapBonus P.card Q.card F.card k≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
  classical
  let A := (P.powersetCard k).filter (fun K => w∈K ∧ 2≤(Q\K).card)
  let B := (P.powersetCard k).filter (fun K => w∈K ∧ F⊆K ∧ (Q\K).card=1)
  have hA : A.card=nominalNumerator P.card Q.card k := card_nominal_success P Q w k hw hQP hwQ
  have hB : B.card=conditionalCapBonus P.card Q.card F.card k :=
    card_one_unmarked_with_marked_blockers P Q F w k hQP hFP hw hwQ hwF hFQ
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro K hK hK'
    have a := (mem_filter.mp hK).2.2
    have b := (mem_filter.mp hK').2.2.2
    omega)
  rw [←hA,←hB,←card_union_of_disjoint hAB]
  apply card_le_card
  intro K hK
  have hEq : (N w\C)\K=N w\(K∪C) := by
    ext v
    simp only [mem_sdiff,mem_union,not_or]
    tauto
  have hwC : w∉C := fun h => (Finset.disjoint_left.mp hPC) hw h
  rcases mem_union.mp hK with hA | hB
  · obtain ⟨hP,hwK,hQ⟩ := mem_filter.mp hA
    have hn := hQ.trans (hPad K (mem_powersetCard.mp hP).1)
    rw [hEq] at hn
    have hO : w∈omitMarked N (K∪C) := mem_filter.mpr ⟨mem_union_left _ hwK,hn⟩
    exact mem_filter.mpr ⟨hP,augment_subset_withCapOmissions N L C (K∪C) (mem_union_left _ hO)⟩
  · obtain ⟨hP,hwK,hFK,hQ⟩ := mem_filter.mp hB
    have hn := hPad K (mem_powersetCard.mp hP).1
    rw [hQ,hEq] at hn
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(N w\(K∪C)).card from hn)
    have hb' := mem_sdiff.mp hb
    have hbc : b≠c := fun he => hb'.2 (mem_union_right _ (he.symm ▸ hc))
    exact mem_filter.mpr ⟨hP,
      withCapOmissions_of_one_unmarked_if_blockers_marked N L C (K∪C) F w c b
        (mem_union_left _ hwK) hwC hc hcN hLink (hFK.trans subset_union_left)
        hb'.1 hb'.2 hbc⟩

#print axioms conditional_cap_marginal
end Wowii384b.Marking
