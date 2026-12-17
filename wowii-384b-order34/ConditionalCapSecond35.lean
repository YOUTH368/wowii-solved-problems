import ConditionalCap35

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

def conditionalCapSecondBonus (p d f k : ℕ) : ℕ :=
  guardedChoose (p-(d+f)) k (d+f)

/-- Rescue with a second, conditionally safe cap. An already supplied safe
neighbor counts as one before adding this bad-endpoint conditional role. -/
theorem conditional_cap_second_marginal (P C L F Q : Finset V) (N : V → Finset V)
    (w c a : V) (k : ℕ) (hw : w∈P) (hc : c∈C) (hPC : Disjoint P C)
    (hcN : c∈N w) (haN : a∈N w) (hac : a≠c)
    (hLink : N c⊆insert w (F∪N w))
    (hSafe : ∀ K⊆P, w∈K → (N w\(K∪C)).card≤1 → capSafe N C (K∪C) a)
    (hFP : F⊆P) (hQP : Q⊆P) (hwQ : w∉Q) (hwF : w∉F) (hFQ : Disjoint F Q)
    (hPad : ∀ K⊆P, (Q\K).card≤((((N w).erase a)\C)\K).card) :
    oneFixedNumerator P.card (Q.card+1) k+
        conditionalCapSecondBonus P.card (Q.card+1) F.card k≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
  classical
  let A := (P.powersetCard k).filter (fun K => w∈K ∧ (Q\K).Nonempty)
  let B := forced P (insert w (F∪Q)) ∅ k
  have hA : A.card=oneFixedNumerator P.card (Q.card+1) k :=
    card_nominal_one_unmarked P Q w k hw hQP hwQ
  have hB : B.card=conditionalCapSecondBonus P.card (Q.card+1) F.card k := by
    have hwU : w∉F∪Q := by simp [hwF,hwQ]
    have hSub := insert_subset hw (union_subset hFP hQP)
    change (forced P (insert w (F∪Q)) ∅ k).card=_
    rw [forced_card _ _ _ _ hSub (by simp),union_empty,card_sdiff_of_subset hSub,
      card_insert_of_notMem hwU,card_union_of_disjoint hFQ]
    unfold conditionalCapSecondBonus
    congr 1 <;> omega
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro K hK hK'
    obtain ⟨v,hv⟩ := (mem_filter.mp hK).2.2
    exact (mem_sdiff.mp hv).2
      ((mem_forced.mp hK').2.1 (mem_insert_of_mem (mem_union_right _ (mem_sdiff.mp hv).1))))
  rw [←hA,←hB,←card_union_of_disjoint hAB]
  apply card_le_card
  intro K hK
  have hwC : w∉C := fun h => (Finset.disjoint_left.mp hPC) hw h
  rcases mem_union.mp hK with hK | hK
  · obtain ⟨hP,hwK,hQ⟩ := mem_filter.mp hK
    have hKP := (mem_powersetCard.mp hP).1
    by_cases hN : 2≤(N w\(K∪C)).card
    · exact mem_filter.mpr ⟨hP,augment_subset_withCapOmissions N L C (K∪C)
        (mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hwK,hN⟩))⟩
    · have hD := (card_pos.mpr hQ).trans_le (hPad K hKP)
      obtain ⟨b,hb⟩ := card_pos.mp hD
      obtain ⟨hb',hbK⟩ := mem_sdiff.mp hb
      obtain ⟨hbN,hbC⟩ := mem_sdiff.mp hb'
      obtain ⟨hba,hbN⟩ := mem_erase.mp hbN
      have hb' : b∉K∪C := fun h => (mem_union.mp h).elim hbK hbC
      exact mem_filter.mpr ⟨hP,mem_union_right _ (mem_filter.mpr
        ⟨mem_union_left _ hwK,hwC,b,a,hbN,haN,hba,Or.inl hb',hSafe K hKP hwK (by omega)⟩)⟩
  · obtain ⟨hP,hAK,_⟩ := mem_forced.mp hK
    have hKP := (mem_powersetCard.mp hP).1
    have hwK : w∈K := hAK (mem_insert_self _ _)
    by_cases hN : 2≤(N w\(K∪C)).card
    · exact mem_filter.mpr ⟨hP,augment_subset_withCapOmissions N L C (K∪C)
        (mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hwK,hN⟩))⟩
    · have hF' : F⊆K∪C := fun _ h => mem_union_left _ (hAK (mem_insert_of_mem (mem_union_left _ h)))
      have hSafeC := capSafe_of_blockers_marked N C (K∪C) F w c
        (mem_union_left _ hwK) hc hF' hLink (by omega)
      exact mem_filter.mpr ⟨hP,mem_union_right _ (mem_filter.mpr
        ⟨mem_union_left _ hwK,hwC,a,c,haN,hcN,hac,hSafe K hKP hwK (by omega),hSafeC⟩)⟩

#print axioms conditional_cap_second_marginal
end Wowii384b.Marking
