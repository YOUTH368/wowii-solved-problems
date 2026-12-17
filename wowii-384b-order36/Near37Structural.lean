
import AlwaysCapRank

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def incidentPairImage (G : SimpleGraph V) (c : V) : Finset (Finset V) :=
  (triangleFamily G c).image (fun T => T.erase c)

theorem incidentPairImage_card (G : SimpleGraph V) (c : V) :
    (incidentPairImage G c).card = triangleCount G c := by
  classical
  rw [incidentPairImage,card_image_of_injOn,triangleFamily_card]
  intro A hA B hB he
  change A.erase c = B.erase c at he
  rw [← insert_erase (mem_triangleFamily.mp hA).2,← insert_erase (mem_triangleFamily.mp hB).2,he]

theorem incidentPairImage_sub (G : SimpleGraph V) (c : V) :
    incidentPairImage G c ⊆ (cutNbrs G c).powersetCard 2 := by
  classical
  intro S h
  obtain ⟨T,hT,rfl⟩ := mem_image.mp h
  obtain ⟨ht,hc⟩ := mem_triangleFamily.mp hT
  refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hc,ht.card_eq]⟩
  intro v hv
  obtain ⟨hvc,hvT⟩ := mem_erase.mp hv
  exact mem_cutNbrs.mpr (ht.isClique hc hvT hvc.symm)

theorem nonadj_pair_not_incidentImage (G : SimpleGraph V) (c a b : V)
    (hab : ¬ G.Adj a b) (hne : a ≠ b) : ({a,b} : Finset V) ∉ incidentPairImage G c := by
  classical
  intro h
  obtain ⟨T,hT,he⟩ := mem_image.mp h
  obtain ⟨ht,_⟩ := mem_triangleFamily.mp hT
  have ha : a ∈ T.erase c := he.symm ▸ mem_insert_self a _
  have hb : b ∈ T.erase c := he.symm ▸ mem_insert_of_mem (mem_singleton_self b)
  exact hab (ht.isClique (erase_subset _ _ ha) (erase_subset _ _ hb) hne)

theorem nearCap_unique_missing_pair (G : SimpleGraph V) (c : V)
    (hNear : (cutNbrs G c).card.choose 2 ≤ triangleCount G c+1)
    {a b x y : V} (ha : a ∈ cutNbrs G c) (hb : b ∈ cutNbrs G c)
    (hx : x ∈ cutNbrs G c) (hy : y ∈ cutNbrs G c)
    (hab : a ≠ b) (hxy : x ≠ y) (habE : ¬ G.Adj a b) (hxyE : ¬ G.Adj x y) :
    ({a,b} : Finset V) = {x,y} := by
  classical
  let P := incidentPairImage G c
  let A : Finset V := {a,b}
  let B : Finset V := {x,y}
  by_contra he
  have haP : A ∉ P := nonadj_pair_not_incidentImage G c a b habE hab
  have hbP : B ∉ P := nonadj_pair_not_incidentImage G c x y hxyE hxy
  have hbA : B ∉ insert A P := fun h => (mem_insert.mp h).elim (fun h => he h.symm) hbP
  have hA : A ∈ (cutNbrs G c).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),by simp [A,hab]⟩
  have hB : B ∈ (cutNbrs G c).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),by simp [B,hxy]⟩
  have hsub : insert B (insert A P) ⊆ (cutNbrs G c).powersetCard 2 :=
    insert_subset hB (insert_subset hA (incidentPairImage_sub G c))
  have h := card_le_card hsub
  rw [card_insert_of_notMem hbA,card_insert_of_notMem haP,card_powersetCard] at h
  change (incidentPairImage G c).card+1+1 ≤ _ at h
  rw [incidentPairImage_card] at h
  omega

theorem nearCap_bad_set (G : SimpleGraph V) (c : V)
    (hNear : (cutNbrs G c).card.choose 2 ≤ triangleCount G c+1) :
    ∃ B : Finset V, B ⊆ cutNbrs G c ∧ (B.card=0 ∨ B.card=2) ∧
      (∀ a b, a ∈ cutNbrs G c → b ∈ cutNbrs G c → a ≠ b → ¬ G.Adj a b → ({a,b} : Finset V)=B) := by
  classical
  by_cases h : ∃ a b, a∈cutNbrs G c ∧ b∈cutNbrs G c ∧ a≠b ∧ ¬G.Adj a b
  · obtain ⟨a,b,ha,hb,hab,hno⟩ := h
    exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),Or.inr (by simp [hab]),
      fun x y hx hy he hne => nearCap_unique_missing_pair G c hNear hx hy ha hb he hab hne hno⟩
  · exact ⟨∅,empty_subset _,Or.inl card_empty,
      fun a b ha hb hab hne => (h ⟨a,b,ha,hb,hab,hne⟩).elim⟩

theorem nearCap_good_link (G : SimpleGraph V) (c w : V) (B : Finset V)
    (hw : w ∈ cutNbrs G c) (hwB : w ∉ B)
    (hBad : ∀ a b, a ∈ cutNbrs G c → b ∈ cutNbrs G c → a ≠ b → ¬ G.Adj a b → ({a,b} : Finset V)=B) :
    cutNbrs G c ⊆ insert w (cutNbrs G w) := by
  classical
  intro x hx
  by_cases h : x=w
  · exact mem_insert.mpr (Or.inl h)
  · apply mem_insert.mpr
    right
    apply mem_cutNbrs.mpr
    by_contra hh
    exact hwB ((hBad w x hw hx (Ne.symm h) hh) ▸ mem_insert_self w _)

theorem nearCap_good_degree (G : SimpleGraph V) (c w : V) (B : Finset V)
    (hw : w ∈ cutNbrs G c) (hwB : w ∉ B)
    (hBad : ∀ a b, a ∈ cutNbrs G c → b ∈ cutNbrs G c → a ≠ b → ¬ G.Adj a b → ({a,b} : Finset V)=B) :
    (cutNbrs G c).card ≤ (cutNbrs G w).card := by
  classical
  have hcw : c ∈ cutNbrs G w := mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
  have hc : c ∉ (cutNbrs G c).erase w :=
    fun h => G.irrefl (mem_cutNbrs.mp (mem_erase.mp h).2)
  have hSub : insert c ((cutNbrs G c).erase w) ⊆ cutNbrs G w := by
    intro a ha
    rcases mem_insert.mp ha with rfl | hae
    · exact hcw
    · obtain ⟨hn,ha'⟩ := mem_erase.mp hae
      exact (mem_insert.mp (nearCap_good_link G c w B hw hwB hBad ha')).resolve_left hn
  have h := card_le_card hSub
  rw [card_insert_of_notMem hc,card_erase_of_mem hw] at h
  omega

theorem nearCap_bad_degree (G : SimpleGraph V) (c w : V) (B : Finset V)
    (hw : w ∈ cutNbrs G c) (hwB : w ∈ B) (hB : B ⊆ cutNbrs G c) (hBc : B.card = 2)
    (hBad : ∀ a b, a ∈ cutNbrs G c → b ∈ cutNbrs G c → a ≠ b → ¬ G.Adj a b → ({a,b} : Finset V)=B) :
    (cutNbrs G c).card-1 ≤ (cutNbrs G w).card := by
  classical
  have hcw : c ∈ cutNbrs G w := mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
  have hc : c ∉ cutNbrs G c \ B := fun h => G.irrefl (mem_cutNbrs.mp (mem_sdiff.mp h).1)
  have hs : insert c (cutNbrs G c\B) ⊆ cutNbrs G w := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact hcw
    · obtain ⟨han,haB⟩ := mem_sdiff.mp h
      have hne : w ≠ a := fun h => haB (h ▸ hwB)
      apply mem_cutNbrs.mpr
      by_contra hh
      exact haB ((hBad w a hw han hne hh) ▸ mem_insert_of_mem (mem_singleton_self a))
  have hh := card_le_card hs
  rw [card_insert_of_notMem hc,card_sdiff_of_subset hB,hBc] at hh
  omega

/-- At most one missing pair in a chosen neighbor set costs at most one
triangle at its common center. -/
theorem triangle_lower_of_near_neighbors (G : SimpleGraph V) (w : V) (S B : Finset V)
    (hS : S ⊆ cutNbrs G w)
    (hBad : ∀ a b, a∈S → b∈S → a≠b → ¬ G.Adj a b → ({a,b} : Finset V)=B) :
    S.card.choose 2-1 ≤ triangleCount G w := by
  classical
  let Q := (S.powersetCard 2).erase B
  have hle : S.card.choose 2-1 ≤ Q.card := by
    change _ ≤ ((S.powersetCard 2).erase B).card
    by_cases hb : B ∈ S.powersetCard 2
    · rw [card_erase_of_mem hb,card_powersetCard]
    · rw [erase_eq_of_notMem hb,card_powersetCard]; omega
  have hc : Q.card ≤ (triangleFamily G w).card := by
    apply card_le_card_of_injOn (insert w)
    · intro T hT
      obtain ⟨hne,hT'⟩ := mem_erase.mp hT
      obtain ⟨htS,htc⟩ := mem_powersetCard.mp hT'
      have hwT : w ∉ T := fun h => G.irrefl (mem_cutNbrs.mp (hS (htS h)))
      have hClique : G.IsClique (↑T : Set V) := by
        intro a ha b hb hab
        by_contra hno
        have he : ({a,b} : Finset V) = T := by
          apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
          rw [htc,show ({a,b} : Finset V).card = 2 by simp [hab]]
        exact hne (he.symm.trans (hBad a b (htS ha) (htS hb) hab hno))
      have hExt : G.IsClique (↑(insert w T) : Set V) := by
        intro a ha b hb hab
        change a ∈ insert w T at ha
        change b ∈ insert w T at hb
        rcases mem_insert.mp ha with haW | haT
        · subst a
          rcases mem_insert.mp hb with hbW | hbT
          · subst b
            exact (hab rfl).elim
          · exact mem_cutNbrs.mp (hS (htS hbT))
        · rcases mem_insert.mp hb with hbW | hbT
          · subst b
            exact (mem_cutNbrs.mp (hS (htS haT))).symm
          · exact hClique haT hbT hab
      exact mem_triangleFamily.mpr ⟨⟨hExt,by rw [card_insert_of_notMem hwT,htc]⟩,mem_insert_self _ _⟩
    · intro T hT U hU he
      have ht : w ∉ T := fun h => G.irrefl (mem_cutNbrs.mp (hS ((mem_powersetCard.mp (mem_erase.mp hT).2).1 h)))
      have hu : w ∉ U := fun h => G.irrefl (mem_cutNbrs.mp (hS ((mem_powersetCard.mp (mem_erase.mp hU).2).1 h)))
      calc
        T = (insert w T).erase w := (erase_insert ht).symm
        _ = (insert w U).erase w := congrArg (fun R : Finset V => R.erase w) he
        _ = U := erase_insert hu
  exact hle.trans (hc.trans_eq (triangleFamily_card G w))

#print axioms nearCap_bad_set
#print axioms nearCap_good_link
#print axioms nearCap_bad_degree
#print axioms triangle_lower_of_near_neighbors
end Wowii384b.Kernel
