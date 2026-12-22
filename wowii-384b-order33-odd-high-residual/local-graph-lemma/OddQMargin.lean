/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
open Finset SimpleGraph
namespace OddQMargin
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def nbrs (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact univ.filter (G.Adj v)
omit [DecidableEq V] in
theorem mem_nbrs {G : SimpleGraph V} {v w : V} : w ∈ nbrs G v ↔ G.Adj v w := by
  classical
  simp [nbrs]
noncomputable def rank (G : SimpleGraph V) (v : V) : ℕ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  ((G.cliqueFinset 3).filter (v ∈ ·)).card
noncomputable def pairs (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  letI : DecidableRel G.Adj := Classical.decRel _
  ((G.cliqueFinset 3).filter (v ∈ ·)).image (fun T => T.erase v)
theorem pairs_card (G : SimpleGraph V) (v : V) : (pairs G v).card = rank G v := by
  classical
  unfold pairs rank
  apply card_image_of_injOn
  intro A hA B hB he
  change A.erase v = B.erase v at he
  rw [← insert_erase (mem_filter.mp hA).2, ← insert_erase (mem_filter.mp hB).2, he]
theorem pairs_sub (G : SimpleGraph V) (v : V) : pairs G v ⊆ (nbrs G v).powersetCard 2 := by
  classical
  intro S h
  obtain ⟨T,hT,rfl⟩ := mem_image.mp h
  obtain ⟨ht,hv⟩ := mem_filter.mp hT
  rw [mem_cliqueFinset_iff] at ht
  refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hv,ht.card_eq]⟩
  intro w hw
  obtain ⟨hwv,hwT⟩ := mem_erase.mp hw
  exact mem_nbrs.mpr (ht.isClique hv hwT hwv.symm)
/-- Feasible omitted vertex set in the two-domination problem. -/
def retainsTwo (G : SimpleGraph V) (O : Finset V) : Prop :=
  ∀ z ∈ O, 2 ≤ (nbrs G z \ O).card

omit [Fintype V] in
private theorem erase_sdiff_insert (N A : Finset V) (q : V) :
    N \ insert q A = (N \ A).erase q := by
  ext z
  simp only [mem_sdiff, mem_insert, mem_erase, not_or]
  tauto

theorem unmarked_outsideA_cap
    (G : SimpleGraph V) (A : Finset V) (x y q : V)
    (hA : A.card = 15) (hq : q ∉ A)
    (hxq : ¬ G.Adj x q) (hyq : ¬ G.Adj y q)
    (hx : 2 ≤ (nbrs G x \ A).card)
    (hy : 2 ≤ (nbrs G y \ A).card)
    (hMargin : ∀ z ∈ A, z ≠ x → z ≠ y → 3 ≤ (nbrs G z \ A).card)
    (hNo : ∀ O : Finset V, O.card = 16 → ¬ retainsTwo G O) :
    (nbrs G q \ A).card ≤ 1 := by
  classical
  by_contra hcap
  have hCard : (insert q A).card = 16 := by rw [card_insert_of_notMem hq,hA]
  apply hNo _ hCard
  intro z hz
  rw [erase_sdiff_insert]
  rcases mem_insert.mp hz with hqz | hzA
  · subst z
    have h : q ∉ nbrs G q \ A := by
      simp [mem_sdiff, mem_nbrs]
    rw [erase_eq_of_notMem h]
    omega
  · by_cases hzx : z = x
    · subst z
      have h : q ∉ nbrs G x \ A := by
        simp [mem_sdiff, mem_nbrs, hxq]
      rwa [erase_eq_of_notMem h]
    · by_cases hzy : z = y
      · subst z
        have h : q ∉ nbrs G y \ A := by
          simp [mem_sdiff, mem_nbrs, hyq]
        rwa [erase_eq_of_notMem h]
      · have hb := hMargin z hzA hzx hzy
        by_cases h : q ∈ nbrs G z \ A
        · rw [card_erase_of_mem h]
          omega
        · rw [erase_eq_of_notMem h]
          omega

theorem rank_two_degree_ge_three (G : SimpleGraph V) (q : V)
    (hr : 2 ≤ rank G q) : 3 ≤ (nbrs G q).card := by
  classical
  have h := card_le_card (pairs_sub G q)
  rw [pairs_card, card_powersetCard] at h
  by_contra he
  have hdeg : (nbrs G q).card ≤ 2 := by omega
  have hch := Nat.choose_le_choose 2 hdeg
  norm_num at hch
  omega

/-- A low-rank unmarked Q row either has the full outside-Q margin or is
exactly degree three with one Q-neighbor and both others in A. -/
theorem unmarked_outsideQ_profile (G : SimpleGraph V) (A Q : Finset V) (q : V)
    (hdis : Disjoint A Q) (hcap : (nbrs G q \ A).card ≤ 1)
    (hRank : 2 ≤ rank G q) :
    3 ≤ (nbrs G q \ Q).card ∨
      (nbrs G q).card = 3 ∧ (nbrs G q ∩ Q).card = 1 ∧
        (nbrs G q \ Q).card = 2 ∧ nbrs G q \ Q ⊆ A := by
  classical
  by_cases h : 3 ≤ (nbrs G q \ Q).card
  · exact Or.inl h
  · have hsub : nbrs G q ∩ Q ⊆ nbrs G q \ A := by
      intro z hz
      obtain ⟨hn,hq⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨hn, fun ha => disjoint_left.mp hdis ha hq⟩
    have hc := card_le_card hsub
    have hsum := card_sdiff_add_card_inter (nbrs G q) Q
    have hd := rank_two_degree_ge_three G q hRank
    have hN : (nbrs G q).card = 3 := by omega
    have hI : (nbrs G q ∩ Q).card = 1 := by omega
    have hO : (nbrs G q \ Q).card = 2 := by omega
    have he : nbrs G q ∩ Q = nbrs G q \ A :=
      eq_of_subset_of_card_le hsub (by omega)
    refine Or.inr ⟨hN,hI,hO,?_⟩
    intro z hz
    obtain ⟨hn,hq⟩ := mem_sdiff.mp hz
    by_contra ha
    have hz' : z ∈ nbrs G q \ A := mem_sdiff.mpr ⟨hn,ha⟩
    rw [← he] at hz'
    exact hq (mem_inter.mp hz').2

/-- A marked Q row adjacent to a vertex x that has been moved into the full
Q-side must have at least three outside-high-Q neighbors if the moved cut is
locally maximal at q.  In a true maximum cut this local maximality follows
after any balanced tie flip. -/
theorem marked_outsideQ_ge_three (G : SimpleGraph V) (Q C : Finset V) (x q : V)
    (hQC : Q ⊆ C) (hxC : x ∉ C) (hxq : G.Adj q x)
    (hRank : 2 ≤ rank G q)
    (hLocal : (nbrs G q ∩ insert x C).card ≤ (nbrs G q \ insert x C).card) :
    3 ≤ (nbrs G q \ Q).card := by
  classical
  by_contra h
  have hsub : nbrs G q \ C ⊆ nbrs G q \ Q := by
    intro z hz
    obtain ⟨hn,hc⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨hn, fun hq => hc (hQC hq)⟩
  have hle := card_le_card hsub
  have hx : x ∈ nbrs G q \ C := mem_sdiff.mpr ⟨mem_nbrs.mpr hxq,hxC⟩
  have hs : (nbrs G q \ insert x C).card = (nbrs G q \ C).card-1 := by
    rw [erase_sdiff_insert,card_erase_of_mem hx]
  have hsum := card_sdiff_add_card_inter (nbrs G q) (insert x C)
  have hd := rank_two_degree_ge_three G q hRank
  omega

#print axioms unmarked_outsideA_cap
#print axioms rank_two_degree_ge_three
#print axioms unmarked_outsideQ_profile
#print axioms marked_outsideQ_ge_three
end OddQMargin
