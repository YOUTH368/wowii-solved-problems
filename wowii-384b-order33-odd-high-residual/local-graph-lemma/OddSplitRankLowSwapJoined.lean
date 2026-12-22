/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
open Finset SimpleGraph
namespace OddSplitRank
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
theorem pair_members_adj (G : SimpleGraph V) (p : V) {U : Finset V}
    (hU : U ∈ pairs G p) {a b : V} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    G.Adj a b := by
  classical
  obtain ⟨T,hT,he⟩ := mem_image.mp hU
  have ht := mem_cliqueFinset_iff.mp (mem_filter.mp hT).1
  have ha' : a ∈ T.erase p := he.symm ▸ ha
  have hb' : b ∈ T.erase p := he.symm ▸ hb
  exact ht.isClique (erase_subset _ _ ha') (erase_subset _ _ hb') hab

/-- An actual finite graph's capped split support can have triangles only
within its marked neighbors or via its sole outside-Q low neighbor. -/
theorem capped_split_rank_le (G : SimpleGraph V) (p l : V) (Q M : Finset V)
    (hM : M.card ≤ 3) (hlp : G.Adj l p) (hl : (nbrs G l).card ≤ 2)
    (hCap : nbrs G p \ Q ⊆ {l})
    (hNoQ : ∀ q ∈ nbrs G p, q ∈ Q → q ∉ M → ∀ w ∈ Q, ¬ G.Adj q w) :
    rank G p ≤ 4 := by
  classical
  let L : Finset (Finset V) := (nbrs G l).erase p |>.image (fun w => {l,w})
  have hPairs : pairs G p ⊆ M.powersetCard 2 ∪ L := by
    intro U hU
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (pairs_sub G p hU)
    by_cases hQ : U ⊆ Q
    · apply mem_union_left
      refine mem_powersetCard.mpr ⟨?_,hcard⟩
      intro q hq
      by_contra hqM
      obtain ⟨w,hw,hwq⟩ := exists_mem_notMem_of_card_lt_card
        (show ({q} : Finset V).card < U.card by rw [hcard,card_singleton]; decide)
      have hn : q ≠ w := by
        exact fun he => hwq (by simp [he])
      exact hNoQ q (hsub hq) (hQ hq) hqM w (hQ hw) (pair_members_adj G p hU hq hw hn)
    · have he : ∃ q ∈ U, q ∉ Q := by
        exact Finset.not_subset.mp hQ
      obtain ⟨q,hq,hqQ⟩ := he
      have hql : q = l := mem_singleton.mp (hCap (mem_sdiff.mpr ⟨hsub hq,hqQ⟩))
      subst q
      obtain ⟨w,hw,hwl⟩ := exists_mem_notMem_of_card_lt_card
        (show ({l} : Finset V).card < U.card by rw [hcard,card_singleton]; decide)
      have hn : l ≠ w := fun he => hwl (by simp [he])
      have hwp : w ≠ p := by
        intro he
        have hadj := mem_nbrs.mp (hsub hw)
        subst w
        exact G.loopless.irrefl p hadj
      have hwL : w ∈ (nbrs G l).erase p :=
        mem_erase.mpr ⟨hwp, mem_nbrs.mpr (pair_members_adj G p hU hq hw hn)⟩
      have hEq : ({l,w} : Finset V) = U := by
        apply eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hw))
        simp [hcard,hn]
      apply mem_union_right
      exact mem_image.mpr ⟨w,hwL,hEq⟩
  have hL : L.card ≤ 1 := by
    have hI : L.card ≤ ((nbrs G l).erase p).card := card_image_le
    rw [card_erase_of_mem (mem_nbrs.mpr hlp)] at hI
    omega
  have hPow : (M.powersetCard 2).card ≤ 3 := by
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 2 hM).trans (by decide)
  have h := card_le_card hPairs
  rw [pairs_card] at h
  have hu := card_union_le (M.powersetCard 2) L
  omega

#print axioms capped_split_rank_le
#print axioms pair_members_adj
/-- In this local omission formulation, a feasible omitted set is one whose
vertices each have at least two neighbors outside it. -/
def retainsTwo (G : SimpleGraph V) (O : Finset V) : Prop :=
  ∀ z ∈ O, 2 ≤ (nbrs G z \ O).card

/-- The low-swap test excludes any Q neighbor of an unmarked Q row q that
sees split support p.  The outside-A cap for q and non-tie A margins are
explicit; no global conjecture reduction is asserted. -/
theorem low_swap_no_Q_adj (G : SimpleGraph V) (A Q : Finset V)
    (x y p l q₀ q w : V) (hA : A.card = 15) (hDis : Disjoint A Q)
    (hp : p ∈ A) (hlA : l ∉ A) (hlQ : l ∉ Q)
    (hq₀ : q₀ ∈ Q) (hq : q ∈ Q) (hw : w ∈ Q)
    (hLow : nbrs G l = {p,q₀})
    (hTieX : 2 ≤ (nbrs G x \ A).card) (hTieY : 2 ≤ (nbrs G y \ A).card)
    (hXq : ¬ G.Adj x q) (hYq : ¬ G.Adj y q)
    (hMargin : ∀ z ∈ A, z ≠ x → z ≠ y → 3 ≤ (nbrs G z \ A).card)
    (hCap : (nbrs G q \ A).card ≤ 1)
    (hqp : G.Adj q p)
    (hNo : ∀ O : Finset V, O.card=16 → ¬ retainsTwo G O) :
    ¬ G.Adj q w := by
  classical
  intro hqw
  have hqA : q ∉ A := fun ha => disjoint_left.mp hDis ha hq
  have hq₀A : q₀ ∉ A := fun ha => disjoint_left.mp hDis ha hq₀
  have hwA : w ∉ A := fun ha => disjoint_left.mp hDis ha hw
  have hqNeL : q ≠ l := fun he => hlQ (he ▸ hq)
  have hq₀NeL : q₀ ≠ l := fun he => hlQ (he ▸ hq₀)
  have hwNeL : w ≠ l := fun he => hlQ (he ▸ hw)
  have hqNew : q ≠ w := by
    intro he
    subst w
    exact G.loopless.irrefl q hqw
  have hpq : p ≠ q := fun he => hqA (he ▸ hp)
  have hpq₀ : p ≠ q₀ := fun he => hq₀A (he ▸ hp)
  have hpl : p ≠ l := fun he => hlA (he ▸ hp)
  have hlw : l ≠ w := hwNeL.symm
  have hqNeq₀ : q ≠ q₀ := by
    intro he
    subst q₀
    have hqL : q ∈ nbrs G l := by rw [hLow]; simp
    have hLq : G.Adj q l := G.adj_symm (mem_nbrs.mp hqL)
    have hsub : ({l,w} : Finset V) ⊆ nbrs G q \ A :=
      insert_subset (mem_sdiff.mpr ⟨mem_nbrs.mpr hLq,hlA⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_nbrs.mpr hqw,hwA⟩))
    have hc := card_le_card hsub
    simp [hlw] at hc
    omega
  let O : Finset V := insert l (insert q (A.erase p))
  have hO : O.card = 16 := by
    dsimp [O]
    rw [card_insert_of_notMem (by simp [hqNeL.symm,hlA]),
      card_insert_of_notMem (by simp [hqA]), card_erase_of_mem hp,hA]
  have hpO : p ∉ O := by simp [O,hpq,hpl]
  have hwO : w ∉ O := by simp [O,hwNeL,hqNew.symm,hwA]
  have hq₀O : q₀ ∉ O := by simp [O,hq₀NeL,hqNeq₀.symm,hq₀A]
  apply hNo O hO
  intro z hz
  rcases mem_insert.mp hz with he | hz'
  · subst z
    have hsub : ({p,q₀} : Finset V) ⊆ nbrs G l \ O := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
      · exact mem_sdiff.mpr ⟨by rw [hLow]; simp, hpO⟩
      · exact mem_sdiff.mpr ⟨by rw [hLow]; simp, hq₀O⟩
    have hc := card_le_card hsub
    simpa [hpq₀] using hc
  · rcases mem_insert.mp hz' with he | hzA
    · subst z
      have hsub : ({p,w} : Finset V) ⊆ nbrs G q \ O :=
        insert_subset (mem_sdiff.mpr ⟨mem_nbrs.mpr hqp,hpO⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_nbrs.mpr hqw,hwO⟩))
      have hpw : p ≠ w := fun he => hwA (he ▸ hp)
      have hc := card_le_card hsub
      simpa [hpw] using hc
    · obtain ⟨hzp,hzAmem⟩ := mem_erase.mp hzA
      have hzl : ¬ G.Adj z l := by
        intro hadj
        have hzL := mem_nbrs.mpr (G.adj_symm hadj)
        rw [hLow] at hzL
        rcases mem_insert.mp hzL with he | he
        · exact hzp he
        · exact hq₀A ((mem_singleton.mp he) ▸ hzAmem)
      have hsub : (nbrs G z \ A).erase q ⊆ nbrs G z \ O := by
        intro v hv
        obtain ⟨hvq,hv'⟩ := mem_erase.mp hv
        obtain ⟨hn,hvA⟩ := mem_sdiff.mp hv'
        refine mem_sdiff.mpr ⟨hn,?_⟩
        intro hvO
        rcases mem_insert.mp hvO with he | he
        · exact hzl (he ▸ mem_nbrs.mp hn)
        · rcases mem_insert.mp he with he' | he'
          · exact hvq he'
          · exact hvA (mem_erase.mp he').2
      have hc := card_le_card hsub
      by_cases hzx : z=x
      · subst z
        have hqnot : q ∉ nbrs G x \ A := by simp [mem_sdiff,mem_nbrs,hXq]
        rw [erase_eq_of_notMem hqnot] at hc
        omega
      · by_cases hzy : z=y
        · subst z
          have hqnot : q ∉ nbrs G y \ A := by simp [mem_sdiff,mem_nbrs,hYq]
          rw [erase_eq_of_notMem hqnot] at hc
          omega
        · have hm := hMargin z hzAmem hzx hzy
          by_cases h : q ∈ nbrs G z \ A
          · rw [card_erase_of_mem h] at hc
            omega
          · rw [erase_eq_of_notMem h] at hc
            omega

#print axioms low_swap_no_Q_adj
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

/-- Combined local omission-to-rank consequence. In addition to the
ordinary A margins and ties missing unmarked Q rows, the support has
only its supplied low neighbor outside Q.  No global conjecture
normal form is assumed or proved here. -/
theorem capped_split_rank_le_of_no_omission
    (G : SimpleGraph V) (A Q M : Finset V) (x y p l q₀ : V)
    (hA : A.card = 15) (hDis : Disjoint A Q)
    (hp : p ∈ A) (hlA : l ∉ A) (hlQ : l ∉ Q) (hq₀ : q₀ ∈ Q)
    (hLow : nbrs G l = {p,q₀})
    (hTieX : 2 ≤ (nbrs G x \ A).card) (hTieY : 2 ≤ (nbrs G y \ A).card)
    (hX : ∀ q ∈ Q, q ∉ M → ¬ G.Adj x q)
    (hY : ∀ q ∈ Q, q ∉ M → ¬ G.Adj y q)
    (hMargin : ∀ z ∈ A, z ≠ x → z ≠ y → 3 ≤ (nbrs G z \ A).card)
    (hM : M.card ≤ 3) (hCap : nbrs G p \ Q ⊆ {l})
    (hNo : ∀ O : Finset V, O.card=16 → ¬ retainsTwo G O) :
    rank G p ≤ 4 := by
  classical
  have hlp : G.Adj l p := mem_nbrs.mp (by rw [hLow]; simp)
  have hl : (nbrs G l).card ≤ 2 := by
    rw [hLow]
    exact card_le_two
  apply capped_split_rank_le G p l Q M hM hlp hl hCap
  intro q hqp hq hqM w hw
  have hqA : q ∉ A := fun ha => disjoint_left.mp hDis ha hq
  have hqcap := unmarked_outsideA_cap G A x y q hA hqA
    (hX q hq hqM) (hY q hq hqM) hTieX hTieY hMargin hNo
  exact low_swap_no_Q_adj G A Q x y p l q₀ q w hA hDis hp hlA hlQ hq₀ hq hw
    hLow hTieX hTieY (hX q hq hqM) (hY q hq hqM) hMargin hqcap
    (G.adj_symm (mem_nbrs.mp hqp)) hNo

#print axioms capped_split_rank_le_of_no_omission
#print axioms unmarked_outsideA_cap
end OddSplitRank
