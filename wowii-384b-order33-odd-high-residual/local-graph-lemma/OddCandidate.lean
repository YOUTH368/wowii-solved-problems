/- SPDX-License-Identifier: MIT -/
import Mathlib

namespace OddCandidate

open Finset SimpleGraph

/-- Four candidates, a matching relation, a triple of low-rank forbidden neighbors,
and at most two high-rank forbidden neighbors always allow a usable pair. -/
theorem exists_avoiding_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S L H : Finset V)
    (hS : 4 ≤ S.card) (hL : L.card ≤ 3) (hH : H.card ≤ 2)
    (hMatch : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 1) :
    ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ ¬ G.Adj v w ∧
      ¬ (v ∈ L ∧ w ∈ L) ∧ ¬ (v ∈ H ∧ w ∈ H) := by
  obtain ⟨v, hv, hvL⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show L.card < S.card by omega)
  let B : Finset V := if v ∈ H then H.erase v else ∅
  have hB : B.card ≤ 1 := by
    by_cases h : v ∈ H
    · simp only [B, if_pos h, Finset.card_erase_of_mem h]
      omega
    · simp [B, h]
  let F : Finset V := insert v (S.filter (G.Adj v) ∪ B)
  have hF : F.card ≤ 3 := by
    have h₁ := Finset.card_insert_le v (S.filter (G.Adj v) ∪ B)
    have h₂ := Finset.card_union_le (S.filter (G.Adj v)) B
    have h₃ := hMatch v hv
    dsimp [F]
    omega
  obtain ⟨w, hw, hwF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show F.card < S.card by omega)
  simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, not_or] at hwF
  refine ⟨v, hv, w, hw, Ne.symm hwF.1, ?_, ?_, ?_⟩
  · exact fun h => hwF.2.1 ⟨hw, h⟩
  · exact fun h => hvL h.1
  · intro h
    apply hwF.2.2
    simp [B, h.1, hwF.1, h.2]

/-- If a capped row would fail to retain two neighbors after omitting the
A-side (except for a possible retained vertex) and two Q-side candidates, its
degree is at most four, it has at most three Q-neighbors, and both candidates
are its neighbors.  The outside-A margin also handles degree-three rows. -/
theorem failed_capped_row {V : Type*} [DecidableEq V]
    (N A Q : Finset V) (w u v : V) (hdis : Disjoint A Q)
    (huv : u ≠ v)
    (hcap : (N \ Q).card ≤ 1) (hmargin : 3 ≤ (N \ A).card)
    (hfail : (N \ (A.erase w ∪ {u,v})).card ≤ 1) :
    N.card ≤ 4 ∧ (N ∩ Q).card ≤ 3 ∧ u ∈ N ∧ v ∈ N := by
  let P : Finset V := {u,v}
  let O : Finset V := A.erase w ∪ P
  have hP : P.card = 2 := by simp [P, huv]
  have hf : (N \ O).card ≤ 1 := hfail
  have hd := card_sdiff_add_card_inter N O
  have hp : (N ∩ P).card ≤ P.card := card_le_card inter_subset_right
  have hm : (N \ A).card ≤ N.card := card_le_card sdiff_subset
  have hsplit := card_sdiff_add_card_inter N Q
  have hcover : N ∩ O ⊆ (N \ Q) ∪ (N ∩ P) := by
    intro z hz
    simp only [mem_inter, O, mem_union, mem_erase] at hz
    rcases hz with ⟨hn, ha | hpair⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, fun hq =>
        (disjoint_left.mp hdis) ha.2 hq⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hn, hpair⟩)
  have hs := card_le_card hcover
  have hx := card_union_le (N \ Q) (N ∩ P)
  have hdeg : N.card ≤ 4 := by omega
  have hd3 : 3 ≤ N.card := by omega
  have hBoth : 2 ≤ (N ∩ P).card := by
    by_cases h4 : 4 ≤ N.card
    · omega
    · have hna : N ∩ A = ∅ := by
        have hca := card_sdiff_add_card_inter N A
        apply card_eq_zero.mp
        omega
      have hcover' : N ∩ O ⊆ N ∩ P := by
        intro z hz
        simp only [mem_inter, O, mem_union, mem_erase] at hz
        rcases hz with ⟨hn, ha | hpair⟩
        · have hb : z ∈ N ∩ A := mem_inter.mpr ⟨hn, ha.2⟩
          rw [hna] at hb
          exact (notMem_empty _ hb).elim
        · exact mem_inter.mpr ⟨hn, hpair⟩
      have hsub := card_le_card hcover'
      omega
  have hQ3 : (N ∩ Q).card ≤ 3 := by
    by_cases h4 : 4 ≤ N.card
    · omega
    · have hle : (N ∩ Q).card ≤ N.card := card_le_card inter_subset_left
      omega
  have heq : N ∩ P = P :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have hsub : P ⊆ N := heq ▸ inter_subset_left
  exact ⟨hdeg, hQ3, hsub (by simp [P]), hsub (by simp [P])⟩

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
theorem missing (G : SimpleGraph V) (v a b : V)
    (hab : ¬ G.Adj a b) (hne : a ≠ b) : ({a,b} : Finset V) ∉ pairs G v := by
  classical
  intro h
  obtain ⟨T,hT,he⟩ := mem_image.mp h
  have ht := mem_cliqueFinset_iff.mp (mem_filter.mp hT).1
  have ha : a ∈ T.erase v := he.symm ▸ mem_insert_self a _
  have hb : b ∈ T.erase v := he.symm ▸ mem_insert_of_mem (mem_singleton_self b)
  exact hab (ht.isClique (erase_subset _ _ ha) (erase_subset _ _ hb) hne)
theorem degree_four_missing_rank (G : SimpleGraph V) (v a b : V)
    (hD : (nbrs G v).card ≤ 4) (ha : G.Adj v a) (hb : G.Adj v b)
    (hne : a ≠ b) (hno : ¬G.Adj a b) :
    rank G v ≤ 5 := by
  classical
  have hp : ({a,b} : Finset V) ∈ (nbrs G v).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset (mem_nbrs.mpr ha) (singleton_subset_iff.mpr (mem_nbrs.mpr hb)), by simp [hne]⟩
  have hl := card_le_card (insert_subset hp (pairs_sub G v))
  rw [card_insert_of_notMem (missing G v a b hno hne), pairs_card,card_powersetCard] at hl
  have hh : (nbrs G v).card.choose 2 ≤ 6 := by
    exact (Nat.choose_le_choose 2 hD).trans (by decide)
  omega
theorem degree_four_rank_five_single_missing (G : SimpleGraph V) (v a b x y : V)
    (hD : (nbrs G v).card ≤ 4) (hr : 5 ≤ rank G v)
    (ha : G.Adj v a) (hb : G.Adj v b) (hx : G.Adj v x) (hy : G.Adj v y)
    (hab : a ≠ b) (hxy : x ≠ y) (hno : ¬ G.Adj a b) (hno' : ¬ G.Adj x y) :
    ({a,b} : Finset V) = {x,y} := by
  classical
  by_contra he
  have hp : ({a,b} : Finset V) ∈ (nbrs G v).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset (mem_nbrs.mpr ha) (singleton_subset_iff.mpr (mem_nbrs.mpr hb)), by simp [hab]⟩
  have hq : ({x,y} : Finset V) ∈ (nbrs G v).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset (mem_nbrs.mpr hx) (singleton_subset_iff.mpr (mem_nbrs.mpr hy)), by simp [hxy]⟩
  have hnp := missing G v a b hno hab
  have hnq := missing G v x y hno' hxy
  have hnq' : ({x,y} : Finset V) ∉ insert {a,b} (pairs G v) := by
    intro hh
    rcases mem_insert.mp hh with he' | hm
    · exact he he'.symm
    · exact hnq hm
  have hl := card_le_card (insert_subset hq (insert_subset hp (pairs_sub G v)))
  rw [card_insert_of_notMem hnq',card_insert_of_notMem hnp,pairs_card,card_powersetCard] at hl
  have hh : (nbrs G v).card.choose 2 ≤ 6 := (Nat.choose_le_choose 2 hD).trans (by decide)
  omega

/-- In the all-capped situation, four matching-type candidates permit a
nonadjacent pair preserving at least two neighbors for every capped row, no
matter which A-side vertex is retained.  The hypotheses include the outside-A
margin also for ordinary degree-three rows, and global distinct ranks for the
two tie vertices and capped rows. -/
theorem exists_pair_preserving_capped_rows (G : SimpleGraph V)
    (A Q S Z : Finset V) (x y : V) (hdis : Disjoint A Q)
    (hSQ : S ⊆ Q) (hS : 4 ≤ S.card)
    (hMatch : ∀ a ∈ S, ((nbrs G a) ∩ S).card ≤ 1)
    (hCap : ∀ z ∈ Z, ((nbrs G z) \ Q).card ≤ 1)
    (hMargin : ∀ z ∈ Z, 3 ≤ ((nbrs G z) \ A).card)
    (hx : 2 ≤ rank G x) (hx' : rank G x ≤ 4)
    (hy : 2 ≤ rank G y) (hy' : rank G y ≤ 4) (hxy : x ≠ y)
    (hxZ : x ∉ Z) (hyZ : y ∉ Z)
    (hRank : ∀ z ∈ Z, 2 ≤ rank G z)
    (hInj : Set.InjOn (rank G) (insert x (insert y (Z : Set V)))) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b ∧
      ∀ w z : V, z ∈ Z →
        2 ≤ ((nbrs G z) \ (A.erase w ∪ {a,b})).card := by
  classical
  let : DecidableRel G.Adj := Classical.decRel _
  have hxmem : x ∈ insert x (insert y (Z : Set V)) := Set.mem_insert _ _
  have hymem : y ∈ insert x (insert y (Z : Set V)) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hZmem : ∀ z ∈ Z, z ∈ insert x (insert y (Z : Set V)) := by
    intro z hz
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)
  have hRankxy : rank G x ≠ rank G y := fun hz => hxy (hInj hxmem hymem hz)
  have huLow : ∀ z∈Z, ∀ z'∈Z, rank G z ≤ 4 → rank G z' ≤ 4 → z = z' := by
    intro z hz z' hz' hzr hzr'
    have hzlo := hRank z hz
    have hzlo' := hRank z' hz'
    have h1 : rank G z ≠ rank G x := by
      intro he
      exact hxZ ((hInj (hZmem z hz) hxmem he) ▸ hz)
    have h2 : rank G z ≠ rank G y := by
      intro he
      exact hyZ ((hInj (hZmem z hz) hymem he) ▸ hz)
    have h3 : rank G z' ≠ rank G x := by
      intro he
      exact hxZ ((hInj (hZmem z' hz') hxmem he) ▸ hz')
    have h4 : rank G z' ≠ rank G y := by
      intro he
      exact hyZ ((hInj (hZmem z' hz') hymem he) ▸ hz')
    exact hInj (hZmem z hz) (hZmem z' hz') (by omega)
  have hChooseL : ∃ L : Finset V, L.card ≤ 3 ∧
      ∀ z ∈ Z, rank G z ≤ 4 → ((nbrs G z) ∩ Q).card ≤ 3 →
        (nbrs G z) ∩ Q ⊆ L := by
    by_cases he : ∃ z ∈ Z, rank G z ≤ 4 ∧ ((nbrs G z) ∩ Q).card ≤ 3
    · obtain ⟨z, hz, hzr, hzc⟩ := he
      refine ⟨nbrs G z ∩ Q, hzc, ?_⟩
      intro z' hz' hzr' _
      have h := huLow z hz z' hz' hzr hzr'
      subst z'
      exact Subset.rfl
    · refine ⟨∅, by simp, ?_⟩
      intro z hz hzr hzc
      exact (he ⟨z, hz, hzr, hzc⟩).elim
  obtain ⟨L,hL,hLcover⟩ := hChooseL
  have hChooseH : ∃ H : Finset V, H.card ≤ 2 ∧
      ∀ z ∈ Z, rank G z = 5 → (nbrs G z).card ≤ 4 →
        ∀ a b : V, a ≠ b → ¬ G.Adj a b → G.Adj z a → G.Adj z b →
          a ∈ H ∧ b ∈ H := by
    by_cases he : ∃ z ∈ Z, rank G z = 5 ∧ (nbrs G z).card ≤ 4 ∧
        ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b ∧ G.Adj z a ∧ G.Adj z b
    · obtain ⟨z,hz,hzr,hzd,a,b,hab,hno,hza,hzb⟩ := he
      refine ⟨{a,b}, by simp [hab], ?_⟩
      intro z' hz' hzr' _ a' b' hab' hno' hza' hzb'
      have hzz : z = z' := hInj (hZmem z hz) (hZmem z' hz') (hzr.trans hzr'.symm)
      subst z'
      have hp := degree_four_rank_five_single_missing G z a b a' b' hzd
        (by omega) hza hzb hza' hzb' hab hab' hno hno'
      rw [hp]
      simp
    · refine ⟨∅, by simp, ?_⟩
      intro z hz hr hd a b hab hno hza hzb
      exact (he ⟨z,hz,hr,hd,a,b,hab,hno,hza,hzb⟩).elim
  obtain ⟨H,hH,hHcover⟩ := hChooseH
  have hMat : ∀ a ∈ S, (S.filter (G.Adj a)).card ≤ 1 := by
    intro a ha
    have he : S.filter (G.Adj a) = nbrs G a ∩ S := by
      ext b
      simp only [mem_filter, mem_inter, mem_nbrs]
      exact and_comm
    rw [he]
    exact hMatch a ha
  obtain ⟨a,ha,b,hb,hab,hno,hnoL,hnoH⟩ := exists_avoiding_pair G S L H hS hL hH hMat
  refine ⟨a,ha,b,hb,hab,hno,?_⟩
  intro w z hz
  by_contra hFail
  have hbad := failed_capped_row (nbrs G z) A Q w a b hdis hab
    (hCap z hz) (hMargin z hz) (by omega)
  obtain ⟨hd,hq,hza,hzb⟩ := hbad
  have hza' := mem_nbrs.mp hza
  have hzb' := mem_nbrs.mp hzb
  have hr := degree_four_missing_rank G z a b hd hza' hzb' hab hno
  by_cases hlow : rank G z ≤ 4
  · apply hnoL
    have hcover := hLcover z hz hlow hq
    exact ⟨hcover (mem_inter.mpr ⟨hza,hSQ ha⟩), hcover (mem_inter.mpr ⟨hzb,hSQ hb⟩)⟩
  · exact hnoH (hHcover z hz (by omega) hd a b hab hno hza' hzb')

end OddCandidate

#print axioms OddCandidate.exists_avoiding_pair
#print axioms OddCandidate.failed_capped_row

#print axioms OddCandidate.exists_pair_preserving_capped_rows
