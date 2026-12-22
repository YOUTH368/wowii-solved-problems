/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
open Finset SimpleGraph
namespace OddCapLocal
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

theorem rank_five_unique_nonadjacent_neighbor (G : SimpleGraph V) (v a b c : V)
    (hD : (nbrs G v).card ≤ 4) (hr : 5 ≤ rank G v)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hno : ¬ G.Adj a b) (hno' : ¬ G.Adj a c) :
    b = c := by
  have he := degree_four_rank_five_single_missing G v a b a c hD hr ha hb ha hc hab hac hno hno'
  have h : b ∈ ({a,c} : Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self b)
  exact mem_singleton.mp ((mem_insert.mp h).resolve_left hab.symm)

theorem opposite_exception_rank_five (G : SimpleGraph V) (x y r s z : V)
    (hD : (nbrs G r).card ≤ 4) (hD' : (nbrs G s).card ≤ 4)
    (hxr : G.Adj r x) (hys : G.Adj s y)
    (hrz : G.Adj r z) (hsz : G.Adj s z)
    (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z)
    (hxz' : x ≠ z) (hyz' : y ≠ z)
    (hx : 2 ≤ rank G x) (hy : 2 ≤ rank G y)
    (hx' : rank G x ≤ 4) (hy' : rank G y ≤ 4)
    (hr : 2 ≤ rank G r) (hs : 2 ≤ rank G s)
    (hxy : rank G x ≠ rank G y) (hxr' : rank G x ≠ rank G r)
    (hxs : rank G x ≠ rank G s) (hyr : rank G y ≠ rank G r)
    (hys' : rank G y ≠ rank G s) (hrs : rank G r ≠ rank G s) :
    rank G r = 5 ∨ rank G s = 5 := by
  have hb := degree_four_missing_rank G r x z hD hxr hrz hxz' hxz
  have hb' := degree_four_missing_rank G s y z hD' hys hsz hyz' hyz
  omega

theorem two_opposite_exception_unique (G : SimpleGraph V) (M N : Set V) (x y z w : V)
    (hd : Disjoint M N)
    (hxt : x ∉ M ∧ x ∉ N) (hyt : y ∉ M ∧ y ∉ N) (hxy : x ≠ y)
    (hD : ∀ v ∈ M ∪ N, (nbrs G v).card ≤ 4)
    (hA : ∀ v ∈ M, G.Adj v x) (hB : ∀ v ∈ N, G.Adj v y)
    (hRank : ∀ v ∈ M ∪ N, 2 ≤ rank G v)
    (hx : 2 ≤ rank G x) (hy : 2 ≤ rank G y)
    (hx' : rank G x ≤ 4) (hy' : rank G y ≤ 4)
    (hinj : Set.InjOn (rank G) (insert x (insert y (M ∪ N))))
    (hz : x ≠ z ∧ y ≠ z ∧ ¬G.Adj x z ∧ ¬G.Adj y z)
    (hw : x ≠ w ∧ y ≠ w ∧ ¬G.Adj x w ∧ ¬G.Adj y w)
    (hZ : ∃ r ∈ M, ∃ s ∈ N, G.Adj r z ∧ G.Adj s z)
    (hW : ∃ r ∈ M, ∃ s ∈ N, G.Adj r w ∧ G.Adj s w) :
    z = w := by
  obtain ⟨r,hr,s,hs,hrz,hsz⟩ := hZ
  obtain ⟨u,hu,v,hv,huw,hvw⟩ := hW
  have hm : ∀ r ∈ M, ∀ s ∈ N, ∀ p : V,
      (x ≠ p ∧ y ≠ p ∧ ¬G.Adj x p ∧ ¬G.Adj y p) →
      G.Adj r p → G.Adj s p → rank G r = 5 ∨ rank G s = 5 := by
    intro r hr s hs p hp hrp hsp
    have hxmem : x ∈ insert x (insert y (M ∪ N)) := Set.mem_insert x _
    have hymem : y ∈ insert x (insert y (M ∪ N)) :=
      Set.mem_insert_of_mem _ (Set.mem_insert y _)
    have hrmem : r ∈ insert x (insert y (M ∪ N)) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hr))
    have hsmem : s ∈ insert x (insert y (M ∪ N)) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hs))
    refine opposite_exception_rank_five G x y r s p (hD r (Or.inl hr)) (hD s (Or.inr hs))
      (hA r hr) (hB s hs) hrp hsp hp.2.2.1 hp.2.2.2 hp.1 hp.2.1 hx hy hx' hy'
      (hRank r (Or.inl hr)) (hRank s (Or.inr hs)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun e => hxy (hinj hxmem hymem e)
    · exact fun e => hxt.1 ((hinj hxmem hrmem e).symm ▸ hr)
    · exact fun e => hxt.2 ((hinj hxmem hsmem e).symm ▸ hs)
    · exact fun e => hyt.1 ((hinj hymem hrmem e).symm ▸ hr)
    · exact fun e => hyt.2 ((hinj hymem hsmem e).symm ▸ hs)
    · exact fun e => Set.disjoint_left.mp hd hr ((hinj hrmem hsmem e).symm ▸ hs)
  have hi : ∀ a ∈ M ∪ N, ∀ b ∈ M ∪ N, rank G a = rank G b → a = b := by
    intro a ha b hb e
    exact hinj (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hb)) e
  rcases hm r hr s hs z hz hrz hsz with h5 | h5 <;>
    rcases hm u hu v hv w hw huw hvw with h5' | h5'
  · have e := hi r (Or.inl hr) u (Or.inl hu) (h5.trans h5'.symm)
    subst u
    exact rank_five_unique_nonadjacent_neighbor G r x z w (hD r (Or.inl hr)) (by omega)
      (hA r hr) hrz huw hz.1 hw.1 hz.2.2.1 hw.2.2.1
  · have e := hi r (Or.inl hr) v (Or.inr hv) (h5.trans h5'.symm)
    exact (Set.disjoint_left.mp hd hr (e.symm ▸ hv)).elim
  · have e := hi u (Or.inl hu) s (Or.inr hs) (h5'.trans h5.symm)
    exact (Set.disjoint_left.mp hd hu (e.symm ▸ hs)).elim
  · have e := hi s (Or.inr hs) v (Or.inr hv) (h5.trans h5'.symm)
    subst v
    exact rank_five_unique_nonadjacent_neighbor G s y z w (hD s (Or.inr hs)) (by omega)
      (hB s hs) hsz hvw hz.2.1 hw.2.1 hz.2.2.2 hw.2.2.2

#print axioms degree_four_missing_rank
#print axioms two_opposite_exception_unique
#print axioms degree_four_rank_five_single_missing
#print axioms rank_five_unique_nonadjacent_neighbor
end OddCapLocal
