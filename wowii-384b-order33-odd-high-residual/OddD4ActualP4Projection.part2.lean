absence of degree-three highs, and the omit-row witnesses are all derived. -/
theorem odd_p4_canonical_five_max_cuts_impossible
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (hShape : CanonicalShape G) (hn : Fintype.card V=33) (ht : (countSet G).card=31)
    (hHc : (highVertices G).card=29)
    (hP : P.card=13) (hQ : Q.card=12) (hPQ : Disjoint P Q)
    (hPM : Disjoint P (Finset.univ.map m)) (hQM : Disjoint Q (Finset.univ.map m))
    (hNbrM : ∀ i, cutNbrs G (m i) ∩ Finset.univ.map m = (oddP4MobileNbrs i).map m)
    (hNbrAll : ∀ i, cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hDegree : ∀ i, (cutNbrs G (m i)).card=4)
    (hH : highVertices G = (P∪Q)∪Finset.univ.map m)
    (hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1)
    (hP1 : OddP4MaxCutWitness G m (Q∪({0,2,3} : Finset (Fin 4)).map m) {0,2})
    (hP2 : OddP4MaxCutWitness G m (Q∪({0,1,3} : Finset (Fin 4)).map m) {1,3})
    (hQ01 : OddP4MaxCutWitness G m (P∪({0,1} : Finset (Fin 4)).map m) {0})
    (hQ12 : OddP4MaxCutWitness G m (P∪({1,2} : Finset (Fin 4)).map m) {1,2})
    (hQ23 : OddP4MaxCutWitness G m (P∪({2,3} : Finset (Fin 4)).map m) {3})
    (hF : Fails G) : False := by
  classical
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hn3 := odd_p4_graph_no_degree_three_high G m hNbrM hDegree hInj hMin
  have hTheCard (S : Finset V) (T : Finset (Fin 4))
      (h : Disjoint S (Finset.univ.map m)) :
      (S∪T.map m).card=S.card+T.card := by
    rw [card_union_of_disjoint (h.mono_right (map_subset_map.mpr (subset_univ _))),card_map]
  have hp1 := odd_p4_cut_witness_from_max_cut G m _ _ ht
    (by rw [hTheCard _ _ hQM,hQ]; decide) hn3 hP1
  have hp2 := odd_p4_cut_witness_from_max_cut G m _ _ ht
    (by rw [hTheCard _ _ hQM,hQ]; decide) hn3 hP2
  have hq01 := odd_p4_cut_witness_from_max_cut G m _ _ ht
    (by rw [hTheCard _ _ hPM,hP]; decide) hn3 hQ01
  have hq12 := odd_p4_cut_witness_from_max_cut G m _ _ ht
    (by rw [hTheCard _ _ hPM,hP]; decide) hn3 hQ12
  have hq23 := odd_p4_cut_witness_from_max_cut G m _ _ ht
    (by rw [hTheCard _ _ hPM,hP]; decide) hn3 hQ23
  have hCounts1 (i : Fin 4) (hi : i∈({0,2} : Finset (Fin 4))) :
      (cutNbrs G (m i)∩P).card + (oddP4MobileNbrs i ∩ {1}).card = 2 :=
    odd_p4_fixed_side_nbr_count_from_tie G m P Q {0,2,3} {1} {0,2}
      (by decide) (by decide) hPQ hPM hQM hP1 hi (hNbrAll i) (hNbrM i)
  have hCounts2 (i : Fin 4) (hi : i∈({1,3} : Finset (Fin 4))) :
      (cutNbrs G (m i)∩P).card + (oddP4MobileNbrs i ∩ {2}).card = 2 :=
    odd_p4_fixed_side_nbr_count_from_tie G m P Q {0,1,3} {2} {1,3}
      (by decide) (by decide) hPQ hPM hQM hP2 hi (hNbrAll i) (hNbrM i)
  have hNbrP (i : Fin 4) : (cutNbrs G (m i)∩P).card = if i=0 ∨ i=3 then 2 else 1 := by
    fin_cases i
    · have h := hCounts1 0 (by decide)
      have he : (oddP4MobileNbrs 0 ∩ {1}).card = 0 := by decide
      rw [he,Nat.add_zero] at h
      exact h
    · have h := hCounts2 1 (by decide)
      have he : (oddP4MobileNbrs 1 ∩ {2}).card = 1 := by decide
      rw [he] at h
      simpa using (show (cutNbrs G (m 1)∩P).card=1 by omega)
    · have h := hCounts1 2 (by decide)
      have he : (oddP4MobileNbrs 2 ∩ {1}).card = 1 := by decide
      rw [he] at h
      simpa using (show (cutNbrs G (m 2)∩P).card=1 by omega)
    · have h := hCounts2 3 (by decide)
      have he : (oddP4MobileNbrs 3 ∩ {2}).card = 0 := by decide
      rw [he,Nat.add_zero] at h
      exact h
  have hNbrQ (i : Fin 4) : (cutNbrs G (m i)∩Q).card=1 := by
    let N := cutNbrs G (m i)
    let M := Finset.univ.map m
    have hEq : N∩((P∪Q)∪M)=N := inter_eq_left.mpr (hNbrAll i)
    rw [inter_union_distrib_left, inter_union_distrib_left] at hEq
    have hd₁ : Disjoint (N∩P) (N∩Q) := hPQ.mono inter_subset_right inter_subset_right
    have hd₂ : Disjoint ((N∩P)∪(N∩Q)) (N∩M) := disjoint_union_left.mpr
      ⟨hPM.mono inter_subset_right inter_subset_right,hQM.mono inter_subset_right inter_subset_right⟩
    have he := congrArg Finset.card hEq
    rw [card_union_of_disjoint hd₂,card_union_of_disjoint hd₁] at he
    change (cutNbrs G (m i)∩P).card+(cutNbrs G (m i)∩Q).card+
      (cutNbrs G (m i)∩Finset.univ.map m).card=(cutNbrs G (m i)).card at he
    rw [hDegree i,hNbrM i,card_map,hNbrP i] at he
    rcases odd_p4_mobile_nbrs_role i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> omega
  exact odd_p4_projected_five_cut_impossible G m P Q hP hQ hPQ hPM hQM hNbrM
    hNbrP hNbrQ hNbrAll hDegree hH hHc hInj hMin hBudget hp1 hp2 hq01 hq12 hq23 hF

private theorem odd_p4_two_ties_adj_from_max_cut
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (A : Finset V) (T : Finset (Fin 4))
    (ht : (countSet G).card=31) (hh : (highVertices G).card=29)
    (hA : A.card=15) (hF : Fails G)
    (hMaxProj : OddP4MaxCutWitness G m A T)
    {i j : Fin 4} (hi : i∈T) (hj : j∈T) (hij : i≠j) :
    G.Adj (m i) (m j) := by
  obtain ⟨c,q,hMax,hSide,hT⟩ := hMaxProj
  have hSum := congrArg Finset.card (highSides_union G c q)
  rw [card_union_of_disjoint (highSides_disjoint G c q),hSide,hA,hh] at hSum
  have hSmall : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2 := by
    rw [ht]
    omega
  have hCli := (odd_large_degree_four_fragiles_clique_and_cap G c hMax q hSmall hF).1
  apply hCli
  · change m i ∈ (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
    rw [hT]
    exact mem_map.mpr ⟨i,hi,rfl⟩
  · change m j ∈ (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
    rw [hT]
    exact mem_map.mpr ⟨j,hj,rfl⟩
  · exact fun he => hij (m.injective he)

private theorem odd_p4_singleton_outside_card
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (A : Finset (Fin 4)) (b : Fin 4)
    (hAB : Disjoint A {b}) (hABu : A∪{b}=Finset.univ)
    (hPQ : Disjoint P Q) (hPM : Disjoint P (Finset.univ.map m))
    (hQM : Disjoint Q (Finset.univ.map m))
    {i : Fin 4} (hAll : cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (ha : G.Adj (m i) (m b)) :
    (cutNbrs G (m i)\(Q∪A.map m)).card = (cutNbrs G (m i)∩P).card + 1 := by
  have hAm : A.map m ⊆ Finset.univ.map m := map_subset_map.mpr (subset_univ _)
  have hBm : m b ∈ Finset.univ.map m := mem_map.mpr ⟨b,mem_univ _,rfl⟩
  have hbA : m b ∉ A.map m := by
    intro hb
    obtain ⟨j,hj,he⟩ := mem_map.mp hb
    exact Finset.disjoint_left.mp hAB (m.injective he ▸ hj) (mem_singleton_self _)
  have hN : cutNbrs G (m i)\(Q∪A.map m) = insert (m b) (cutNbrs G (m i)∩P) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_inter,mem_insert]
    constructor
    · rintro ⟨hN,hx⟩
      rcases mem_union.mp (hAll hN) with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact Or.inr ⟨hN,hp⟩
        · exact (hx (Or.inl hq)).elim
      · obtain ⟨j,_,rfl⟩ := mem_map.mp hm
        have hj : j∈A∪{b} := hABu.symm ▸ mem_univ _
        rcases mem_union.mp hj with hj|hj
        · exact (hx (Or.inr (mem_map.mpr ⟨j,hj,rfl⟩))).elim
        · exact Or.inl (congrArg m (mem_singleton.mp hj))
    · rintro (rfl|⟨hn,hp⟩)
      · exact ⟨mem_cutNbrs.mpr ha,fun he => he.elim
          (fun hq=>Finset.disjoint_left.mp hQM hq hBm) hbA⟩
      · exact ⟨hn,fun he => he.elim (Finset.disjoint_left.mp hPQ hp)
          (fun ht => Finset.disjoint_left.mp hPM hp (hAm ht))⟩
  rw [hN,card_insert_of_notMem (fun h=>Finset.disjoint_left.mp hPM (mem_inter.mp h).2 hBm)]

private theorem odd_p4_transfer_singleton_tie
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (A A' T T' : Finset (Fin 4)) (b b' i : Fin 4)
    (hAB : Disjoint A {b}) (hABu : A∪{b}=Finset.univ)
    (hAB' : Disjoint A' {b'}) (hABu' : A'∪{b'}=Finset.univ)
    (hPQ : Disjoint P Q) (hPM : Disjoint P (Finset.univ.map m))
    (hQM : Disjoint Q (Finset.univ.map m))
    (hProj : OddP4MaxCutWitness G m (Q∪A.map m) T)
    (hProj' : OddP4MaxCutWitness G m (Q∪A'.map m) T')
    (hi : i∈T) (hiA' : i∈A')
    (hAll : cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hDegree : (cutNbrs G (m i)).card=4)
    (hb : G.Adj (m i) (m b)) (hb' : G.Adj (m i) (m b')) :
    i∈T' := by
  obtain ⟨c,q,_,hSide,hT⟩ := hProj
  obtain ⟨c',q',_,hSide',hT'⟩ := hProj'
  have hTie : m i ∈ ((oddEffectiveFragile G c q).filter
      (fun v => (cutNbrs G v).card=4)) := hT.symm ▸ mem_map.mpr ⟨i,hi,rfl⟩
  have href := (mem_filter.mp (mem_filter.mp hTie).1).2
  rw [hSide] at href
  have hO := odd_p4_singleton_outside_card G m P Q A b hAB hABu hPQ hPM hQM hAll hb
  have hO' := odd_p4_singleton_outside_card G m P Q A' b' hAB' hABu' hPQ hPM hQM hAll hb'
  have he : ((cutNbrs G (m i))\highSide G c' q').card=2 := by
    rw [hSide',hO',←hO,href]
  have hs : m i∈highSide G c' q' := hSide'.symm ▸ mem_union_right _
    (mem_map.mpr ⟨i,hiA',rfl⟩)
  have hTie' : m i ∈ ((oddEffectiveFragile G c' q').filter
      (fun v => (cutNbrs G v).card=4)) := mem_filter.mpr ⟨mem_filter.mpr ⟨hs,he⟩,hDegree⟩
  rw [hT'] at hTie'
  obtain ⟨j,hj,hij⟩ := mem_map.mp hTie'
  exact m.injective hij ▸ hj

/-- In the five projected maximum cuts, the mobile adjacencies 02,21,13
are forced and the chords 01 and 23 are impossible. Only chord 03 remains. -/
theorem odd_p4_mobile_edges_from_five_projected_max_cuts
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (ht : (countSet G).card=31) (hh : (highVertices G).card=29)
    (hP : P.card=13) (hQ : Q.card=12) (hPQ : Disjoint P Q)
    (hPM : Disjoint P (Finset.univ.map m)) (hQM : Disjoint Q (Finset.univ.map m))
    (hNbrAll : ∀ i, cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hDegree : ∀ i, (cutNbrs G (m i)).card=4) (hF : Fails G)
    (hP1 : OddP4MaxCutWitness G m (Q∪({0,2,3} : Finset (Fin 4)).map m) {0,2})
    (hP2 : OddP4MaxCutWitness G m (Q∪({0,1,3} : Finset (Fin 4)).map m) {1,3})
    (hQ12 : OddP4MaxCutWitness G m (P∪({1,2} : Finset (Fin 4)).map m) {1,2}) :
    G.Adj (m 0) (m 2) ∧ G.Adj (m 1) (m 2) ∧ G.Adj (m 1) (m 3) ∧
      ¬G.Adj (m 0) (m 1) ∧ ¬G.Adj (m 2) (m 3) := by
  have hTheCard (S : Finset V) (T : Finset (Fin 4))
      (h : Disjoint S (Finset.univ.map m)) :
      (S∪T.map m).card=S.card+T.card := by
    rw [card_union_of_disjoint (h.mono_right (map_subset_map.mpr (subset_univ _))),card_map]
  have h02 : G.Adj (m 0) (m 2) :=
    odd_p4_two_ties_adj_from_max_cut G m _ _ ht hh (by rw [hTheCard _ _ hQM,hQ]; decide)
      hF hP1 (by decide) (by decide) (by decide)
  have h13 : G.Adj (m 1) (m 3) :=
    odd_p4_two_ties_adj_from_max_cut G m _ _ ht hh (by rw [hTheCard _ _ hQM,hQ]; decide)
      hF hP2 (by decide) (by decide) (by decide)
  have h12 : G.Adj (m 1) (m 2) :=
    odd_p4_two_ties_adj_from_max_cut G m _ _ ht hh (by rw [hTheCard _ _ hPM,hP]; decide)
      hF hQ12 (by decide) (by decide) (by decide)
  refine ⟨h02,h12,h13,?_,?_⟩
  · intro h01
    exact (by decide : (0 : Fin 4) ∉ ({1,3} : Finset (Fin 4)))
      (odd_p4_transfer_singleton_tie G m P Q {0,2,3} {0,1,3} {0,2} {1,3} 1 2 0
        (by decide) (by decide) (by decide) (by decide) hPQ hPM hQM hP1 hP2
        (by decide) (by decide) (hNbrAll 0) (hDegree 0) h01 h02)
  · intro h23
    exact (by decide : (3 : Fin 4) ∉ ({0,2} : Finset (Fin 4)))
      (odd_p4_transfer_singleton_tie G m P Q {0,1,3} {0,2,3} {1,3} {0,2} 2 1 3
        (by decide) (by decide) (by decide) (by decide) hPQ hPM hQM hP2 hP1
        (by decide) (by decide) (hNbrAll 3) (hDegree 3) h23.symm h13.symm)

end Wowii384b.Kernel

#print axioms Wowii384b.Kernel.odd_p4_fixed_p_exception_cap

#print axioms Wowii384b.Kernel.odd_p4_degree_four_adj_triangle_ne_le_five

#print axioms Wowii384b.Kernel.odd_p4_projected_profile_cap_impossible

#print axioms Wowii384b.Kernel.odd_p4_projected_five_cut_impossible

#print axioms Wowii384b.Kernel.odd_p4_graph_no_degree_three_high

#print axioms Wowii384b.Kernel.odd_p4_canonical_five_max_cuts_impossible

#print axioms Wowii384b.Kernel.odd_p4_mobile_edges_from_five_projected_max_cuts

/- SPDX-License-Identifier: MIT -/

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def adjacentNbrPairs (G : SimpleGraph V) (x : V) : Finset (Finset V) := by
  classical
  exact ((cutNbrs G x).powersetCard 2).filter (fun s => G.IsClique (s : Set V))

theorem mem_adjacentNbrPairs {G : SimpleGraph V} {x : V} {s : Finset V} :
    s ∈ adjacentNbrPairs G x ↔ s ⊆ cutNbrs G x ∧ s.card = 2 ∧ G.IsClique (s : Set V) := by
  classical
  simp [adjacentNbrPairs, and_assoc]

theorem adjacentNbrPairs_card (G : SimpleGraph V) (x : V) :
    (adjacentNbrPairs G x).card = triangleCount G x := by
  classical
  rw [← triangleFamily_card]
  apply card_bij (fun s _ => insert x s)
  · intro s hs
    obtain ⟨hsub, hc, hcl⟩ := mem_adjacentNbrPairs.mp hs
    have hx : x ∉ s := fun h => G.loopless.irrefl x (mem_cutNbrs.mp (hsub h))
    apply mem_triangleFamily.mpr
    refine ⟨⟨?_, by rw [card_insert_of_notMem hx, hc]⟩, mem_insert_self _ _⟩
    intro a ha b hb hab
    have ha' : a = x ∨ a ∈ s := mem_insert.mp ha
    have hb' : b = x ∨ b ∈ s := mem_insert.mp hb
    rcases ha' with rfl | ha'
    · rcases hb' with rfl | hb'
      · exact (hab rfl).elim
      · exact mem_cutNbrs.mp (hsub hb')
    · rcases hb' with rfl | hb'
      · exact (mem_cutNbrs.mp (hsub ha')).symm
      · exact hcl ha' hb' hab
  · intro s hs t ht e
    have hxS : x ∉ s := fun h => G.loopless.irrefl x
      (mem_cutNbrs.mp ((mem_adjacentNbrPairs.mp hs).1 h))
    have hxT : x ∉ t := fun h => G.loopless.irrefl x
      (mem_cutNbrs.mp ((mem_adjacentNbrPairs.mp ht).1 h))
    simpa [erase_insert hxS, erase_insert hxT] using congrArg (fun a : Finset V => a.erase x) e
  · intro s hs
    obtain ⟨hc,hx⟩ := mem_triangleFamily.mp hs
    refine ⟨s.erase x, mem_adjacentNbrPairs.mpr ⟨?_, ?_, ?_⟩, insert_erase hx⟩
    · intro y hy
      obtain ⟨hne,hy'⟩ := mem_erase.mp hy
      exact mem_cutNbrs.mpr (hc.isClique hx hy' hne.symm)
    · rw [card_erase_of_mem hx, hc.card_eq]
    · intro a ha b hb hab
      exact hc.isClique (mem_erase.mp ha).2 (mem_erase.mp hb).2 hab

private theorem adjacentNbrPairs_sub_erase (G : SimpleGraph V) {x a b : V}
    (_ha : G.Adj x a) (_hb : G.Adj x b) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    adjacentNbrPairs G x ⊆ ((cutNbrs G x).powersetCard 2).erase {a,b} := by
  classical
  intro t ht
  obtain ⟨hsub,hc,hcl⟩ := mem_adjacentNbrPairs.mp ht
  refine mem_erase.mpr ⟨?_, mem_powersetCard.mpr ⟨hsub,hc⟩⟩
  intro e
  subst t
  exact hn (hcl (by simp) (by simp) hab)

theorem triangleCount_le_five_of_degree_four_nonedge (G : SimpleGraph V) {x a b : V}
    (hd : (cutNbrs G x).card = 4) (ha : G.Adj x a) (hb : G.Adj x b)
    (hab : a ≠ b) (hn : ¬ G.Adj a b) : triangleCount G x ≤ 5 := by
  classical
  have hm : ({a,b} : Finset V) ∈ (cutNbrs G x).powersetCard 2 := by
    apply mem_powersetCard.mpr
    exact ⟨insert_subset (mem_cutNbrs.mpr ha) (singleton_subset_iff.mpr (mem_cutNbrs.mpr hb)), card_pair hab⟩
  have hc := card_le_card (adjacentNbrPairs_sub_erase G ha hb hab hn)
  rw [adjacentNbrPairs_card, card_erase_of_mem hm, card_powersetCard, hd] at hc
  exact hc

theorem adjacent_of_degree_four_single_nonedge_saturated (G : SimpleGraph V)
    {x a b u v : V} (hd : (cutNbrs G x).card = 4) (hτ : triangleCount G x = 5)
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (hu : G.Adj x u) (hv : G.Adj x v) (huv : u ≠ v)
    (hpair : ({u,v} : Finset V) ≠ {a,b}) : G.Adj u v := by
  classical
  have hm : ({a,b} : Finset V) ∈ (cutNbrs G x).powersetCard 2 := by
    apply mem_powersetCard.mpr
    exact ⟨insert_subset (mem_cutNbrs.mpr ha) (singleton_subset_iff.mpr (mem_cutNbrs.mpr hb)), card_pair hab⟩
  have hs : ((cutNbrs G x).powersetCard 2).erase {a,b} = adjacentNbrPairs G x := by
    symm
    apply eq_of_subset_of_card_le (adjacentNbrPairs_sub_erase G ha hb hab hn)
    rw [adjacentNbrPairs_card, hτ, card_erase_of_mem hm, card_powersetCard, hd]
    decide
  have hq : ({u,v} : Finset V) ∈ adjacentNbrPairs G x := by
    rw [← hs]
    exact mem_erase.mpr ⟨hpair, mem_powersetCard.mpr ⟨insert_subset (mem_cutNbrs.mpr hu)
      (singleton_subset_iff.mpr (mem_cutNbrs.mpr hv)), card_pair huv⟩⟩
  exact (mem_adjacentNbrPairs.mp hq).2.2 (by simp) (by simp) huv


theorem triangleCount_eq_of_equal_cutNbrs (G : SimpleGraph V) {l r : V}
    (h : cutNbrs G l = cutNbrs G r) : triangleCount G l = triangleCount G r := by
  rw [← adjacentNbrPairs_card, ← adjacentNbrPairs_card]
  classical
  simp [adjacentNbrPairs, h]

/-- A saturated degree-four vertex in an induced mobile four-cycle forces equal
triangle counts at the cycle's two distinct common neighbors. -/
theorem triangleCount_cycle4_saturation_twins (G : SimpleGraph V) {x y l r : V}
    (hxy : x ≠ y) (hlr : l ≠ r) (hnxy : ¬ G.Adj x y) (hnlr : ¬ G.Adj l r)
    (hxl : G.Adj x l) (hxr : G.Adj x r) (hyl : G.Adj y l) (hyr : G.Adj y r)
    (hx4 : (cutNbrs G x).card = 4) (hl4 : (cutNbrs G l).card = 4)
    (hr4 : (cutNbrs G r).card = 4) (ht : triangleCount G x = 5) :
    triangleCount G l = triangleCount G r := by
  classical
  let L : Finset V := {l,r}
  have hL : L ⊆ cutNbrs G x :=
    insert_subset (mem_cutNbrs.mpr hxl) (singleton_subset_iff.mpr (mem_cutNbrs.mpr hxr))
  let F := cutNbrs G x \ L
  have hF : F.card = 2 := by
    rw [card_sdiff_of_subset hL, hx4]
    simp [L, card_pair hlr]
  have hadd (z w : V) (hz : z ∈ L) (hw : w ∈ F) : G.Adj z w := by
    have hpair : ({z,w} : Finset V) ≠ {l,r} := by
      intro he
      have hmem : w ∈ L := by
        change w ∈ ({l,r} : Finset V)
        rw [← he]
        simp
      exact (mem_sdiff.mp hw).2 hmem
    exact adjacent_of_degree_four_single_nonedge_saturated G hx4 ht hxl hxr hlr hnlr
      (mem_cutNbrs.mp (hL hz)) (mem_cutNbrs.mp (mem_sdiff.mp hw).1)
      (fun e => (mem_sdiff.mp hw).2 (e ▸ hz)) hpair
  have hxF : x ∉ F := fun h => G.loopless.irrefl x (mem_cutNbrs.mp (mem_sdiff.mp h).1)
  have hyF : y ∉ F := fun h => hnxy (mem_cutNbrs.mp (mem_sdiff.mp h).1)
  have hsCard : (insert x (insert y F)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hxy,hxF]),card_insert_of_notMem hyF,hF]
  have hsL : insert x (insert y F) ⊆ cutNbrs G l := by
    apply insert_subset (mem_cutNbrs.mpr hxl.symm)
    apply insert_subset (mem_cutNbrs.mpr hyl.symm)
    intro w hw
    exact mem_cutNbrs.mpr (hadd l w (by simp [L]) hw)
  have hsR : insert x (insert y F) ⊆ cutNbrs G r := by
    apply insert_subset (mem_cutNbrs.mpr hxr.symm)
    apply insert_subset (mem_cutNbrs.mpr hyr.symm)
    intro w hw
    exact mem_cutNbrs.mpr (hadd r w (by simp [L]) hw)
  have heL := eq_of_subset_of_card_le hsL (by rw [hl4, hsCard])
  have heR := eq_of_subset_of_card_le hsR (by rw [hr4, hsCard])
  exact triangleCount_eq_of_equal_cutNbrs G (heL.symm.trans heR)

/-- Exclude an actual induced four-cycle of degree-four mobile sites when their
triangle counts are injective and at least two. The hypotheses are local to the
four sites; all triangle counts are those of the whole graph. -/
theorem no_mobile_degree_four_cycle (G : SimpleGraph V) (M : Finset V)
    (hM : M.card = 4)
    (hd : ∀ x ∈ M, (cutNbrs G x).card = 4)
    (hlo : ∀ x ∈ M, 2 ≤ triangleCount G x)
    (hi : Set.InjOn (triangleCount G) M)
    (hcycle : ∀ x ∈ M, ∃ y ∈ M, ∃ l ∈ M, ∃ r ∈ M,
      x ≠ y ∧ l ≠ r ∧ ¬ G.Adj x y ∧ ¬ G.Adj l r ∧
      G.Adj x l ∧ G.Adj x r ∧ G.Adj y l ∧ G.Adj y r) : False := by
  classical
  have hup (x : V) (hx : x ∈ M) : triangleCount G x ≤ 5 := by
    obtain ⟨y,_,l,_,r,_,_,hlr,_,hnlr,hxl,hxr,_,_⟩ := hcycle x hx
    exact triangleCount_le_five_of_degree_four_nonedge G (hd x hx) hxl hxr hlr hnlr
  have hsat : ∃ x ∈ M, triangleCount G x = 5 := by
    by_contra! hn
    have hSub : M.image (triangleCount G) ⊆ Icc 2 4 := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨hlo x hx, by have h := hup x hx; have e := hn x hx; omega⟩
    have hc := card_le_card hSub
    rw [card_image_of_injOn hi,hM,show (Icc 2 4 : Finset ℕ).card = 3 by decide] at hc
    omega
  obtain ⟨x,hx,hxτ⟩ := hsat
  obtain ⟨y,_,l,hl,r,hr,hxy,hlr,hnxy,hnlr,hxl,hxr,hyl,hyr⟩ := hcycle x hx
  exact hlr (hi hl hr (triangleCount_cycle4_saturation_twins G hxy hlr hnxy hnlr
    hxl hxr hyl hyr (hd x hx) (hd l hl) (hd r hr) hxτ))

/-- Actual n=33,t=31,h=29 canonical graphs cannot have an induced C4 of
four degree-four highs. No maximum-cut or counterexample hypothesis is needed
beyond canonical shape and the three cardinalities. -/
theorem no_degree_four_cycle_in_canonical_33_31_29 (G : SimpleGraph V)
    (hShape : CanonicalShape G) (hn : Fintype.card V = 33)
    (ht : (countSet G).card = 31) (hh : (highVertices G).card = 29)
    (M : Finset V) (hM : M.card = 4)
    (hd : ∀ x ∈ M, (cutNbrs G x).card = 4)
    (hcycle : ∀ x ∈ M, ∃ y ∈ M, ∃ l ∈ M, ∃ r ∈ M,
      x ≠ y ∧ l ≠ r ∧ ¬ G.Adj x y ∧ ¬ G.Adj l r ∧
      G.Adj x l ∧ G.Adj x r ∧ G.Adj y l ∧ G.Adj y r) : False := by
  classical
  obtain ⟨_, hlow, hinj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hsub : M ⊆ highVertices G := by
    intro x hx
    unfold highVertices
    simp [hd x hx]
  exact no_mobile_degree_four_cycle G M hM hd (fun x hx => hlow x (hsub hx))
    (hinj.mono (fun _ hx => hsub hx)) hcycle

#print axioms no_degree_four_cycle_in_canonical_33_31_29
#print axioms triangleCount_cycle4_saturation_twins
#print axioms no_mobile_degree_four_cycle
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A canonical graph cannot realize the indicated large-side and D4 tie
projections in five genuine maximum cuts. This exact obstruction does not
assume any of the mobile adjacency edges; they are inferred or excluded. -/
theorem odd_p4_canonical_max_cut_projections_impossible
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (hShape : CanonicalShape G) (hn : Fintype.card V=33) (ht : (countSet G).card=31)
    (hHc : (highVertices G).card=29)
    (hP : P.card=13) (hQ : Q.card=12) (hPQ : Disjoint P Q)
    (hPM : Disjoint P (Finset.univ.map m)) (hQM : Disjoint Q (Finset.univ.map m))
    (hNbrAll : ∀ i, cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hDegree : ∀ i, (cutNbrs G (m i)).card=4)
    (hH : highVertices G = (P∪Q)∪Finset.univ.map m)
    (hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1)
    (hP1 : OddP4MaxCutWitness G m (Q∪({0,2,3} : Finset (Fin 4)).map m) {0,2})
    (hP2 : OddP4MaxCutWitness G m (Q∪({0,1,3} : Finset (Fin 4)).map m) {1,3})
    (hQ01 : OddP4MaxCutWitness G m (P∪({0,1} : Finset (Fin 4)).map m) {0})
    (hQ12 : OddP4MaxCutWitness G m (P∪({1,2} : Finset (Fin 4)).map m) {1,2})
    (hQ23 : OddP4MaxCutWitness G m (P∪({2,3} : Finset (Fin 4)).map m) {3})
    (hF : Fails G) : False := by
  classical
  obtain ⟨h02,h12,h13,h01,h23⟩ := odd_p4_mobile_edges_from_five_projected_max_cuts
    G m P Q ht hHc hP hQ hPQ hPM hQM hNbrAll hDegree hF hP1 hP2 hQ12
  have h02' := h02.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h01' : ¬G.Adj (m 1) (m 0) := fun h=>h01 h.symm
  have h23' : ¬G.Adj (m 3) (m 2) := fun h=>h23 h.symm
  by_cases h03 : G.Adj (m 0) (m 3)
  · have hmM (i : Fin 4) : m i ∈ Finset.univ.map m := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have hneq {i j : Fin 4} (h : i≠j) : m i≠m j := fun he=>h (m.injective he)
    apply no_degree_four_cycle_in_canonical_33_31_29 G hShape hn ht hHc (Finset.univ.map m)
      (by rw [card_map]; decide)
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact hDegree i
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      fin_cases i
      · exact ⟨m 1,hmM 1,m 2,hmM 2,m 3,hmM 3,hneq (by decide),hneq (by decide),
          h01,h23,h02,h03,h12,h13⟩
      · exact ⟨m 0,hmM 0,m 2,hmM 2,m 3,hmM 3,hneq (by decide),hneq (by decide),
          h01',h23,h12,h13,h02,h03⟩
      · exact ⟨m 3,hmM 3,m 0,hmM 0,m 1,hmM 1,hneq (by decide),hneq (by decide),
          h23,h01,h02',h12',h03.symm,h13'⟩
      · exact ⟨m 2,hmM 2,m 0,hmM 0,m 1,hmM 1,hneq (by decide),hneq (by decide),
          h23',h01,h03.symm,h13',h02',h12'⟩
  · have h03' : ¬G.Adj (m 3) (m 0) := fun h=>h03 h.symm
    have hNbrM (i : Fin 4) :
        cutNbrs G (m i)∩Finset.univ.map m=(oddP4MobileNbrs i).map m := by
      ext v
      by_cases hv : v∈Finset.univ.map m
      · obtain ⟨j,_,rfl⟩ := mem_map.mp hv
        have hm : m j ∈ (oddP4MobileNbrs i).map m ↔ j∈oddP4MobileNbrs i := by
          constructor
          · intro he
            obtain ⟨k,hk,hkj⟩ := mem_map.mp he
            exact m.injective hkj ▸ hk
          · exact fun hj => mem_map.mpr ⟨j,hj,rfl⟩
        rw [hm,mem_inter,mem_cutNbrs]
        simp only [mem_map.mpr ⟨j,mem_univ _,rfl⟩,and_true]
        fin_cases i <;> fin_cases j <;>
          simp [oddP4MobileNbrs] <;> assumption
      · have hSub : (oddP4MobileNbrs i).map m ⊆ Finset.univ.map m :=
          map_subset_map.mpr (subset_univ _)
        exact ⟨fun h => (hv (mem_inter.mp h).2).elim,fun h=>(hv (hSub h)).elim⟩
    exact odd_p4_canonical_five_max_cuts_impossible G m P Q hShape hn ht hHc hP hQ hPQ
      hPM hQM hNbrM hNbrAll hDegree hH hBudget hP1 hP2 hQ01 hQ12 hQ23 hF

#print axioms odd_p4_canonical_max_cut_projections_impossible
end Wowii384b.Kernel
