import OddOneLargeOrdinaryExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem twoOrd_outside_at_least_two (G : SimpleGraph V) (A : Finset V)
    (hA : CanOmit G A) {w : V} (hw : w∈A) : 2≤(cutNbrs G w\A).card := by
  obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := hA w hw
  exact one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
    b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩,hab⟩

/-- Among three distinct internally linked support vertices, there are two
that each have an internal mate outside the selected pair. -/
theorem odd_three_linked_supports_have_eligible_pair
    (G : SimpleGraph V) (A : Finset V) (x : Fin 3→V) (hx : Function.Injective x)
    (hLink : ∀ i,(cutNbrs G (x i)∩A).Nonempty) :
    ∃ i j : Fin 3, i≠j ∧
      ((cutNbrs G (x i)∩A).erase (x j)).Nonempty ∧
      ((cutNbrs G (x j)∩A).erase (x i)).Nonempty := by
  classical
  have hN (i j : Fin 3) (hne : i≠j) (hNo : ¬G.Adj (x i) (x j)) :
      ∃ i j : Fin 3, i≠j ∧ ((cutNbrs G (x i)∩A).erase (x j)).Nonempty ∧
        ((cutNbrs G (x j)∩A).erase (x i)).Nonempty := by
    obtain ⟨wi,hwi⟩ := hLink i
    obtain ⟨wj,hwj⟩ := hLink j
    exact ⟨i,j,hne,⟨wi,mem_erase.mpr
      ⟨fun e=>hNo (e ▸ mem_cutNbrs.mp (mem_inter.mp hwi).1),hwi⟩⟩,
      ⟨wj,mem_erase.mpr ⟨fun e=>hNo (e ▸ (mem_cutNbrs.mp (mem_inter.mp hwj).1).symm),hwj⟩⟩⟩
  by_cases h01 : G.Adj (x 0) (x 1)
  · by_cases h02 : G.Adj (x 0) (x 2)
    · by_cases h12 : G.Adj (x 1) (x 2)
      · obtain ⟨w,hw⟩ := hLink 0
        obtain ⟨u,hu⟩ := hLink 1
        by_cases h2A : x 2∈A
        · exact ⟨0,1,by decide,
            ⟨x 2,mem_erase.mpr ⟨fun e=>(by decide : (2:Fin 3)≠1) (hx e),
              mem_inter.mpr ⟨mem_cutNbrs.mpr h02,h2A⟩⟩⟩,
            ⟨x 2,mem_erase.mpr ⟨fun e=>(by decide : (2:Fin 3)≠0) (hx e),
              mem_inter.mpr ⟨mem_cutNbrs.mpr h12,h2A⟩⟩⟩⟩
        · by_cases h1A : x 1∈A
          · have hw2 : w≠x 2 := fun e=>h2A (e ▸ (mem_inter.mp hw).2)
            exact ⟨0,2,by decide,⟨w,mem_erase.mpr ⟨hw2,hw⟩⟩,
              ⟨x 1,mem_erase.mpr ⟨fun e=>(by decide : (1:Fin 3)≠0) (hx e),
                mem_inter.mpr ⟨mem_cutNbrs.mpr h12.symm,h1A⟩⟩⟩⟩
          · by_cases h0A : x 0∈A
            · have hu2 : u≠x 2 := fun e=>h2A (e ▸ (mem_inter.mp hu).2)
              exact ⟨1,2,by decide,⟨u,mem_erase.mpr ⟨hu2,hu⟩⟩,
                ⟨x 0,mem_erase.mpr ⟨fun e=>(by decide : (0:Fin 3)≠1) (hx e),
                  mem_inter.mpr ⟨mem_cutNbrs.mpr h02.symm,h0A⟩⟩⟩⟩
            · exact ⟨0,1,by decide,
                ⟨w,mem_erase.mpr ⟨fun e=>h1A (e ▸ (mem_inter.mp hw).2),hw⟩⟩,
                ⟨u,mem_erase.mpr ⟨fun e=>h0A (e ▸ (mem_inter.mp hu).2),hu⟩⟩⟩
      · exact hN 1 2 (by decide) h12
    · exact hN 0 2 (by decide) h02
  · exact hN 0 1 (by decide) h01

/-- In the actual ordinary-only order-33 residual, the two ordinary fragiles
cannot have identical smaller-high-side neighbor sets. -/
theorem odd_order33_t31_h29_two_ordinary_mark_sets_differ
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ f∈oddEffectiveFragile G c q,(cutNbrs G f).card≠4)
    {a b : V} (ha : a∈oddEffectiveFragile G c q) (hb : b∈oddEffectiveFragile G c q) (hab : a≠b) :
    cutNbrs G a∩highSide G c (!q)≠cutNbrs G b∩highSide G c (!q) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let K := cutNbrs G a∩B
  intro hSame
  have hKb : K=cutNbrs G b∩B := hSame
  have hAB := highSides_disjoint G c q
  have hABH : A∪B=highVertices G := highSides_union G c q
  have hAC : A.card=15 := hA
  have hBC : B.card=14 := by
    have h := highSide_card_add G c q
    change A.card+B.card=_ at h
    omega
  have hAs : A.card+1=((countSet G).card+1)/2 := by omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hAO := highSide_omit G c hMax q
  have hBO := highSide_omit G c hMax (!q)
  have hAOut {w : V} (hw : w∈A) : w∉B := fun h=>Finset.disjoint_left.mp hAB hw h
  have hBOut {w : V} (hw : w∈B) : w∉A := fun h=>Finset.disjoint_left.mp hAB h hw
  obtain ⟨hF2,hFBE,_⟩ := odd_order33_t31_h29_ordinary_fragiles_two_large_no_small
    G hc hShape hn hh ht hF c hMax q hA hNoFour
  have hFA : oddEffectiveFragile G c q={a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · rw [hF2,card_pair hab]
  have hB3 (w : V) (hw : w∈B) : 3≤(cutNbrs G w\B).card := by
    have h2 := twoOrd_outside_at_least_two G B hBO hw
    by_contra h
    have hF' : w∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hw,by
      change (cutNbrs G w\B).card=2
      omega⟩
    simp [hFBE] at hF'
  have hA3 (w : V) (hw : w∈A) (ha' : w≠a) (hb' : w≠b) :
      3≤(cutNbrs G w\A).card := by
    have h2 := twoOrd_outside_at_least_two G A hAO hw
    by_contra h
    have hF' : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hw,by
      change (cutNbrs G w\A).card=2
      omega⟩
    have hp : w∈({a,b}:Finset V) := hFA ▸ hF'
    simp [ha',hb'] at hp
  obtain ⟨haA,haRow⟩ := mem_filter.mp ha
  obtain ⟨hbA,_⟩ := mem_filter.mp hb
  change a∈A at haA
  change b∈A at hbA
  change (cutNbrs G a\A).card=2 at haRow
  have hK2 : K.card≤2 := by
    apply (card_le_card (show K⊆cutNbrs G a\A from ?_)).trans_eq haRow
    intro w hw
    exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1,hBOut (mem_inter.mp hw).2⟩
  have haH := (highSide_mem.mp haA).1
  have hbH := (highSide_mem.mp hbA).1
  obtain ⟨_,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hD (w : V) (hw : w∈oddEffectiveFragile G c q) : (cutNbrs G w).card=3 := by
    have hlo := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hw).1).1
    have hhi := odd_fragile_degree_at_most_four G c hMax q hw
    have hne := hNoFour w hw
    omega
  have hLight (w : V) (hw : w∈oddEffectiveFragile G c q) : triangleCount G w≤3 := by
    have h := triangleCount_le_choose_cutNbrs G w
    rw [hD w hw] at h
    exact h
  have hTwo : triangleCount G a=2 ∨ triangleCount G b=2 := by
    have hca := hCount a haH
    have hcb := hCount b hbH
    have hau := hLight a ha
    have hbu := hLight b hb
    have hne : triangleCount G a≠triangleCount G b := fun h=>hab (hInj haH hbH h)
    omega
  obtain ⟨x,y,l,hl,him,hx,hy,hxA,hyB,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨_,hBudget⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c q x y l hx hy hl hxA hyB hL
  have hxH (i : Fin 3) := (highSide_mem.mp (hxA i)).1
  have hl2 (i : Fin 3) : l i∈lowTwo G := him ▸ mem_image_of_mem l (mem_univ i)
  have hxl (i : Fin 3) : G.Adj (x i) (l i) := (mem_cutNbrs.mp (by simp [hL i])).symm
  have hlA (i : Fin 3) : l i∉A := by
    intro h
    have h2 := mem_lowTwo.mp (hl2 i)
    have h3 := mem_highVertices.mp (highSide_mem.mp h).1
    omega
  have hlB (i : Fin 3) : l i∉B := by
    intro h
    have h2 := mem_lowTwo.mp (hl2 i)
    have h3 := mem_highVertices.mp (highSide_mem.mp h).1
    omega
  have hxR (i : Fin 3) : x i∉oddEffectiveFragile G c q := by
    intro h
    have hcNe : c (x i)≠c (y i) := by
      rw [(highSide_mem.mp (hxA i)).2,(highSide_mem.mp (hyB i)).2]
      cases q <;> decide
    have hp := lowTwo_support_effective_outside_at_least_three G c hMax (hl2 i) (hxH i)
      (hL i) hcNe (hxl i).symm
    rw [(highSide_mem.mp (hxA i)).2] at hp
    have h2 := (mem_filter.mp h).2
    change (cutNbrs G (x i)\A).card=2 at h2
    change 3≤(cutNbrs G (x i)\A).card at hp
    omega
  have hxa (i : Fin 3) : x i≠a := fun e=>hxR i (e ▸ ha)
  have hxb (i : Fin 3) : x i≠b := fun e=>hxR i (e ▸ hb)
  have hReg (w : V) (hw : w∈B\K) (v : V) (hv : v∈A) (had : G.Adj v w) :
      3≤(cutNbrs G v\A).card := by
    have hw' := mem_sdiff.mp hw
    apply hA3 v hv
    · intro he
      subst v
      exact hw'.2 (mem_inter.mpr ⟨mem_cutNbrs.mpr had,hw'.1⟩)
    · intro he
      subst v
      exact hw'.2 (hKb.symm ▸
        (mem_inter.mpr ⟨mem_cutNbrs.mpr had,hw'.1⟩ : w∈cutNbrs G b∩B))
  obtain ⟨hRegIso,hNoCommon⟩ := odd_split_supports_regular_small_restrictions
    G A B K hAB hAO hF hAs x y l hx hy hl hxA hyB hlA hlB hL hReg
  have hLink (i : Fin 3) : (cutNbrs G (x i)∩A).Nonempty := by
    by_contra h
    have hEmpty := not_nonempty_iff_eq_empty.mp h
    let L := cutNbrs G (x i)\highVertices G
    have hCover : cutNbrs G (x i)⊆(A∪B)∪L := by
      intro w hw
      by_cases hh : w∈highVertices G
      · exact mem_union_left _ (hABH.symm ▸ hh)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hh⟩)
    have hCap := odd_support_sparse_triangle_cap G A B K L (x i) hAB hCover
      (hBudget _ (hxH i)) (by simp [hEmpty])
      (fun w hw hwi v hv=>hRegIso i w v hw hv hwi.symm)
      (by simp [hEmpty])
    simp only [hEmpty,sum_empty,add_zero] at hCap
    have hT : (oddEdgePairs G (cutNbrs G (x i)∩K)).card≤1 :=
      (odd_edgePairs_card_le_choose G _).trans
        ((Nat.choose_le_choose 2 ((card_le_card inter_subset_right).trans hK2)).trans_eq (by decide))
    have hLow := hCount _ (hxH i)
    have h2 : triangleCount G (x i)=2 := by omega
    exact hTwo.elim (fun h=>hxa i (hInj (hxH i) haH (h2.trans h.symm)))
      (fun h=>hxb i (hInj (hxH i) hbH (h2.trans h.symm)))
  obtain ⟨i,j,hij,hMi,hMj⟩ := odd_three_linked_supports_have_eligible_pair G A x hx hLink
  have hPairEntrant (i j : Fin 3) (hm : ((cutNbrs G (x i)∩A).erase (x j)).Nonempty) :
      1<((cutNbrs G (x i)\B)\({x i,x j}:Finset V)).card := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hnj,hwM⟩ := mem_erase.mp hw
    obtain ⟨hwN,hwA⟩ := mem_inter.mp hwM
    have hwi := (mem_cutNbrs.mp hwN).ne.symm
    have hli : l i≠x i := fun e=>hlA i (e ▸ hxA i)
    have hlj : l i≠x j := fun e=>hlA i (e ▸ hxA j)
    exact one_lt_card.mpr ⟨w,mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hwN,hAOut hwA⟩,by simp [hwi,hnj]⟩,
      l i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr (hxl i),hlB i⟩,by simp [hli,hlj]⟩,
      fun e=>hlA i (e ▸ hwA)⟩
  obtain ⟨w,hwB,hw3,hwi,hwj⟩ := odd_eligible_pair_requires_original_three G B hBO hBs hF
    (hAOut (hxA i)) (hAOut (hxA j)) (fun e=>hij (hx e))
    (by
      intro w hw
      rw [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact hPairEntrant i j hMi
      · rw [Finset.pair_comm]
        exact hPairEntrant j i hMj)
    (fun w hw he=>by have h := hB3 w hw; omega)
  have hwK : w∈K := by
    by_contra he
    exact hNoCommon w (mem_sdiff.mpr ⟨hwB,he⟩) i j hij hwi hwj
  have hwA := (mem_cutNbrs.mp (mem_inter.mp hwK).1).symm
  have hwB' := (mem_cutNbrs.mp (mem_inter.mp (hKb ▸ hwK : w∈cutNbrs G b∩B)).1).symm
  have hSub : ({a,b,x i,x j}:Finset V)⊆cutNbrs G w\B := by
    intro z hz
    rw [mem_insert,mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwA,hAOut haA⟩
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwB',hAOut hbA⟩
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwi,hAOut (hxA i)⟩
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwj,hAOut (hxA j)⟩
  have hij' : x i≠x j := fun e=>hij (hx e)
  have hFour : ({a,b,x i,x j}:Finset V).card=4 := by simp [hab,(hxa i).symm,(hxa j).symm,
    (hxb i).symm,(hxb j).symm,hij']
  have hp := card_le_card hSub
  omega

#print axioms odd_three_linked_supports_have_eligible_pair
#print axioms odd_order33_t31_h29_two_ordinary_mark_sets_differ
end Wowii384b.Kernel
