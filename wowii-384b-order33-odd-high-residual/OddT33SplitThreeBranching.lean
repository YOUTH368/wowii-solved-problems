import OddT33BothClean

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33_nonadjacent_addition_requires_blocker
    (G : SimpleGraph V) (B : Finset V) (hF : Fails G)
    (hSize : B.card + 2 = ((countSet G).card + 1) / 2)
    (hCleanB : ∀ v ∈ B, 3 ≤ ((cutNbrs G v) \ B).card)
    {x u : V} (hx : x ∉ B) (hu : u ∉ B) (hxu : x ≠ u)
    (hX : 2 ≤ ((cutNbrs G x) \ (B ∪ {x,u})).card)
    (hU : 2 ≤ ((cutNbrs G u) \ (B ∪ {x,u})).card) :
    ∃ b ∈ B, ((cutNbrs G b) \ B).card = 3 ∧ G.Adj b x ∧ G.Adj b u := by
  let R : Finset V := {x,u}
  by_contra hNo
  have hD : Disjoint B R := disjoint_left.mpr (by
    intro v hvB hvR
    simp only [R, mem_insert, mem_singleton] at hvR
    rcases hvR with rfl | rfl
    · exact hx hvB
    · exact hu hvB)
  have hRc : R.card = 2 := card_pair hxu
  apply hF
  refine ⟨B∪R, ?_, by rw [card_union_of_disjoint hD,hRc,hSize]⟩
  intro v hv
  have hKeep : 2 ≤ ((cutNbrs G v) \ (B∪R)).card := by
    rcases mem_union.mp hv with hvB | hvR
    · let N := cutNbrs G v \ B
      have hMin : 3 ≤ N.card := hCleanB v hvB
      have hSum := card_sdiff_add_card_inter N R
      have hLoss : (N∩R).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hRc
      have hR : (N∩R).card ≠ 2 ∨ N.card ≠ 3 := by
        by_contra! h
        have he : N∩R = R := eq_of_subset_of_card_le inter_subset_right (hRc.trans h.1.symm).le
        have h1 : x ∈ N∩R := by rw [he]; simp [R]
        have h2 : u ∈ N∩R := by rw [he]; simp [R]
        exact hNo ⟨v,hvB,h.2, mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp h1).1).1,
          mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp h2).1).1⟩
      change 2 ≤ (cutNbrs G v \ (B ⊔ R)).card
      rw [← sdiff_sdiff]
      change 2 ≤ (N\R).card
      rcases hR with h | h <;> omega
    · simp only [R,mem_insert,mem_singleton] at hvR
      rcases hvR with rfl | rfl
      · exact hX
      · exact hU
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hKeep
  exact ⟨a,b,(mem_sdiff.mp ha).2,(mem_sdiff.mp hb).2,hn,
    mem_cutNbrs.mp (mem_sdiff.mp ha).1, mem_cutNbrs.mp (mem_sdiff.mp hb).1⟩

private theorem t33_three_neighbor_nonedge
    (G : SimpleGraph V) {b x u a : V}
    (hN : cutNbrs G b = {x,u,a}) (hxu : ¬G.Adj x u)
    (hCount : 2 ≤ triangleCount G b) :
    G.Adj x a ∧ G.Adj u a ∧ triangleCount G b = 2 := by
  classical
  let I := incidentPairImage G b
  have hclass (P : Finset V) (hP : P ∈ I) :
      (P = {x,a} ∧ G.Adj x a) ∨ (P = {u,a} ∧ G.Adj u a) := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp (incidentPairImage_sub G b hP)
    obtain ⟨c,d,hne,rfl⟩ := card_eq_two.mp hCard
    have had : G.Adj c d := incidentPair_clique G b hP (by simp) (by simp) hne
    have hc := hSub (mem_insert_self c ({d} : Finset V))
    have hd := hSub (mem_insert_of_mem (mem_singleton_self d))
    simp only [hN,mem_insert,mem_singleton] at hc hd
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | exact (hxu had).elim |
      exact (hxu had.symm).elim | exact Or.inl ⟨rfl,had⟩ |
      exact Or.inr ⟨rfl,had⟩ | exact Or.inl ⟨pair_comm _ _,had.symm⟩ |
      exact Or.inr ⟨pair_comm _ _,had.symm⟩
  have hLe : I.card ≤ 2 := (card_le_card (show I ⊆ {{x,a},{u,a}} from by
    intro P hP
    rcases hclass P hP with h|h
    · simp [h.1]
    · simp [h.1])).trans (by simpa only [card_singleton] using card_insert_le ({x,a} : Finset V) {{u,a}})
  have hCard : I.card = triangleCount G b := incidentPairImage_card G b
  refine ⟨?_,?_,by omega⟩
  · by_contra h
    have h' : I ⊆ {{u,a}} := by
      intro P hP
      rcases hclass P hP with hP|hP
      · exact (h hP.2).elim
      · exact mem_singleton.mpr hP.1
    have := card_le_card h'
    simp only [card_singleton] at this
    omega
  · by_contra h
    have h' : I ⊆ {{x,a}} := by
      intro P hP
      rcases hclass P hP with hP|hP
      · exact mem_singleton.mpr hP.1
      · exact (h hP.2).elim
    have := card_le_card h'
    simp only [card_singleton] at this
    omega
theorem t33lo_nonadjacent_branch_has_unique_two_triangle_blocker
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card)
    {l x y u : V} (hLow : lowTwo G = {l}) (hx : x ∈ highSide G c q)
    (hy : y ∈ highSide G c (!q)) (hL : cutNbrs G l = {x,y})
    (hu : u ∈ highSide G c q) (hxu : x ≠ u) (hNo : ¬G.Adj x u)
    (hBranch : 2 ≤ (cutNbrs G u ∩ highSide G c q).card) :
    ∃ b ∈ highSide G c (!q), ∃ a ∈ highSide G c q,
      triangleCount G b = 2 ∧ cutNbrs G b = {x,u,a} ∧ G.Adj x a ∧ G.Adj u a := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  have hDis := highSides_disjoint G c q
  have hHigh : A∪B=highVertices G := highSides_union G c q
  have hCardB : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card + B.card = (highVertices G).card at hSum
    change A.card=16 at hBig
    omega
  have hl : l∈lowTwo G := by simp [hLow]
  have hlHigh : l∉highVertices G := by
    intro h
    have := mem_lowTwo.mp hl
    have := mem_highVertices.mp h
    omega
  have hxl : G.Adj x l := (mem_cutNbrs.mp (by simp [hL] : x∈cutNbrs G l)).symm
  obtain ⟨hZero,hMin,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,_,hCover⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hFrag : oddEffectiveFragile G c q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hA,hTwo⟩ := mem_filter.mp hv
    have hThree := hCleanA v hA
    omega
  obtain ⟨k,hk,hxk⟩ := t33lo_split_large_support_linked_if_clean G hShape c hMax hF q hBig
    ht hh hn hx hy hLow hL hZ hCover hFrag
  have hOutside (v : V) (hv : v∈A) : v∉B := fun h=>disjoint_left.mp hDis hv h
  have hX : 2 ≤ ((cutNbrs G x) \ (B∪{x,u})).card := by
    apply one_lt_card.mpr
    refine ⟨l,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hxl,?_⟩,k,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hxk,?_⟩,?_⟩
    · intro hh
      rcases mem_union.mp hh with hh|hh
      · exact hlHigh (highSide_mem.mp hh).1
      · simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact hlHigh (highSide_mem.mp hx).1
        · exact hlHigh (highSide_mem.mp hu).1
    · intro hh
      rcases mem_union.mp hh with hh|hh
      · exact hOutside k hk hh
      · simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact hxk.ne rfl
        · exact hNo hxk
    · intro e
      exact hlHigh (e ▸ (highSide_mem.mp hk).1)
  have hU : 2 ≤ ((cutNbrs G u) \ (B∪{x,u})).card := by
    apply hBranch.trans
    apply card_le_card
    intro v hv
    obtain ⟨hvN,hvA⟩ := mem_inter.mp hv
    refine mem_sdiff.mpr ⟨hvN,?_⟩
    intro hvO
    rcases mem_union.mp hvO with hvB|hvP
    · exact hOutside v hvA hvB
    · simp only [mem_insert,mem_singleton] at hvP
      rcases hvP with rfl | rfl
      · exact hNo (mem_cutNbrs.mp hvN).symm
      · exact (mem_cutNbrs.mp hvN).ne rfl
  obtain ⟨b,hb,hRow,hbx,hbu⟩ := t33_nonadjacent_addition_requires_blocker G B hF
    (by omega) hCleanB (hOutside x hx) (hOutside u hu) hxu hX hU
  have hBempty : cutNbrs G b ∩ B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvN,hvB⟩ := mem_inter.mp hv
    exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy
      hl hL hb hvB hbx (mem_cutNbrs.mp hvN) (fun a ha _=>hCleanA a ha)
  have hBOut : cutNbrs G b \ B = cutNbrs G b := by
    ext v
    simp only [mem_sdiff]
    exact ⟨fun h=>h.1,fun h=>⟨h,fun hv=>by simpa [hBempty] using
      (mem_inter.mpr ⟨h,hv⟩ : v ∈ cutNbrs G b ∩ B)⟩⟩
  rw [hBOut] at hRow
  have hPair : ({x,u} : Finset V) ⊆ cutNbrs G b := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    exact hv.elim (fun e=> e ▸ mem_cutNbrs.mpr hbx) (fun e=> e ▸ mem_cutNbrs.mpr hbu)
  have hExtra : (cutNbrs G b \ {x,u}).card = 1 := by
    rw [card_sdiff_of_subset hPair,hRow,card_pair hxu]
  obtain ⟨a,ha⟩ := card_eq_one.mp hExtra
  have hN : cutNbrs G b = {x,u,a} := by
    have hE := sdiff_union_of_subset hPair
    rw [ha] at hE
    rw [← hE]
    ext v
    simp only [mem_union,mem_singleton,mem_insert]
    tauto
  obtain ⟨hxa,hua,hTau⟩ := t33_three_neighbor_nonedge G hN hNo
    (hMin b (highSide_mem.mp hb).1)
  have haA : a∈A := by
    rcases hCover a with hH|hLw|hLeaf
    · have hSides : a∈A∪B := hHigh ▸ hH
      rcases mem_union.mp hSides with h|h
      · exact h
      · have hAn : a ∈ cutNbrs G b := by simp [hN]
        have hAb := mem_inter.mpr ⟨hAn,h⟩
        rw [hBempty] at hAb
        exact (notMem_empty a hAb).elim
    · have e : a=l := by simpa [hLow] using hLw
      have huL : u ∈ cutNbrs G l := mem_cutNbrs.mpr (e ▸ hua.symm)
      simp only [hL,mem_insert,mem_singleton] at huL
      rcases huL with rfl | rfl
      · exact (hxu rfl).elim
      · exact (hOutside u hu hy).elim
    · have hZ1 : x∈cutNbrs G z := mem_cutNbrs.mpr (hLeaf ▸ hxa.symm)
      have hZ2 : u∈cutNbrs G z := mem_cutNbrs.mpr (hLeaf ▸ hua.symm)
      simp only [hZ,mem_singleton] at hZ1 hZ2
      exact (hxu (hZ1.trans hZ2.symm)).elim
  exact ⟨b,hb,a,haA,hTau,hN,hxa,hua⟩
theorem t33lo_both_clean_split_branching_constraints
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    ∃ l x y : V, lowTwo G = {l} ∧ x ∈ highSide G c q ∧
      y ∈ highSide G c (!q) ∧ G.Adj x y ∧ cutNbrs G l = {x,y} ∧
      (∃ a ∈ highSide G c q, G.Adj x a ∧ 2 ≤ (cutNbrs G a ∩ highSide G c q).card) ∧
      ({u : V | u ∈ highSide G c q ∧
        u ≠ x ∧ ¬G.Adj x u ∧ 2 ≤ (cutNbrs G u ∩ highSide G c q).card} : Set V).Subsingleton := by
  classical
  obtain ⟨l,x,y,hLow,hx,hy,hxy,hL⟩ := t33lo_both_clean_split_actual G hF hc hShape hn ht
    hh c hMax q hBig hCleanA hCleanB
  have hAux (u : V) (hu : u∈highSide G c q) (hne : u≠x) (hNo : ¬G.Adj x u)
      (hBranch : 2≤(cutNbrs G u∩highSide G c q).card) :=
    t33lo_nonadjacent_branch_has_unique_two_triangle_blocker G hF hShape hn ht hh
      c hMax q hBig hCleanA hCleanB hLow hx hy hL hu hne.symm hNo hBranch
  refine ⟨l,x,y,hLow,hx,hy,hxy,hL,?_,?_⟩
  · obtain ⟨p,hp,r,hr,hne,hpB,hrB⟩ := t33lo_clean_large_has_two_internal_branching G hF
      hShape hn ht hh c hMax q hBig hCleanA
    have hu : ∃ u∈highSide G c q, u≠x ∧ 2≤(cutNbrs G u∩highSide G c q).card := by
      by_cases h : p=x
      · exact ⟨r,hr,fun e=>hne (h.trans e.symm),hrB⟩
      · exact ⟨p,hp,h,hpB⟩
    obtain ⟨u,hu,hue,hBranch⟩ := hu
    by_cases h : G.Adj x u
    · exact ⟨u,hu,h,hBranch⟩
    · obtain ⟨b,_,a,ha,_,_,hxa,hua⟩ := hAux u hu hue h hBranch
      refine ⟨a,ha,hxa,one_lt_card.mpr ?_⟩
      exact ⟨x,mem_inter.mpr ⟨mem_cutNbrs.mpr hxa.symm,hx⟩,
        u,mem_inter.mpr ⟨mem_cutNbrs.mpr hua.symm,hu⟩,hue.symm⟩
  · intro u hu v hv
    obtain ⟨hu,huX,huNo,huB⟩ := hu
    obtain ⟨hv,hvX,hvNo,hvB⟩ := hv
    obtain ⟨b,hb,a,_,hTau,hNbr,_,_⟩ := hAux u hu huX huNo huB
    obtain ⟨b',hb',a',_,hTau',hNbr',hxA',_⟩ := hAux v hv hvX hvNo hvB
    obtain ⟨_,_,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
    have hEq : b=b' := hInj (highSide_mem.mp hb).1 (highSide_mem.mp hb').1 (hTau.trans hTau'.symm)
    subst b'
    have hU : u∈cutNbrs G b := by simp [hNbr]
    simp only [hNbr',mem_insert,mem_singleton] at hU
    rcases hU with h|h|h
    · exact (huX h).elim
    · exact h
    · exact (huNo (h ▸ hxA')).elim

#print axioms t33lo_nonadjacent_branch_has_unique_two_triangle_blocker
#print axioms t33lo_both_clean_split_branching_constraints


private theorem t33three_tri_restricted_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

private theorem t33three_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem t33three_restricted_common_inter (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  classical
  rw [inter_right_comm,t33three_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,t33three_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem t33three_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
    (hSH : S⊆H) :
    adjacentPairFamily (highRestrictionGraph G H) S = adjacentPairFamily G S := by
  classical
  ext P
  unfold adjacentPairFamily
  constructor <;> intro hh
  · obtain ⟨hP,hC⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hP,fun x hx y hy hne => (hC hx hy hne).1⟩
  · obtain ⟨hP,hC⟩ := mem_filter.mp hh
    have hPH := (mem_powersetCard.mp hP).1.trans hSH
    exact mem_filter.mpr ⟨hP,fun x hx y hy hne=>⟨hC hx hy hne,hPH hx,hPH hy⟩⟩


private theorem t33three_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
    {l z w : V} (hl : l ∈ lowTwo G) (hZ : cutNbrs G z = {w})
    (hCover : ∀ a, a ∈ H ∨ a = l ∨ a = z) (v : V) (k : ℕ)
    (hW : l ∈ cutNbrs G v → 1 ≤ k) :
    (∑ a ∈ (cutNbrs G v \ H), ((cutNbrs G a).card - 1)) ≤ k := by
  classical
  let S := cutNbrs G v \ H
  have hZ0 : (cutNbrs G z).card - 1 = 0 := by simp [hZ]
  have hL1 : (cutNbrs G l).card - 1 = 1 := by rw [mem_lowTwo.mp hl]
  by_cases hL : l ∈ S
  · have hSub : S.erase l ⊆ ({z} : Finset V) := by
      intro a ha
      have hh := mem_erase.mp ha
      obtain h | h | h := hCover a
      · exact False.elim ((mem_sdiff.mp hh.2).2 h)
      · exact False.elim (hh.1 h)
      · exact mem_singleton.mpr h
    have h0 : (∑ a ∈ S.erase l, ((cutNbrs G a).card - 1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      rw [mem_singleton.mp (hSub ha),hZ0]
    change (∑ a ∈ S, ((cutNbrs G a).card - 1)) ≤ k
    rw [←sum_erase_add _ _ hL,h0,hL1,Nat.zero_add]
    exact hW (mem_sdiff.mp hL).1
  · change (∑ a ∈ S, ((cutNbrs G a).card - 1)) ≤ k
    have h0 : (∑ a ∈ S, ((cutNbrs G a).card - 1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      obtain h | h | h := hCover a
      · exact False.elim ((mem_sdiff.mp ha).2 h)
      · exact False.elim (hL (h ▸ ha))
      · rw [h,hZ0]
    omega

private theorem t33three_triangle_exact_opposite (G : SimpleGraph V) (A B : Finset V)
    (v : V) (hv : v ∈ A) (k : ℕ)
    (hDeg : (cutNbrs G v ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj v a → ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G v ≤ (adjacentPairFamily G (cutNbrs G v ∩ B)).card + k +
      ∑ z ∈ (cutNbrs G v \ (A ∪ B)), ((cutNbrs G z).card - 1) := by
  classical
  let H := A ∪ B
  let J := highRestrictionGraph G H
  have hvH : v ∈ H := mem_union_left _ hv
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT => (erase_subset _ _).trans (t33three_tri_restricted_subset G H hT))
    (by rw [t33three_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33three_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33three_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right),
    t33three_restricted_cut_inter G H B v hvH subset_union_right] at hGeom
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right hGeom _)

theorem t33lo_split_clean_large_has_three_internal_branching
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hClean : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    {l x y : V} (hLow : lowTwo G = {l}) (hx : x ∈ highSide G c q)
    (hy : y ∈ highSide G c (!q)) (hL : cutNbrs G l = {x,y}) :
    ∃ E : Finset V, E ⊆ highSide G c q ∧ E.card = 3 ∧
      ∀ a ∈ E, 2 ≤ (cutNbrs G a ∩ highSide G c q).card := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun v=>2≤(cutNbrs G v∩A).card)
  suffices hLarge : 3≤E.card by
    obtain ⟨D,hDE,hDc⟩ := exists_subset_card_eq hLarge
    exact ⟨D,hDE.trans (filter_subset _ _),hDc,fun v hv=>(mem_filter.mp (hDE hv)).2⟩
  by_contra! hSmall
  have hSmall : E.card≤2 := by omega
  have hAB : A∪B=H := highSides_union G c q
  have hBA : B∪A=H := by rw [union_comm,hAB]
  have hCardA : A.card=16 := hBig
  have hCardB : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    omega
  have hES : E⊆A := filter_subset _ _
  have hEL : E.card ≥ 2 := by
    obtain ⟨u,hu,v,hv,hne,hu2,hv2⟩ :=
      t33lo_clean_large_has_two_internal_branching G hF hShape hn ht hh c hMax q hBig hClean
    exact one_lt_card.mpr ⟨u,mem_filter.mpr ⟨hu,hu2⟩,v,mem_filter.mpr ⟨hv,hv2⟩,hne⟩
  have hEc : E.card = 2 := by omega
  have hSmallVert (v : V) (hv : v∈A) (hvE : v∉E) : (cutNbrs G v ∩ A).card ≤ 1 := by
    by_contra! h
    exact hvE (mem_filter.mpr ⟨hv,h⟩)
  have hEA : (adjacentPairFamily G A).card ≤ 15 := by
    have hBound := adjacentPairFamily_card_le_charged_edges G A E (A\E) hSmallVert
      (fun _ hA hNot _=>mem_sdiff.mpr ⟨hA,hNot⟩)
    have hM : (A\E).card = 14 := by rw [card_sdiff_of_subset hES,hCardA,hEc]
    have hEedge : (adjacentPairFamily G E).card ≤ 1 := by
      have hLe := card_le_card (filter_subset _ _ : adjacentPairFamily G E ⊆ E.powersetCard 2)
      rw [card_powersetCard,hEc] at hLe
      exact hLe
    omega
  have hBMatch (b : V) (hb : b∈B) : (cutNbrs G b∩B).card ≤ 1 :=
    t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hClean hb
  have hEB : (adjacentPairFamily G B).card≤7 := by
    have hBound := adjacent_pairs_card_le_half G B hBMatch
    omega
  have hl : l∈lowTwo G := by simp [hLow]
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,_,hCover⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hCover' (v : V) : v∈H ∨ v=l ∨ v=z := by simpa [hLow] using hCover v
  have hEmpty : oddEffectiveFragile G c q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hA,hTwo⟩ := mem_filter.mp hv
    have := hClean v hA
    omega
  obtain ⟨k,hk,hxk⟩ := t33lo_split_large_support_linked_if_clean G hShape c hMax hF q
    hBig ht hh hn hx hy hLow hL hZ hCover hEmpty
  have hMono {S T : Finset V} (hST : S⊆T) :
      adjacentPairFamily G S ⊆ adjacentPairFamily G T := by
    intro P hP
    obtain ⟨hPair,hC⟩ := mem_filter.mp hP
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hPair
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans hST,hCard⟩,hC⟩
  have hEA' : (adjacentPairFamily G (A.erase x)).card ≤ 14 := by
    have hEd : ({x,k} : Finset V)∈adjacentPairFamily G A := by
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_,card_pair hxk.ne⟩,?_⟩
      · intro a ha
        simp only [mem_insert,mem_singleton] at ha
        exact ha.elim (fun e=>e ▸ hx) (fun e=>e ▸ hk)
      · intro a ha b hb hab
        change a ∈ ({x,k} : Finset V) at ha
        change b ∈ ({x,k} : Finset V) at hb
        simp only [mem_insert,mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        · exact (hab rfl).elim
        · exact hxk
        · exact hxk.symm
        · exact (hab rfl).elim
    have hNot : ({x,k} : Finset V)∉adjacentPairFamily G (A.erase x) := by
      intro h
      have h' := (mem_powersetCard.mp (mem_filter.mp h).1).1 (mem_insert_self x {k})
      exact (mem_erase.mp h').1 rfl
    have hSub : insert ({x,k} : Finset V) (adjacentPairFamily G (A.erase x)) ⊆ adjacentPairFamily G A := by
      intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact hEd
      · exact hMono (erase_subset x A) h
    have hLe := card_le_card hSub
    rw [card_insert_of_notMem hNot] at hLe
    omega
  have hRegA (v : V) (hv : v∈A) (hvE : v∉E) : triangleCount G v ≤ 23 := by
    have hBound := t33three_triangle_exact_opposite G A B v hv 15 (hSmallVert v hv hvE)
      (fun a _ _=>by
        have hLe := card_le_card (inter_subset_right : ((cutNbrs G v∩cutNbrs G a)∩B)⊆B)
        omega)
    rw [hAB] at hBound
    have hE0 := card_le_card (hMono (inter_subset_right : (cutNbrs G v∩B)⊆B))
    have hL0 := t33three_triangle_low_sum_bound G H hl hZ hCover' v 1 (fun _=>le_rfl)
    omega
  have hRegB (b : V) (hb : b∈B) : triangleCount G b ≤ 29 := by
    by_cases hM : (cutNbrs G b∩B).Nonempty
    · obtain ⟨d,hd⟩ := hM
      obtain ⟨hbd,hdb⟩ := mem_inter.mp hd
      have hNoX : ¬G.Adj b x := fun e =>
        t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
          hb hdb e (mem_cutNbrs.mp hbd) (fun a ha _=>hClean a ha)
      have hSub : cutNbrs G b∩A ⊆ A.erase x := by
        intro v hv
        obtain ⟨hvN,hvA⟩ := mem_inter.mp hv
        refine mem_erase.mpr ⟨fun e=>hNoX (e ▸ mem_cutNbrs.mp hvN),hvA⟩
      have hE0 := card_le_card (hMono hSub)
      have hCommon (a : V) (_ : a∈B) (_ : G.Adj b a) :
          ((cutNbrs G b ∩ cutNbrs G a)∩A).card ≤ 15 := by
        have hSub' : (cutNbrs G b∩cutNbrs G a)∩A ⊆ A.erase x := by
          intro v hv
          obtain ⟨hNN,hA⟩ := mem_inter.mp hv
          exact hSub (mem_inter.mpr ⟨(mem_inter.mp hNN).1,hA⟩)
        exact (card_le_card hSub').trans_eq (by rw [card_erase_of_mem hx,hCardA])
      have hBound := t33three_triangle_exact_opposite G B A b hb 15 (hBMatch b hb) hCommon
      rw [hBA] at hBound
      have hNoL := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hClean
        hb hdb (mem_cutNbrs.mp hbd) hl
      have hL0 := t33three_triangle_low_sum_bound G H hl hZ hCover' b 0
        (fun h=>(hNoL (mem_cutNbrs.mp h)).elim)
      omega
    · have hCommon (a : V) (ha : a∈B) (hba : G.Adj b a) :
          ((cutNbrs G b ∩ cutNbrs G a)∩A).card ≤ 0 :=
        (hM ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr hba,ha⟩⟩).elim
      have hBound := t33three_triangle_exact_opposite G B A b hb 0 (hBMatch b hb) hCommon
      rw [hBA] at hBound
      have hE0 := card_le_card (hMono (inter_subset_right : (cutNbrs G b∩A)⊆A))
      have hL0 := t33three_triangle_low_sum_bound G H hl hZ hCover' b 1 (fun _=>le_rfl)
      omega
  have hSub : (H\E).image (triangleCount G) ⊆ Finset.Icc 2 29 := by
    intro n hn'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn'
    obtain ⟨hvH,hvE⟩ := mem_sdiff.mp hv
    have hvSides : v∈A∪B := hAB.symm ▸ hvH
    refine mem_Icc.mpr ⟨hMin v hvH,?_⟩
    rcases mem_union.mp hvSides with h|h
    · exact (hRegA v h hvE).trans (by decide)
    · exact hRegB v h
  have hCards := card_le_card hSub
  have hEH : E⊆H := hES.trans (hAB ▸ subset_union_left)
  rw [card_image_of_injOn (hInj.mono (fun _ h=>(mem_sdiff.mp h).1)),
    card_sdiff_of_subset hEH] at hCards
  have hInterval : (Finset.Icc 2 29 : Finset ℕ).card=28 := by decide
  rw [hInterval] at hCards
  change H.card=31 at hh
  omega

#print axioms t33lo_split_clean_large_has_three_internal_branching

theorem t33lo_both_clean_split_support_is_internal_branching
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    ∃ l x y : V, lowTwo G = {l} ∧ x ∈ highSide G c q ∧
      y ∈ highSide G c (!q) ∧ G.Adj x y ∧ cutNbrs G l = {x,y} ∧
      2 ≤ (cutNbrs G x∩highSide G c q).card := by
  classical
  obtain ⟨l,x,y,hLow,hx,hy,hxy,hL,_,hUnique⟩ := t33lo_both_clean_split_branching_constraints
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  obtain ⟨E,hE,hCard,hBranch⟩ := t33lo_split_clean_large_has_three_internal_branching
    G hF hShape hn ht hh c hMax q hBig hCleanA hLow hx hy hL
  refine ⟨l,x,y,hLow,hx,hy,hxy,hL,?_⟩
  by_contra! hSmall
  let N := cutNbrs G x ∩ highSide G c q
  have hSmall : N.card≤1 := Nat.le_of_lt_succ hSmall
  have hxE : x∉E := fun h=>by have h' := hBranch x h; omega
  have hUnique' : (E\N).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have hProp (a : V) (ha : a∈E\N) : a ∈ ({p : V | p∈highSide G c q ∧ p≠x ∧
      ¬G.Adj x p ∧ 2≤(cutNbrs G p∩highSide G c q).card} : Set V) := by
      obtain ⟨haE,haN⟩ := mem_sdiff.mp ha
      have haA := hE haE
      exact ⟨haA,fun e=>hxE (e ▸ haE),fun e=>haN (mem_inter.mpr ⟨mem_cutNbrs.mpr e,haA⟩),
        hBranch a haE⟩
    exact hUnique (hProp u hu) (hProp v hv)
  have hSum := card_sdiff_add_card_inter E N
  have hInter := card_le_card (inter_subset_right : E∩N⊆N)
  omega

#print axioms t33lo_both_clean_split_support_is_internal_branching

end Wowii384b.Kernel
