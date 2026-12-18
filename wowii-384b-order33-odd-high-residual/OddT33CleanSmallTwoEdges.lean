/- SPDX-License-Identifier: MIT -/
import OddT33SplitFourBranching

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33i_requires_blocker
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

private theorem t33i_three_neighbor_nonedge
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
private theorem t33i_tri_restricted_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

private theorem t33i_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem t33i_restricted_common_inter (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  classical
  rw [inter_right_comm,t33i_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,t33i_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem t33i_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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


private theorem t33i_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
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

private theorem t33i_triangle_exact_opposite (G : SimpleGraph V) (A B : Finset V)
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
    (fun T hT => (erase_subset _ _).trans (t33i_tri_restricted_subset G H hT))
    (by rw [t33i_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33i_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33i_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right),
    t33i_restricted_cut_inter G H B v hvH subset_union_right] at hGeom
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right hGeom _)


/-- The smaller high side is not independent if it is effectively clean. -/
theorem t33lo_clean_small_has_internal_edge
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    ∃ b ∈ highSide G c (!q), ∃ d ∈ highSide G c (!q), G.Adj b d := by
  classical
  by_contra! hInd
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun v => 2 ≤ (cutNbrs G v ∩ A).card)
  let D := A.filter (fun v => 3 ≤ (cutNbrs G v ∩ A).card)
  have hA : A.card = 16 := hBig
  have hH : H.card = 31 := hh
  have hB : B.card = 15 := by
    have hSum := highSide_card_add G c q
    change A.card + B.card = H.card at hSum
    omega
  have hAB : A ∪ B = H := highSides_union G c q
  have hBA : B ∪ A = H := by rw [union_comm,hAB]
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAvB {v : V} (hv : v ∈ A) : v ∉ B := fun hb => disjoint_left.mp hDis hv hb
  have hBnone {v : V} (hv : v∈B) : cutNbrs G v ∩ B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact hInd v hv d (mem_inter.mp hd).2 (mem_cutNbrs.mp (mem_inter.mp hd).1)
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hPart,hCover⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hLowCard : (lowTwo G).card = 1 := by
    omega
  obtain ⟨l,hL⟩ := card_eq_one.mp hLowCard
  have hl : l∈lowTwo G := by simp [hL]
  have hCover' (v : V) : v∈H ∨ v=l ∨ v=z := by simpa [hL] using hCover v
  have hKeep {x u : V} (hN : (cutNbrs G x ∩ A).card ≥ 2)
      (hMore : (cutNbrs G x∩A).card ≥ 3 ∨ ¬G.Adj x u) :
      2 ≤ ((cutNbrs G x) \ (B ∪ {x,u})).card := by
    let X := cutNbrs G x∩A
    have hSub : X.erase u ⊆ cutNbrs G x \ (B ∪ {x,u}) := by
      intro v hv
      obtain ⟨hvu,hv'⟩ := mem_erase.mp hv
      obtain ⟨hvn,hva⟩ := mem_inter.mp hv'
      refine mem_sdiff.mpr ⟨hvn,?_⟩
      intro h
      rcases mem_union.mp h with h | h
      · exact hAvB hva h
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim (fun h=> (mem_cutNbrs.mp hvn).ne h.symm) hvu
    apply le_trans _ (card_le_card hSub)
    by_cases h : u∈X
    · rw [card_erase_of_mem h]
      change X.card ≥ 3 ∨ ¬G.Adj x u at hMore
      rcases hMore with h3|hn
      · omega
      · exact (hn (mem_cutNbrs.mp (mem_inter.mp h).1)).elim
    · rw [erase_eq_of_notMem h]
      exact hN
  have hBlock {x u : V} (hx : x∈A) (hu : u∈A) (hxu : x≠u)
      (hX : 2≤((cutNbrs G x)\(B∪{x,u})).card)
      (hU : 2≤((cutNbrs G u)\(B∪{x,u})).card) :
      ∃ b∈B, (cutNbrs G b).card=3 ∧ G.Adj b x ∧ G.Adj b u ∧
        2≤triangleCount G b ∧ triangleCount G b≤3 := by
    obtain ⟨b,hb,hC,h1,h2⟩ := t33i_requires_blocker G B hF (by omega) hCleanB
      (hAvB hx) (hAvB hu) hxu hX hU
    have he : cutNbrs G b \ B = cutNbrs G b := by
      ext d
      simp only [mem_sdiff]
      constructor
      · exact fun h=>h.1
      · intro h
        refine ⟨h,?_⟩
        intro hB
        have hFalse := mem_inter.mpr ⟨h,hB⟩
        rw [hBnone hb] at hFalse
        exact notMem_empty d hFalse
    rw [he] at hC
    have hUpper := card_le_card (show incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2
      from fun P hP => incidentPairImage_sub G b hP)
    rw [incidentPairImage_card,card_powersetCard,hC] at hUpper
    exact ⟨b,hb,hC,h1,h2,hMin b (highSide_mem.mp hb).1,hUpper.trans (by decide)⟩
  have hDpair {x u : V} (hx : x∈D) (hu : u∈D) (hxu : x≠u) :
      ∃ b∈B, (cutNbrs G b).card=3 ∧ G.Adj b x ∧ G.Adj b u ∧
        2≤triangleCount G b ∧ triangleCount G b≤3 := by
    obtain ⟨hxA,hx3⟩ := mem_filter.mp hx
    obtain ⟨huA,hu3⟩ := mem_filter.mp hu
    apply hBlock hxA huA hxu
    · exact hKeep (x := x) (u := u) (by omega) (Or.inl hx3)
    · simpa only [pair_comm] using hKeep (x := u) (u := x) (by omega) (Or.inl hu3)
  have hDCard : D.card ≤ 3 := by
    by_contra! hToo
    obtain ⟨T,hTD,hT⟩ := exists_subset_card_eq (show 4≤D.card by omega)
    obtain ⟨x,hx,u,hu,hxu⟩ := one_lt_card.mp (show 1<T.card by omega)
    obtain ⟨b0,hb0,hC0,_,_,hm0,hM0⟩ := hDpair (hTD hx) (hTD hu) hxu
    have hDiff : (T \ cutNbrs G b0).Nonempty := by
      by_contra! hN
      have hSub : T ⊆ cutNbrs G b0 := by
        intro v hv
        by_contra hv'
        have hh' := mem_sdiff.mpr ⟨hv,hv'⟩
        rw [hN] at hh'
        exact notMem_empty v hh'
      have hBad := card_le_card hSub
      omega
    obtain ⟨v,hv⟩ := hDiff
    obtain ⟨hvT,hvN⟩ := mem_sdiff.mp hv
    have hTE : (T.erase v).card=3 := by rw [card_erase_of_mem hvT,hT]
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (T.erase v).card by omega)
    obtain ⟨b1,hb1,hC1,h1v,_,hm1,hM1⟩ :=
      hDpair (hTD hvT) (hTD (mem_of_mem_erase hr)) (mem_erase.mp hr).1.symm
    have hne : b1≠b0 := by intro e; exact hvN (mem_cutNbrs.mpr (e ▸ h1v))
    have hTauNe : triangleCount G b1 ≠ triangleCount G b0 :=
      fun he => hne (hInj (highSide_mem.mp hb1).1 (highSide_mem.mp hb0).1 he)
    have hTN : T ⊆ cutNbrs G b1 := by
      intro a ha
      by_cases hav : a=v
      · exact hav ▸ mem_cutNbrs.mpr h1v
      · obtain ⟨b,hb,_,hbv,hba,hm,hM⟩ := hDpair (hTD hvT) (hTD ha) (Ne.symm hav)
        have hne' : b≠b0 := by intro e; exact hvN (mem_cutNbrs.mpr (e ▸ hbv))
        have hTauNe' : triangleCount G b ≠ triangleCount G b0 :=
          fun he => hne' (hInj (highSide_mem.mp hb).1 (highSide_mem.mp hb0).1 he)
        have he : triangleCount G b = triangleCount G b1 := by omega
        have hEq := hInj (highSide_mem.mp hb).1 (highSide_mem.mp hb1).1 he
        exact hEq ▸ mem_cutNbrs.mpr hba
    have hBad := card_le_card hTN
    omega
  have hEnon {x u : V} (hx : x∈E) (hu : u∈E) (hxu : x≠u) (hNo : ¬G.Adj x u) :
      ∃ b∈B, ∃ a : V, cutNbrs G b = {x,u,a} ∧ G.Adj x a ∧ triangleCount G b=2 := by
    obtain ⟨hxA,hx2⟩ := mem_filter.mp hx
    obtain ⟨huA,hu2⟩ := mem_filter.mp hu
    obtain ⟨b,hb,hC,hbx,hbu,hm,_⟩ := hBlock hxA huA hxu
      (hKeep (x := x) (u := u) hx2 (Or.inr hNo))
      (by simpa only [pair_comm] using hKeep (x := u) (u := x) hu2 (Or.inr fun he=>hNo he.symm))
    have hSub : ({x,u} : Finset V) ⊆ cutNbrs G b := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      exact hv.elim (fun e=>e ▸ mem_cutNbrs.mpr hbx) (fun e=>e ▸ mem_cutNbrs.mpr hbu)
    have hRest : (cutNbrs G b \ {x,u}).card=1 := by
      rw [card_sdiff_of_subset hSub,hC,card_pair hxu]
    obtain ⟨a,ha⟩ := card_eq_one.mp hRest
    have hN : cutNbrs G b = {x,u,a} := by
      have he := sdiff_union_of_subset hSub
      rw [ha] at he
      rw [←he]
      ext v
      simp only [mem_union,mem_singleton,mem_insert]
      tauto
    obtain ⟨hxa,_,htau⟩ := t33i_three_neighbor_nonedge G hN hNo hm
    exact ⟨b,hb,a,hN,hxa,htau⟩
  have hNotCard {x : V} (hx : x∈E) : (E \ cutNbrs G x).card ≤ 2 := by
    by_cases hSome : ∃ u∈E, x≠u ∧ ¬G.Adj x u
    · obtain ⟨u,hu,hxu,hNo⟩ := hSome
      obtain ⟨b,hb,a,hN,hxa,hTau⟩ := hEnon hx hu hxu hNo
      have hSub : E \ cutNbrs G x ⊆ {x,u} := by
        intro v hv
        obtain ⟨hvE,hvN⟩ := mem_sdiff.mp hv
        by_cases hxv : x=v
        · simp [←hxv]
        have hvNo : ¬G.Adj x v := fun h=>hvN (mem_cutNbrs.mpr h)
        obtain ⟨d,hd,a',hN',_,hTau'⟩ := hEnon hx hvE hxv hvNo
        have e := hInj (highSide_mem.mp hd).1 (highSide_mem.mp hb).1 (hTau'.trans hTau.symm)
        have hV : v∈cutNbrs G d := by simp [hN']
        rw [e,hN] at hV
        simp only [mem_insert,mem_singleton] at hV ⊢
        rcases hV with h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hvNo (h ▸ hxa)).elim
      exact (card_le_card hSub).trans_eq (card_pair hxu)
    · have hSub : E \ cutNbrs G x ⊆ {x} := by
        intro v hv
        obtain ⟨hvE,hvN⟩ := mem_sdiff.mp hv
        by_contra h
        have hxv : x≠v := fun e=>h (by simp [e])
        exact hSome ⟨v,hvE,hxv,fun he=>hvN (mem_cutNbrs.mpr he)⟩
      exact (card_le_card hSub).trans (by simp)
  have hECard : E.card≤4 := by
    by_contra! hLarge
    have hED : E⊆D := by
      intro x hx
      have hLoss := hNotCard hx
      have hSum := card_sdiff_add_card_inter E (cutNbrs G x)
      have hInt : E∩cutNbrs G x ⊆ cutNbrs G x∩A := by
        intro u hu
        exact mem_inter.mpr ⟨(mem_inter.mp hu).2,(mem_filter.mp (mem_inter.mp hu).1).1⟩
      have hLe := card_le_card hInt
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by omega⟩
    have hBad := card_le_card hED
    omega
  have hSmall (v : V) (hv : v∈A) (hnE : v∉E) : (cutNbrs G v∩A).card≤1 := by
    by_contra! hh
    exact hnE (mem_filter.mpr ⟨hv,hh⟩)
  have hEA : (adjacentPairFamily G A).card≤18 := by
    have hh := odd_edgePairs_charge_low_degree G A E (filter_subset _ _) 1
      (fun v hv=>hSmall v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2)
    change (adjacentPairFamily G A).card ≤ E.card.choose 2 + 1*(A.card-E.card) at hh
    rw [hA,one_mul] at hh
    have he : E.card=0 ∨ E.card=1 ∨ E.card=2 ∨ E.card=3 ∨ E.card=4 := by omega
    rcases he with he|he|he|he|he <;> rw [he] at hh
    all_goals exact hh.trans (by decide)
  have hMono {S T : Finset V} (hST : S⊆T) : adjacentPairFamily G S ⊆ adjacentPairFamily G T := by
    intro P hP
    obtain ⟨hPair,hC⟩ := mem_filter.mp hP
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hPair
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans hST,hCard⟩,hC⟩
  have hEB : adjacentPairFamily G B=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨x,y,hx,hy,hxy,_⟩ := (odd_mem_edgePairs G B P).mp hP
    exact hInd x hx y hy hxy
  have hOut (v : V) (hv : v∈H\E) : triangleCount G v≤19 := by
    obtain ⟨hvH,hvE⟩ := mem_sdiff.mp hv
    rcases mem_union.mp (hAB.symm ▸ hvH) with hvA|hvB
    · have hT := t33i_triangle_exact_opposite G A B v hvA 15 (hSmall v hvA hvE)
        (fun a _ _ => (card_le_card inter_subset_right).trans_eq hB)
      rw [hAB] at hT
      have hP := card_le_card (hMono (inter_subset_right : cutNbrs G v∩B ⊆ B))
      rw [hEB,card_empty] at hP
      have hLo := t33i_triangle_low_sum_bound G H hl hZ hCover' v 1 (fun _=>le_rfl)
      omega
    · have hT := t33i_triangle_exact_opposite G B A v hvB 0 (by rw [hBnone hvB,card_empty]; decide)
        (fun a ha hAdj => (hInd v hvB a ha hAdj).elim)
      rw [hBA] at hT
      have hP := card_le_card (hMono (inter_subset_right : cutNbrs G v∩A ⊆ A))
      have hLo := t33i_triangle_low_sum_bound G H hl hZ hCover' v 1 (fun _=>le_rfl)
      omega
  have hs : (H\E).image (triangleCount G) ⊆ Icc 2 19 := by
    intro n hn'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn'
    exact mem_Icc.mpr ⟨hMin v (mem_sdiff.mp hv).1,hOut v hv⟩
  have hb := card_le_card hs
  have hEH : E⊆H := (filter_subset _ _).trans (hAB ▸ subset_union_left)
  rw [card_image_of_injOn (hInj.mono (fun _ h=> (mem_sdiff.mp h).1)),
    card_sdiff_of_subset hEH,hH,show (Icc 2 19 : Finset ℕ).card=18 by decide] at hb
  omega

#print axioms t33lo_clean_small_has_internal_edge
end Wowii384b.Kernel

/- SPDX-License-Identifier: MIT -/


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33j_requires_blocker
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

private theorem t33j_tri_restricted_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

private theorem t33j_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem t33j_restricted_common_inter (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  classical
  rw [inter_right_comm,t33j_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,t33j_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem t33j_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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


private theorem t33j_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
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

private theorem t33j_triangle_exact_opposite (G : SimpleGraph V) (A B : Finset V)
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
    (fun T hT => (erase_subset _ _).trans (t33j_tri_restricted_subset G H hT))
    (by rw [t33j_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33j_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33j_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right),
    t33j_restricted_cut_inter G H B v hvH subset_union_right] at hGeom
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right hGeom _)


theorem t33lo_clean_small_has_two_internal_edges
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    2 ≤ (oddEdgePairs G (highSide G c (!q))).card := by
  classical
  by_contra! hOne
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun v => 2 ≤ (cutNbrs G v ∩ A).card)
  let D := A.filter (fun v => 3 ≤ (cutNbrs G v ∩ A).card)
  let F := B.filter (fun b => ((cutNbrs G b)\B).card = 3)
  have hA : A.card = 16 := hBig
  have hH : H.card = 31 := hh
  have hB : B.card = 15 := by
    have hSum := highSide_card_add G c q
    change A.card + B.card = H.card at hSum
    omega
  have hAB : A ∪ B = H := highSides_union G c q
  have hBA : B ∪ A = H := by rw [union_comm,hAB]
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAvB {v : V} (hv : v ∈ A) : v ∉ B := fun hb => disjoint_left.mp hDis hv hb
  have hAS : A⊆H := hAB ▸ subset_union_left
  have hBS : B⊆H := hAB ▸ subset_union_right
  have hES : E⊆A := filter_subset _ _
  have hDS : D⊆E := fun v hv=>mem_filter.mpr ⟨(mem_filter.mp hv).1,by have := (mem_filter.mp hv).2; omega⟩
  obtain ⟨b0,hb0,b1,hb1,hAdj⟩ :=
    t33lo_clean_small_has_internal_edge G hF hShape hn ht hh c q hBig hCleanB
  let K : Finset V := {b0,b1}
  have hKS : K⊆B := insert_subset hb0 (singleton_subset_iff.mpr hb1)
  have hK : K.card=2 := card_pair hAdj.ne
  have hKm : K ∈ oddEdgePairs G B := (odd_mem_edgePairs G B _).mpr ⟨b0,b1,hb0,hb1,hAdj,rfl⟩
  have hEdges : oddEdgePairs G B = {K} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hKm)
    rw [card_singleton]
    exact Nat.le_of_lt_succ hOne
  have hBE {u v : V} (hu : u∈B) (hv : v∈B) (ha : G.Adj u v) :
      ({u,v} : Finset V) = K := by
    have hm := (odd_mem_edgePairs G B _).mpr ⟨u,v,hu,hv,ha,rfl⟩
    rwa [hEdges,mem_singleton] at hm
  have hbDeg {b : V} (hb : b∈B) : (cutNbrs G b∩B).card≤1 := by
    by_cases hk : b∈K
    · apply (card_le_card (t := K.erase b) ?_).trans
        (by rw [card_erase_of_mem hk,hK])
      intro v hv
      obtain ⟨hv',hvB⟩ := mem_inter.mp hv
      have hadj := mem_cutNbrs.mp hv'
      refine mem_erase.mpr ⟨hadj.ne.symm,?_⟩
      rw [←hBE hb hvB hadj]
      exact mem_insert_of_mem (mem_singleton_self v)
    · have hz : cutNbrs G b∩B=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv',hvB⟩ := mem_inter.mp hv
        rw [←hBE hb hvB (mem_cutNbrs.mp hv')] at hk
        exact hk (mem_insert_self b {v})
      rw [hz,card_empty]
      decide
  have hbNo {b : V} (hb : b∈B) (hk : b∉K) : cutNbrs G b∩B=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv',hvB⟩ := mem_inter.mp hv
    rw [←hBE hb hvB (mem_cutNbrs.mp hv')] at hk
    exact hk (mem_insert_self b {v})
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hPart,hCover⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hLowCard : (lowTwo G).card = 1 := by omega
  obtain ⟨l,hL⟩ := card_eq_one.mp hLowCard
  have hl : l∈lowTwo G := by simp [hL]
  have hCover' (v : V) : v∈H ∨ v=l ∨ v=z := by simpa [hL] using hCover v
  have hKeep {x u : V} (hN : (cutNbrs G x ∩ A).card ≥ 2)
      (hMore : (cutNbrs G x∩A).card ≥ 3 ∨ ¬G.Adj x u) :
      2 ≤ ((cutNbrs G x) \ (B ∪ {x,u})).card := by
    let X := cutNbrs G x∩A
    have hSub : X.erase u ⊆ cutNbrs G x \ (B ∪ {x,u}) := by
      intro v hv
      obtain ⟨hvu,hv'⟩ := mem_erase.mp hv
      obtain ⟨hvn,hva⟩ := mem_inter.mp hv'
      refine mem_sdiff.mpr ⟨hvn,?_⟩
      intro h
      rcases mem_union.mp h with h | h
      · exact hAvB hva h
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim (fun h=> (mem_cutNbrs.mp hvn).ne h.symm) hvu
    apply le_trans _ (card_le_card hSub)
    by_cases h : u∈X
    · rw [card_erase_of_mem h]
      change X.card ≥ 3 ∨ ¬G.Adj x u at hMore
      rcases hMore with h3|hn
      · omega
      · exact (hn (mem_cutNbrs.mp (mem_inter.mp h).1)).elim
    · rw [erase_eq_of_notMem h]
      exact hN
  have hBlock {x u : V} (hx : x∈A) (hu : u∈A) (hxu : x≠u)
      (hX : 2≤((cutNbrs G x)\(B∪{x,u})).card)
      (hU : 2≤((cutNbrs G u)\(B∪{x,u})).card) :
      ∃ b∈F, ({x,u} : Finset V)∈((cutNbrs G b)\B).powersetCard 2 := by
    obtain ⟨b,hb,hC,h1,h2⟩ := t33j_requires_blocker G B hF (by omega) hCleanB
      (hAvB hx) (hAvB hu) hxu hX hU
    refine ⟨b,mem_filter.mpr ⟨hb,hC⟩,mem_powersetCard.mpr ⟨?_,card_pair hxu⟩⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    exact hv.elim (fun e=>e ▸ mem_sdiff.mpr ⟨mem_cutNbrs.mpr h1,hAvB hx⟩)
      (fun e=>e ▸ mem_sdiff.mpr ⟨mem_cutNbrs.mpr h2,hAvB hu⟩)
  have hFdeg {b : V} (hb : b∈F) : (cutNbrs G b).card ≤ 4 := by
    have hD := hbDeg (mem_filter.mp hb).1
    have hPair := card_sdiff_add_card_inter (cutNbrs G b) B
    have hFC := (mem_filter.mp hb).2
    omega
  have hFdegOut {b : V} (hb : b∈F\K) : (cutNbrs G b).card = 3 := by
    obtain ⟨hbF,hbK⟩ := mem_sdiff.mp hb
    have hD := hbNo (mem_filter.mp hbF).1 hbK
    have hPair := card_sdiff_add_card_inter (cutNbrs G b) B
    have hFC := (mem_filter.mp hbF).2
    rw [hD,card_empty] at hPair
    omega
  have hTau {b : V} (hb : b∈F) : 2 ≤ triangleCount G b :=
    hMin b (hBS (mem_filter.mp hb).1)
  have hTauInj : Set.InjOn (triangleCount G) (↑F : Set V) :=
    hInj.mono (fun _ h=>hBS (mem_filter.mp h).1)
  have hFTau {b : V} (hb : b∈F\K) : triangleCount G b ≤ 3 := by
    have hC := card_le_card (show incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2
      from fun P hP => incidentPairImage_sub G b hP)
    rw [incidentPairImage_card,card_powersetCard,hFdegOut hb] at hC
    exact hC.trans (by decide)
  let R : V → Finset (Finset V) := fun b => ((cutNbrs G b)\B).powersetCard 2
  have hRcard {b : V} (hb : b∈F) : (R b).card=3 := by
    have he := (mem_filter.mp hb).2
    simp only [R,card_powersetCard,he]
    decide
  have hFK : (F\K).card≤2 := by
    have hSb : (F\K).image (triangleCount G) ⊆ Icc 2 3 := by
      intro t ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      exact mem_Icc.mpr ⟨hTau (mem_sdiff.mp hb).1,hFTau hb⟩
    have hC := card_le_card hSb
    rwa [card_image_of_injOn (hTauInj.mono (fun _ h=>(mem_sdiff.mp h).1)),
      show (Icc 2 3 : Finset ℕ).card=2 by decide] at hC
  have hFcard : F.card≤4 := by
    have hSum := card_sdiff_add_card_inter F K
    have hInt := card_le_card (inter_subset_right : F∩K⊆K)
    omega
  have hDcard : D.card≤5 := by
    have hSub : D.powersetCard 2 ⊆ F.biUnion R := by
      intro e he
      obtain ⟨heS,heC⟩ := mem_powersetCard.mp he
      obtain ⟨x,u,hxu,rfl⟩ := card_eq_two.mp heC
      obtain ⟨hxA,hx3⟩ := mem_filter.mp (heS (mem_insert_self x {u}))
      obtain ⟨huA,hu3⟩ := mem_filter.mp (heS (mem_insert_of_mem (mem_singleton_self u)))
      obtain ⟨b,hb,hR⟩ := hBlock hxA huA hxu (hKeep (by omega) (Or.inl hx3))
        (by simpa only [pair_comm] using hKeep (x := u) (u := x) (by omega) (Or.inl hu3))
      exact mem_biUnion.mpr ⟨b,hb,hR⟩
    have hC := (card_le_card hSub).trans card_biUnion_le
    rw [card_powersetCard,show (∑ b∈F,(R b).card) = F.card*3 from by
      rw [sum_congr rfl (fun _ hb=>hRcard hb),sum_const]; simp] at hC
    by_contra! hBigD
    have hp := Nat.choose_le_choose 2 (show 6 ≤ D.card by omega)
    have hp' := (show 15 ≤ Nat.choose 6 2 by decide).trans hp
    omega

  let N : Finset (Finset V) := (E.powersetCard 2).filter (fun T => ¬G.IsClique T)
  let W : V → Finset (Finset V) := fun b => (R b).filter (fun T => ¬G.IsClique T)
  have hIncidentClique {b : V} {T : Finset V} (ht : T ∈ incidentPairImage G b) :
      G.IsClique T := fun _ hx _ hy hne => incidentPair_clique G b ht hx hy hne
  have hDisW {b : V} : Disjoint (W b) (incidentPairImage G b) :=
    disjoint_left.mpr (fun _ hn hi => (mem_filter.mp hn).2 (hIncidentClique hi))
  have hW3 {b : V} (hb : b∈F) : (W b).card≤3 :=
    (card_le_card (filter_subset _ _)).trans_eq (hRcard hb)
  have hWFull {b : V} (hb : b∈F) :
      (W b).card + triangleCount G b ≤ ((cutNbrs G b).card).choose 2 := by
    have hS : W b ∪ incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2 := by
      intro T hT
      rcases mem_union.mp hT with hW | hI
      · obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp (mem_filter.mp hW).1
        exact mem_powersetCard.mpr ⟨hSub.trans sdiff_subset,hCard⟩
      · exact incidentPairImage_sub G b hI
    have hC := card_le_card hS
    rwa [card_union_of_disjoint hDisW,incidentPairImage_card,card_powersetCard] at hC
  have hWUB {b : V} (hb : b∈F\K) : (W b).card + triangleCount G b≤3 := by
    have hW := hWFull (mem_sdiff.mp hb).1
    rw [hFdegOut hb] at hW
    exact hW.trans (by decide)
  have hW2 {b : V} (hb : b∈F) (ht4 : 4≤triangleCount G b) : (W b).card≤2 := by
    have hW := hWFull hb
    have hC := (Nat.choose_le_choose 2 (hFdeg hb)).trans (by decide : (4:ℕ).choose 2 ≤6)
    omega
  have hNSub : N ⊆ F.biUnion W := by
    intro T hT
    obtain ⟨hCard,hNC⟩ := mem_filter.mp hT
    obtain ⟨hTS,hTC⟩ := mem_powersetCard.mp hCard
    obtain ⟨x,u,hxu,rfl⟩ := card_eq_two.mp hTC
    obtain ⟨hx,hx2⟩ := mem_filter.mp (hTS (mem_insert_self x {u}))
    obtain ⟨hu,hu2⟩ := mem_filter.mp (hTS (mem_insert_of_mem (mem_singleton_self u)))
    have hNo : ¬G.Adj x u := by
      intro h
      have hp : ({x,u} : Finset V)∈adjacentPairFamily G E := (odd_mem_edgePairs G E _).mpr
        ⟨x,u,hTS (mem_insert_self x {u}),hTS (mem_insert_of_mem (mem_singleton_self u)),h,rfl⟩
      exact hNC (mem_filter.mp hp).2
    obtain ⟨b,hb,hR⟩ := hBlock hx hu hxu
      (hKeep hx2 (Or.inr hNo))
      (by simpa only [pair_comm] using hKeep (x := u) (u := x) hu2 (Or.inr fun he=>hNo he.symm))
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hR,hNC⟩⟩
  have hNCard : N.card≤6 := by
    let U := F\K
    let M := F∩K
    have hCM : M.card≤2 := (card_le_card inter_subset_right).trans_eq hK
    have hMF : M⊆F := inter_subset_left
    have hMU : Disjoint U M := disjoint_left.mpr (fun _ hu hm=>(mem_sdiff.mp hu).2 (mem_inter.mp hm).2)
    have hUF : U⊆F := sdiff_subset
    have hUFM : U∪M=F := sdiff_union_inter _ _
    have hCoverN := (card_le_card hNSub).trans card_biUnion_le
    rw [← hUFM,sum_union hMU] at hCoverN
    by_cases hAny : ∃ u∈U, triangleCount G u=2
    · obtain ⟨u,hu,htu⟩ := hAny
      have hUs : (∑ b∈U,(W b).card)≤1 := by
        have hBase := hWUB hu
        have hz : (∑ b∈U.erase u,(W b).card)=0 := by
          apply sum_eq_zero
          intro b hb
          have hbU := mem_of_mem_erase hb
          have hm := hTau (hUF hbU)
          have hNE : triangleCount G b ≠ 2 := by
            intro he
            exact (mem_erase.mp hb).1 (hTauInj (hUF hbU) (hUF hu) (he.trans htu.symm))
          have hW := hWUB hbU
          omega
        rw [←sum_erase_add _ _ hu,hz]
        omega
      have hMs : (∑ b∈M,(W b).card)≤5 := by
        by_cases hcl : M.card≤1
        · have hBound := sum_le_sum (fun b hb=>hW3 (hMF hb))
          simp only [sum_const,smul_eq_mul] at hBound
          omega
        · have hmc : M.card=2 := by omega
          obtain ⟨x,y,hxy,hXY⟩ := card_eq_two.mp hmc
          have hx : x∈M := hXY.symm ▸ mem_insert_self x {y}
          have hy : y∈M := hXY.symm ▸ mem_insert_of_mem (mem_singleton_self y)
          have hNE (b : V) (hb : b∈M) : triangleCount G b≠2 := by
            intro he
            have heq := hTauInj (hMF hb) (hUF hu) (he.trans htu.symm)
            exact disjoint_left.mp hMU hu (heq ▸ hb)
          have hx2 := hTau (hMF hx)
          have hy2 := hTau (hMF hy)
          have hn : triangleCount G x ≠ triangleCount G y :=
            fun he=>hxy (hTauInj (hMF hx) (hMF hy) he)
          have hBnd : 4≤triangleCount G x ∨ 4≤triangleCount G y := by
            have := hNE x hx
            have := hNE y hy
            omega
          rw [hXY,sum_pair hxy]
          rcases hBnd with hx4|hy4
          · exact (Nat.add_le_add (hW2 (hMF hx) hx4) (hW3 (hMF hy))).trans (by decide)
          · exact (Nat.add_le_add (hW3 (hMF hx)) (hW2 (hMF hy) hy4)).trans (by decide)
      omega
    · have hUs : (∑ b∈U,(W b).card)=0 := by
        apply sum_eq_zero
        intro b hb
        have hm := hTau (hUF hb)
        have hn : triangleCount G b≠2 := fun h=>hAny ⟨b,hb,h⟩
        have hw := hWUB hb
        omega
      have hm := sum_le_sum (fun b hb=>hW3 (hMF hb))
      simp only [sum_const,smul_eq_mul] at hm
      omega

  have hECard : E.card≤6 := by
    by_contra! hLarge
    have hED : 2≤(E\D).card := by
      rw [card_sdiff_of_subset hDS]
      omega
    obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp hED
    have hMiss (x : V) (hx : x∈E\D) : E.card - 3 ≤ ((E\cutNbrs G x).erase x).card := by
      obtain ⟨hxE,hxD⟩ := mem_sdiff.mp hx
      have hSmall : (cutNbrs G x∩A).card ≤ 2 := by
        by_contra! h
        exact hxD (mem_filter.mpr ⟨hES hxE,h⟩)
      have hCap := card_le_card (show E∩cutNbrs G x ⊆ cutNbrs G x∩A from by
        intro p hp
        exact mem_inter.mpr ⟨(mem_inter.mp hp).2,hES (mem_inter.mp hp).1⟩)
      have hSum := card_sdiff_add_card_inter E (cutNbrs G x)
      have hSelf : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
      rw [card_erase_of_mem hSelf]
      omega
    let Q : V → Finset (Finset V) := fun x => ((E\cutNbrs G x).erase x).image (fun u=>{x,u})
    have hQCard (x : V) (hx : x∈E\D) : E.card-3 ≤ (Q x).card := by
      apply (hMiss x hx).trans_eq
      symm
      apply card_image_of_injOn
      intro u hu r _ hEq
      change ({x,u} : Finset V) = {x,r} at hEq
      have he : u ∈ ({x,r} : Finset V) := by rw [←hEq]; simp
      rcases mem_insert.mp he with h|h
      · exact ((mem_erase.mp hu).1 h).elim
      · exact mem_singleton.mp h
    have hQSub (x : V) (hx : x∈E\D) : Q x⊆N := by
      intro T hT
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hT
      obtain ⟨hux,huS⟩ := mem_erase.mp hu
      obtain ⟨huE,huN⟩ := mem_sdiff.mp huS
      refine mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset (mem_sdiff.mp hx).1 (singleton_subset_iff.mpr huE),card_pair hux.symm⟩,?_⟩
      intro h
      exact huN (mem_cutNbrs.mpr (h (mem_insert_self x {u})
        (mem_insert_of_mem (mem_singleton_self u)) hux.symm))
    have hInt : (Q v∩Q w).card≤1 := by
      apply (card_le_card (t := {{v,w}}) ?_).trans_eq (card_singleton _)
      intro T hT
      obtain ⟨hTv,hTw⟩ := mem_inter.mp hT
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hTv
      obtain ⟨r,hr,hEq⟩ := mem_image.mp hTw
      have hWM : w ∈ ({v,u} : Finset V) := by rw [←hEq]; simp
      rcases mem_insert.mp hWM with he | he
      · exact (hvw he.symm).elim
      · simp [mem_singleton.mp he]
    have hU := card_le_card (union_subset (hQSub v hv) (hQSub w hw))
    have hSum := card_union_add_card_inter (Q v) (Q w)
    have hvQ := hQCard v hv
    have hwQ := hQCard w hw
    omega
  have hSmall (v : V) (hv : v∈A) (hnE : v∉E) : (cutNbrs G v∩A).card≤1 := by
    by_contra! hh
    exact hnE (mem_filter.mpr ⟨hv,hh⟩)
  have hEA : (adjacentPairFamily G A).card≤22 := by
    have hCharge := adjacentPairFamily_card_le_charged_edges G A E (A\E) hSmall
      (fun _ hA hNot _=>mem_sdiff.mpr ⟨hA,hNot⟩)
    rw [card_sdiff_of_subset hES,hA] at hCharge
    by_cases he : E.card≤5
    · have hcE := odd_edgePairs_card_le_choose G E
      change (adjacentPairFamily G E).card ≤ E.card.choose 2 at hcE
      have hf : E.card=0 ∨ E.card=1 ∨ E.card=2 ∨ E.card=3 ∨ E.card=4 ∨ E.card=5 := by omega
      have hBnd := hCharge.trans (Nat.add_le_add_left hcE (16-E.card))
      rcases hf with hf|hf|hf|hf|hf|hf <;> rw [hf] at hBnd
      all_goals exact hBnd.trans (by decide)
    · have he6 : E.card=6 := by omega
      have hED : 0 < (E\D).card := by rw [card_sdiff_of_subset hDS]; omega
      obtain ⟨u,hu⟩ := card_pos.mp hED
      obtain ⟨huE,huD⟩ := mem_sdiff.mp hu
      have hu2 : (cutNbrs G u∩A).card≤2 := by
        by_contra! h
        exact huD (mem_filter.mpr ⟨hES huE,h⟩)
      have hECharge := odd_edgePairs_charge_low_degree G E (E.erase u) (erase_subset _ _) 2
        (by
          intro v hv
          obtain ⟨hvE,hvNot⟩ := mem_sdiff.mp hv
          have hEq : v=u := by
            by_contra h
            exact hvNot (mem_erase.mpr ⟨h,hvE⟩)
          subst v
          apply le_trans (card_le_card ?_) hu2
          intro x hx
          exact mem_inter.mpr ⟨(mem_inter.mp hx).1,hES (mem_inter.mp hx).2⟩)
      rw [card_erase_of_mem huE] at hECharge
      rw [he6] at hECharge hCharge
      have hE12 : (adjacentPairFamily G E).card≤12 := hECharge.trans (by decide)
      omega
  have hMono {S T : Finset V} (hST : S⊆T) : adjacentPairFamily G S ⊆ adjacentPairFamily G T := by
    intro P hP
    obtain ⟨hPair,hC⟩ := mem_filter.mp hP
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hPair
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans hST,hCard⟩,hC⟩
  have hOutA (v : V) (hvA : v∈A) (hvE : v∉E) : triangleCount G v≤17 := by
    have hT := t33j_triangle_exact_opposite G A B v hvA 15 (hSmall v hvA hvE)
      (fun a _ _ => (card_le_card inter_subset_right).trans_eq hB)
    rw [hAB] at hT
    have hP := card_le_card (hMono (inter_subset_right : cutNbrs G v∩B ⊆ B))
    change (adjacentPairFamily G (cutNbrs G v ∩ B)).card ≤ (oddEdgePairs G B).card at hP
    rw [hEdges,card_singleton] at hP
    have hLo := t33j_triangle_low_sum_bound G H hl hZ hCover' v 1 (fun _=>le_rfl)
    omega
  have hOutB (v : V) (hvB : v∈B) (hvK : v∉K) : triangleCount G v≤23 := by
    have hd := hbNo hvB hvK
    have hT := t33j_triangle_exact_opposite G B A v hvB 0 (by rw [hd,card_empty]; decide)
      (fun a ha hAdj => (hvK (by rw [←hBE hvB ha hAdj]; exact mem_insert_self v {a})).elim)
    rw [hBA] at hT
    have hP := card_le_card (hMono (inter_subset_right : cutNbrs G v∩A ⊆ A))
    have hLo := t33j_triangle_low_sum_bound G H hl hZ hCover' v 1 (fun _=>le_rfl)
    omega
  let L := (A\E) ∪ (B\K)
  have hLS : L⊆H := union_subset (sdiff_subset.trans hAS) (sdiff_subset.trans hBS)
  have hLC : 23≤L.card := by
    change 23≤((A\E) ∪ (B\K)).card
    rw [card_union_of_disjoint (hDis.mono sdiff_subset sdiff_subset),
      card_sdiff_of_subset hES,card_sdiff_of_subset hKS,hA,hB,hK]
    omega
  have hs : L.image (triangleCount G) ⊆ Icc 2 23 := by
    intro n hn'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn'
    refine mem_Icc.mpr ⟨hMin v (hLS hv),?_⟩
    rcases mem_union.mp hv with ha|hb
    · exact (hOutA v (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2).trans (by decide)
    · exact hOutB v (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
  have hb := card_le_card hs
  rw [card_image_of_injOn (hInj.mono (fun _ h=>hLS h)),
    show (Icc 2 23 : Finset ℕ).card=22 by decide] at hb
  omega

#print axioms t33lo_clean_small_has_two_internal_edges
end Wowii384b.Kernel
