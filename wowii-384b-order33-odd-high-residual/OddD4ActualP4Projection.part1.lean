/- SPDX-License-Identifier: MIT -/

namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bound the edges of a fixed side with at most k exceptional vertices and
every other vertex having at most one fixed-side neighbor. -/
theorem odd_p4_fixed_edge_cap (G : SimpleGraph V) (S X : Finset V)
    (k : ℕ) (hX : X ⊆ S) (hk : X.card ≤ k) (hkS : k ≤ S.card)
    (hDeg : ∀ w ∈ S \ X, (cutNbrs G w∩S).card≤1) :
    (oddEdgePairs G S).card ≤ k.choose 2 + (S.card-k) := by
  classical
  have hdiff : k-X.card ≤ (S \ X).card := by rw [card_sdiff_of_subset hX]; omega
  obtain ⟨Y,hY,hYc⟩ := exists_subset_card_eq hdiff
  have hd : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro z hzX hzY
    exact (mem_sdiff.mp (hY hzY)).2 hzX
  have hZ : X∪Y ⊆ S := union_subset hX (hY.trans sdiff_subset)
  have hZc : (X∪Y).card=k := by rw [card_union_of_disjoint hd,hYc]; omega
  have h := odd_edgePairs_charge_low_degree G S (X∪Y) hZ 1 (by
    intro v hv
    exact hDeg v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,
      fun e => (mem_sdiff.mp hv).2 (mem_union_left _ e)⟩))
  simpa [hZc] using h

omit [Fintype V] in
private theorem odd_p4_edgePairs_mono (G : SimpleGraph V) {A B : Finset V}
    (h : A ⊆ B) : oddEdgePairs G A ⊆ oddEdgePairs G B := by
  intro e he
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := (odd_mem_edgePairs G A e).mp he
  exact (odd_mem_edgePairs G B _).mpr ⟨a,b,h ha,h hb,hab,rfl⟩

/-- Fixed-side hypotheses verified by a putative four-mobile path give a
contradiction by counting actual triangle incidences. This endpoint expects
the structural role inequalities, rather than assuming a realized path. -/
theorem odd_p4_fixed_frame_rank_impossible
    (G : SimpleGraph V) (P Q M XP XQ : Finset V)
    (hP : P.card = 13) (hQ : Q.card = 12) (hM : M.card = 4)
    (hPQ : Disjoint P Q) (hPM : Disjoint P M) (hQM : Disjoint Q M)
    (hXP : XP ⊆ P) (hXQ : XQ ⊆ Q) (hXPc : XP.card ≤ 2) (hXQc : XQ.card ≤ 1)
    (hmP : ∀ m ∈ M, (cutNbrs G m ∩ P).card ≤ 2)
    (hmQ : ∀ m ∈ M, (cutNbrs G m ∩ Q).card ≤ 1)
    (hmE : (oddEdgePairs G M).card ≤ 5)
    (hMτ : ∀ m ∈ M, triangleCount G m ≤ 5)
    (hRegP : ∀ w∈P\XP,
      ((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩M).card≤2) ∨
      ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩M).card≤1))
    (hRegQ : ∀ w∈Q\XQ, (cutNbrs G w∩Q).card=0 ∨
      ((cutNbrs G w∩Q).card≤1 ∧ (cutNbrs G w∩M).card=0))
    (hH : highVertices G = (P∪Q)∪M)
    (hHc : (highVertices G).card=29)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ w∈highVertices G, 2≤triangleCount G w)
    (hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1) : False := by
  classical
  have hEP : (oddEdgePairs G P).card ≤ 12 := by
    have h := odd_p4_fixed_edge_cap G P XP 2 hXP hXPc (by omega) (by
      intro w hw
      rcases hRegP w hw with h|h
      · omega
      · exact h.1)
    simpa [hP] using h
  have hEQ : (oddEdgePairs G Q).card ≤ 11 := by
    have h := odd_p4_fixed_edge_cap G Q XQ 1 hXQ hXQc (by omega) (by
      intro w hw
      rcases hRegQ w hw with h|h
      · omega
      · exact h.1)
    simpa [hQ] using h
  let NP (w : V) := cutNbrs G w∩P
  let NQ (w : V) := cutNbrs G w∩Q
  let NM (w : V) := cutNbrs G w∩M
  let L (w : V) := cutNbrs G w\highVertices G
  have hCoverP (w : V) : cutNbrs G w ⊆ ((NP w ∪ NM w) ∪ Q) ∪ L w := by
    intro z hz
    by_cases hh : z∈highVertices G
    · rw [hH] at hh
      rcases mem_union.mp hh with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz,hp⟩)))
        · exact mem_union_left _ (mem_union_right _ hq)
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz,hm⟩)))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,hh⟩)
  have hCoverQ (w : V) : cutNbrs G w ⊆ ((NQ w ∪ NM w) ∪ P) ∪ L w := by
    intro z hz
    by_cases hh : z∈highVertices G
    · rw [hH] at hh
      rcases mem_union.mp hh with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact mem_union_left _ (mem_union_right _ hp)
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz,hq⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz,hm⟩)))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,hh⟩)
  have hCapP (w : V) (hw : w ∈ P\XP) : triangleCount G w ≤ 26 := by
    have hwh : w∈highVertices G := hH.symm ▸ mem_union_left _ (mem_union_left _ (mem_sdiff.mp hw).1)
    have hD : Disjoint (NP w ∪ NM w) Q := disjoint_union_left.mpr
      ⟨hPQ.mono_left inter_subset_right,hQM.symm.mono_left inter_subset_right⟩
    have h := odd_triangle_count_high_partition_cap G w (NP w∪NM w) Q (L w) hD
      (hCoverP w) (hBudget w hwh)
    have hD' : Disjoint (NP w) (NM w) := hPM.mono inter_subset_right inter_subset_right
    rw [sum_union hD'] at h
    have hsum₁ : (∑ x∈NP w,(cutNbrs G x∩Q).card)≤(NP w).card*12 := by
      calc
        _ ≤ ∑ _x∈NP w,Q.card := sum_le_sum (fun _ _ => card_le_card inter_subset_right)
        _ = _ := by simp [hQ]
    have hsum₂ : (∑ x∈NM w,(cutNbrs G x∩Q).card)≤(NM w).card := by
      calc
        _ ≤ ∑ _x∈NM w,1 := sum_le_sum (fun x hx=> hmQ x (mem_inter.mp hx).2)
        _ = _ := by simp
    have hRole : (NP w).card≤1 ∧ (NP w).card+(NM w).card≤2 ∧
        (NP w).card*12+(NM w).card≤13 := by
      rcases hRegP w hw with hh|hh
      · change (NP w).card=0 ∧ (NM w).card≤2 at hh
        omega
      · change (NP w).card≤1 ∧ (NM w).card≤1 at hh
        omega
    have hsmall : (NP w∪NM w).card≤2 := by rw [card_union_of_disjoint hD']; exact hRole.2.1
    have he : (oddEdgePairs G (NP w∪NM w)).card≤1 :=
      (odd_edgePairs_card_le_choose G _).trans ((Nat.choose_le_choose 2 hsmall).trans_eq (by decide))
    omega
  have hCapQ (w : V) (hw : w ∈ Q\XQ) : triangleCount G w ≤ 26 := by
    have hwh : w∈highVertices G := hH.symm ▸ mem_union_left _ (mem_union_right _ (mem_sdiff.mp hw).1)
    have hD : Disjoint (NQ w ∪ NM w) P := disjoint_union_left.mpr
      ⟨hPQ.symm.mono_left inter_subset_right,hPM.symm.mono_left inter_subset_right⟩
    have h := odd_triangle_count_high_partition_cap G w (NQ w∪NM w) P (L w) hD
      (hCoverQ w) (hBudget w hwh)
    rcases hRegQ w hw with hZero|hOne
    · change (NQ w).card = 0 at hZero
      have hEmpty : NQ w = ∅ := card_eq_zero.mp hZero
      rw [hEmpty, empty_union] at h
      have hE : (oddEdgePairs G (NM w)).card≤5 :=
        (card_le_card (odd_p4_edgePairs_mono G inter_subset_right)).trans hmE
      have hsum : (∑ x∈NM w,(cutNbrs G x∩P).card)≤8 := by
        calc
          _ ≤ ∑ _x∈NM w,2 := sum_le_sum (fun x hx=> hmP x (mem_inter.mp hx).2)
          _ = (NM w).card*2 := by simp
          _ ≤ 8 := by
            have hc := card_le_card (show NM w ⊆ M from inter_subset_right)
            rw [hM] at hc
            omega
      omega
    · change (NQ w).card ≤ 1 ∧ (NM w).card=0 at hOne
      have hEmpty : NM w = ∅ := card_eq_zero.mp hOne.2
      rw [hEmpty, union_empty] at h
      have hE : (oddEdgePairs G (NQ w)).card=0 := Nat.eq_zero_of_le_zero
        ((odd_edgePairs_card_le_choose G _).trans_eq (Nat.choose_eq_zero_of_lt (by omega)))
      have hsum : (∑ x∈NQ w,(cutNbrs G x∩P).card)≤13 := by
        calc
          _ ≤ ∑ _x∈NQ w,P.card := sum_le_sum (fun _ _ => card_le_card inter_subset_right)
          _ = (NQ w).card*13 := by simp [hP]
          _ ≤ 13 := by omega
      omega
  have hHeavySub : (highVertices G).filter (fun w => 26 < triangleCount G w) ⊆ XP∪XQ := by
    intro w hw
    obtain ⟨hwH,hτ⟩ := mem_filter.mp hw
    rw [hH] at hwH
    rcases mem_union.mp hwH with hpq|hm
    · rcases mem_union.mp hpq with hp|hq
      · by_cases e : w∈XP
        · exact mem_union_left _ e
        · exact (Nat.not_lt_of_ge (hCapP w (mem_sdiff.mpr ⟨hp,e⟩)) hτ).elim
      · by_cases e : w∈XQ
        · exact mem_union_right _ e
        · exact (Nat.not_lt_of_ge (hCapQ w (mem_sdiff.mpr ⟨hq,e⟩)) hτ).elim
    · have h := hMτ w hm
      omega
  have hK : (XP∪XQ).card ≤ 3 := (card_union_le _ _).trans (by omega)
  have h := odd_distinct_high_heavy_card (highVertices G) (triangleCount G) 26 hInj hMin
  rw [hHc] at h
  exact (by decide : ¬ (29-(26-1) ≤ 3)) (h.trans ((card_le_card hHeavySub).trans hK))

#print axioms odd_p4_fixed_frame_rank_impossible
/-- Fixed-P role forced by the two singleton states of the four-mobile path. -/
theorem odd_p4_p_role (R : Finset (Fin 4)) (d : ℕ)
    (h₁ : (0 ∉ R ∧ 2 ∉ R) → d + (if 1 ∈ R then 1 else 0) ≤ 1)
    (h₂ : (1 ∉ R ∧ 3 ∉ R) → d + (if 2 ∈ R then 1 else 0) ≤ 1)
    (h : (0 ∉ R ∧ 2 ∉ R) ∨ (1 ∉ R ∧ 3 ∉ R)) :
    (d = 0 ∧ R.card ≤ 2) ∨ (d ≤ 1 ∧ R.card ≤ 1) := by
  rcases h with h | h
  · have hc := h₁ h
    have hs : R ⊆ ({1,3} : Finset (Fin 4)) := by
      intro j hj
      fin_cases j <;> simp_all
    have hcard : R.card ≤ 2 := (card_le_card hs).trans_eq (by decide)
    by_cases hd : d = 0
    · exact Or.inl ⟨hd,hcard⟩
    right
    have hn : 1 ∉ R := by intro h1; simp [h1] at hc; omega
    simp [hn] at hc
    have hs' : R ⊆ ({3} : Finset (Fin 4)) := by
      intro j hj
      fin_cases j <;> simp_all
    exact ⟨hc,(card_le_card hs').trans_eq (by decide)⟩
  · have hc := h₂ h
    have hs : R ⊆ ({0,2} : Finset (Fin 4)) := by
      intro j hj
      fin_cases j <;> simp_all
    have hcard : R.card ≤ 2 := (card_le_card hs).trans_eq (by decide)
    by_cases hd : d = 0
    · exact Or.inl ⟨hd,hcard⟩
    right
    have hn : 2 ∉ R := by intro h2; simp [h2] at hc; omega
    simp [hn] at hc
    have hs' : R ⊆ ({0} : Finset (Fin 4)) := by
      intro j hj
      fin_cases j <;> simp_all
    exact ⟨hc,(card_le_card hs').trans_eq (by decide)⟩

/-- Fixed-Q role forced by the three pair states of the four-mobile path. -/
theorem odd_p4_q_role (R : Finset (Fin 4)) (d : ℕ)
    (h₀₁ : 0 ∉ R → d + (({2,3} : Finset (Fin 4)) ∩ R).card ≤ 1)
    (h₁₂ : (1 ∉ R ∧ 2 ∉ R) → d + (({0,3} : Finset (Fin 4)) ∩ R).card ≤ 1)
    (h₂₃ : 3 ∉ R → d + (({0,1} : Finset (Fin 4)) ∩ R).card ≤ 1)
    (h : 0 ∉ R ∨ (1 ∉ R ∧ 2 ∉ R) ∨ 3 ∉ R) :
    d ≤ 1 ∧ (d = 0 ∨ R.card = 0) := by
  have hle : d ≤ 1 := by
    rcases h with h | h | h
    · have hh := h₀₁ h; omega
    · have hh := h₁₂ h; omega
    · have hh := h₂₃ h; omega
  refine ⟨hle,?_⟩
  by_cases h0 : 0 ∈ R
  · by_cases h3 : 3 ∈ R
    · have hn : 1 ∉ R ∧ 2 ∉ R := by simpa [h0,h3] using h
      have hh := h₁₂ hn
      have hp : 0 < (({0,3} : Finset (Fin 4)) ∩ R).card :=
        card_pos.mpr ⟨0,mem_inter.mpr ⟨by decide,h0⟩⟩
      exact Or.inl (by omega)
    · have hh := h₂₃ h3
      have hp : 0 < (({0,1} : Finset (Fin 4)) ∩ R).card :=
        card_pos.mpr ⟨0,mem_inter.mpr ⟨by decide,h0⟩⟩
      exact Or.inl (by omega)
  · by_cases h3 : 3 ∈ R
    · have hh := h₀₁ h0
      have hp : 0 < (({2,3} : Finset (Fin 4)) ∩ R).card :=
        card_pos.mpr ⟨3,mem_inter.mpr ⟨by decide,h3⟩⟩
      exact Or.inl (by omega)
    · by_cases h1 : 1 ∈ R
      · have hh := h₂₃ h3
        have hp : 0 < (({0,1} : Finset (Fin 4)) ∩ R).card :=
          card_pos.mpr ⟨1,mem_inter.mpr ⟨by decide,h1⟩⟩
        exact Or.inl (by omega)
      · by_cases h2 : 2 ∈ R
        · have hh := h₀₁ h0
          have hp : 0 < (({2,3} : Finset (Fin 4)) ∩ R).card :=
            card_pos.mpr ⟨2,mem_inter.mpr ⟨by decide,h2⟩⟩
          exact Or.inl (by omega)
        · right
          refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
          intro j
          fin_cases j <;> simp_all
/-- If three fixed sites hit a pair whose incidences sum to three,
those two mobile neighbors have no common fixed site anywhere. -/
theorem odd_p4_saturated_pair_disjoint {α : Type*} [DecidableEq α]
    {X A B : Finset α} (hc : 3 ≤ X.card) (hX : X ⊆ A ∪ B)
    (hAB : A.card + B.card ≤ 3) : Disjoint A B := by
  have hu := card_le_card hX
  have he := card_union_add_card_inter A B
  have hz : (A ∩ B).card = 0 := by omega
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)

/-- Degree-four local triangle cap: split a tie's actual neighbors into mobile
neighbors U and fixed neighbors F. If there is no edge within U, count
triangles by their number of mobile corners. -/
theorem odd_p4_local_triangle_cap (G : SimpleGraph V) (v : V)
    (U F : Finset V) (hUF : Disjoint U F)
    (hN : cutNbrs G v = U ∪ F) (hU : (oddEdgePairs G U).card = 0)
    (b c : ℕ) (hF : F.card.choose 2 ≤ b)
    (hCross : (∑ w ∈ U, (cutNbrs G w ∩ F).card) ≤ c) :
    triangleCount G v ≤ b+c := by
  rw [odd_triangleCount_eq_edgePairs,hN,odd_edgePairs_card_union _ _ _ hUF,hU]
  have h := odd_edgePairs_card_le_choose G F
  omega
/-- A small-side vertex avoiding every exactly-two outside row of a
large omit set has at most one neighbor in any disjoint same-side pool. -/
theorem odd_p4_avoid_fragiles_small_internal_le_one (G : SimpleGraph V)
    (A S : Finset V) (hAS : Disjoint A S) (hA : CanOmit G A)
    (hF : Fails G) (hAc : A.card + 1 = ((countSet G).card+1)/2)
    {w : V} (hw : w ∈ S)
    (hAvoid : ∀ v ∈ A, ((cutNbrs G v) \ A).card = 2 → ¬G.Adj v w) :
    (cutNbrs G w ∩ S).card ≤ 1 := by
  by_contra hN
  have hwA : w ∉ A := fun he => Finset.disjoint_left.mp hAS he hw
  apply hF
  refine ⟨insert w A,?_ ,by rw [card_insert_of_notMem hwA,hAc]⟩
  intro v hv
  rcases mem_insert.mp hv with rfl | hvA
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1 < (cutNbrs G v ∩ S).card)
    obtain ⟨hxN,hxS⟩ := mem_inter.mp hx
    obtain ⟨hyN,hyS⟩ := mem_inter.mp hy
    have hxa := mem_cutNbrs.mp hxN
    have hya := mem_cutNbrs.mp hyN
    exact ⟨x,y,fun he => (mem_insert.mp he).elim hxa.ne.symm
      (fun hxA => Finset.disjoint_left.mp hAS hxA hxS),
      fun he => (mem_insert.mp he).elim hya.ne.symm
      (fun hyA => Finset.disjoint_left.mp hAS hyA hyS), hxy,hxa,hya⟩
  · obtain ⟨x,y,hx,hy,hxy,hxa,hya⟩ := hA v hvA
    let N := cutNbrs G v \ A
    have hLower : 2 ≤ N.card := one_lt_card.mpr ⟨x,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hxa,hx⟩,
      y,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hya,hy⟩,hxy⟩
    have hLeft : 1 < (N.erase w).card := by
      by_cases h : w ∈ N
      · have hm := mem_sdiff.mp h
        have hn2 : N.card ≠ 2 := fun he => hAvoid v hvA he (mem_cutNbrs.mp hm.1)
        rw [card_erase_of_mem h]
        omega
      · rw [erase_eq_of_notMem h]
        omega
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hLeft
    have huse (z : V) (hz : z ∈ N.erase w) : z ∉ insert w A ∧ G.Adj v z := by
      obtain ⟨hzw,hzN⟩ := mem_erase.mp hz
      obtain ⟨hzAdj,hzA⟩ := mem_sdiff.mp hzN
      exact ⟨fun hh => (mem_insert.mp hh).elim hzw hzA,mem_cutNbrs.mp hzAdj⟩
    exact ⟨a,b,(huse a ha).1,(huse b hb).1,hab,(huse a ha).2,(huse b hb).2⟩
/-- Four-mobile P-incidence saturation bounds the triangle count of each
site by four, using the site-specific same-tie-pair neighbor z. -/
theorem odd_p4_saturated_mobile_triangle_le_four
    (G : SimpleGraph V) (v z : V) (U Pn Qn : Finset V)
    (hz : z ∈ U) (hUP : Disjoint U Pn) (hUQ : Disjoint U Qn)
    (hPQ : Disjoint Pn Qn) (hN : cutNbrs G v = U ∪ (Pn ∪ Qn))
    (hU : (oddEdgePairs G U).card = 0)
    (hNoP : Disjoint (cutNbrs G z) Pn) (hQ : Qn.card = 1)
    (hKind : (U.card = 1 ∧ Pn.card = 2) ∨ (U.card = 2 ∧ Pn.card = 1)) :
    triangleCount G v ≤ 4 := by
  classical
  let F := Pn ∪ Qn
  have hUF : Disjoint U F := disjoint_union_right.mpr ⟨hUP,hUQ⟩
  have hFc : F.card=Pn.card+1 := by
    change (Pn∪Qn).card = _
    rw [card_union_of_disjoint hPQ,hQ]
  have hZ : (cutNbrs G z∩F).card ≤ 1 := by
    have hSub : cutNbrs G z∩F ⊆ Qn := by
      intro x hx
      obtain ⟨hn,hf⟩ := mem_inter.mp hx
      exact (mem_union.mp hf).resolve_left (Finset.disjoint_left.mp hNoP hn)
    exact (card_le_card hSub).trans_eq hQ
  have hSumZ := sum_erase_add (s:=U) (a:=z)
    (f:=fun w => (cutNbrs G w ∩ F).card) hz
  have hO : (∑ w∈U.erase z,(cutNbrs G w∩F).card)≤(U.card-1)*F.card := by
    calc
      _ ≤ ∑ _w∈U.erase z,F.card := sum_le_sum (fun _ _=>card_le_card inter_subset_right)
      _ = _ := by simp [card_erase_of_mem hz]
  rcases hKind with ⟨hu,hp⟩|⟨hu,hp⟩
  · have hf : F.card=3 := by omega
    have hB : F.card.choose 2 ≤ 3 := by rw [hf]; decide
    have hC : (∑ w∈U,(cutNbrs G w∩F).card)≤1 := by
      rw [hu] at hO
      rw [Nat.sub_self,Nat.zero_mul] at hO
      omega
    exact odd_p4_local_triangle_cap G v U F hUF hN hU 3 1 hB hC
  · have hf : F.card=2 := by omega
    have hB : F.card.choose 2 ≤ 1 := by rw [hf]; decide
    have hC : (∑ w∈U,(cutNbrs G w∩F).card)≤3 := by
      simp [hu,hf] at hO
      omega
    exact odd_p4_local_triangle_cap G v U F hUF hN hU 1 3 hB hC
/-- Mobile neighbor indices in the fixed labelling of the projected P4. -/
def oddP4MobileNbrs (i : Fin 4) : Finset (Fin 4) :=
  if i=0 then {2} else if i=1 then {2,3} else if i=2 then {0,1} else {1}

/-- A true neighbor in the same pair of tied insertions at a singleton state. -/
def oddP4TieMate (i : Fin 4) : Fin 4 :=
  if i=0 then 2 else if i=1 then 3 else if i=2 then 0 else 1

private theorem odd_p4_mate_mem (i : Fin 4) :
    oddP4TieMate i ∈ oddP4MobileNbrs i := by
  fin_cases i <;> decide

private theorem odd_p4_mobile_nbrs_role (i : Fin 4) :
    ((oddP4MobileNbrs i).card=1 ∧ (if i=0 ∨ i=3 then 2 else 1)=2) ∨
    ((oddP4MobileNbrs i).card=2 ∧ (if i=0 ∨ i=3 then 2 else 1)=1) := by
  fin_cases i <;> decide

private theorem odd_p4_mobile_nbrs_nonadj (i j k : Fin 4)
    (hj : j ∈ oddP4MobileNbrs i) (hk : k ∈ oddP4MobileNbrs i) :
    k ∉ oddP4MobileNbrs j := by
  revert hj hk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- At most two fixed P sites hit both pairs of tied insertions. The graph
input is the exact four-site mobile adjacency and fixed incidence profile,
not the exceptional cardinality inequality. -/
theorem odd_p4_fixed_p_exception_cap (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V)
    (m : Fin 4 ↪ V) (hPQ : Disjoint P Q)
    (hPM : Disjoint P (Finset.univ.map m)) (hQM : Disjoint Q (Finset.univ.map m))
    (hNbrM : ∀ i, cutNbrs G (m i) ∩ Finset.univ.map m = (oddP4MobileNbrs i).map m)
    (hNbrP : ∀ i, (cutNbrs G (m i)∩P).card = if i=0 ∨ i=3 then 2 else 1)
    (hNbrQ : ∀ i, (cutNbrs G (m i)∩Q).card = 1)
    (hNbrAll : ∀ i, cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hMin : ∀ i, 2 ≤ triangleCount G (m i))
    (hInj : Function.Injective (fun i => triangleCount G (m i))) :
    ((P.filter (fun w => G.Adj w (m 0) ∨ G.Adj w (m 2))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 3))).card ≤ 2 := by
  classical
  let M := Finset.univ.map m
  let Pn (i : Fin 4) := cutNbrs G (m i)∩P
  let Qn (i : Fin 4) := cutNbrs G (m i)∩Q
  let U (i : Fin 4) := (oddP4MobileNbrs i).map m
  let X := (P.filter (fun w => G.Adj w (m 0) ∨ G.Adj w (m 2))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 3))
  change X.card ≤ 2
  by_contra hX
  have hX3 : 3 ≤ X.card := by omega
  have hX02 : X ⊆ Pn 0∪Pn 2 := by
    intro w hw
    obtain ⟨hwP,ha⟩ := mem_filter.mp (mem_filter.mp hw).1
    exact ha.elim (fun h => mem_union_left _ (mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwP⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwP⟩))
  have hX13 : X ⊆ Pn 1∪Pn 3 := by
    intro w hw
    obtain ⟨hf,ha⟩ := mem_filter.mp hw
    have hwP := (mem_filter.mp hf).1
    exact ha.elim (fun h => mem_union_left _ (mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwP⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwP⟩))
  have hCards (i : Fin 4) : (Pn i).card = if i=0 ∨ i=3 then 2 else 1 := hNbrP i
  have h02 := odd_p4_saturated_pair_disjoint hX3 hX02 (by simp [hCards])
  have h13 := odd_p4_saturated_pair_disjoint hX3 hX13 (by simp [hCards])
  have hPair (i : Fin 4) : Disjoint (Pn (oddP4TieMate i)) (Pn i) := by
    fin_cases i
    · exact h02.symm
    · exact h13.symm
    · exact h02
    · exact h13
  have hCap (i : Fin 4) : triangleCount G (m i) ≤ 4 := by
    have hUM : U i ⊆ M := map_subset_map.mpr (subset_univ _)
    have hUzero : (oddEdgePairs G (U i)).card=0 := by
      apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro e he
      obtain ⟨a,b,ha,hb,hab,_⟩ := (odd_mem_edgePairs G _ _).mp he
      obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hb
      have hK : m k ∈ U j := by
        change m k ∈ (oddP4MobileNbrs j).map m
        rw [← hNbrM j]
        exact mem_inter.mpr ⟨mem_cutNbrs.mpr hab,mem_map.mpr ⟨k,mem_univ _,rfl⟩⟩
      obtain ⟨k',hk',he⟩ := mem_map.mp hK
      exact odd_p4_mobile_nbrs_nonadj i j k hj hk (m.injective he ▸ hk')
    have hN : cutNbrs G (m i) = U i ∪ (Pn i∪Qn i) := by
      change cutNbrs G (m i) = (oddP4MobileNbrs i).map m ∪ (Pn i∪Qn i)
      rw [←hNbrM i]
      ext v
      simp only [Pn,Qn,mem_union,mem_inter]
      constructor
      · intro hv
        rcases mem_union.mp (hNbrAll i hv) with h|h
        · rcases mem_union.mp h with hp|hq
          · exact Or.inr (Or.inl ⟨hv,hp⟩)
          · exact Or.inr (Or.inr ⟨hv,hq⟩)
        · exact Or.inl ⟨hv,h⟩
      · rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> exact h
    have hNoP : Disjoint (cutNbrs G (m (oddP4TieMate i))) (Pn i) :=
      Finset.disjoint_left.mpr (by
        intro v hv hw
        exact Finset.disjoint_left.mp (hPair i) (mem_inter.mpr ⟨hv,(mem_inter.mp hw).2⟩) hw)
    have hz : m (oddP4TieMate i) ∈ U i :=
      mem_map.mpr ⟨_, odd_p4_mate_mem i,rfl⟩
    apply odd_p4_saturated_mobile_triangle_le_four G (m i) _ (U i) (Pn i) (Qn i)
      hz (hPM.symm.mono hUM inter_subset_right) (hQM.symm.mono hUM inter_subset_right)
      (hPQ.mono inter_subset_right inter_subset_right) hN hUzero hNoP (hNbrQ i)
    simpa only [U,card_map,hCards] using odd_p4_mobile_nbrs_role i
  let I := (Finset.univ : Finset (Fin 4)).image (fun i => triangleCount G (m i))
  have hI : I.card=4 := by
    change (Finset.univ.image (fun i => triangleCount G (m i))).card=4
    rw [card_image_of_injective _ hInj]
    decide
  have hIS : I ⊆ Finset.Icc 2 4 := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨hMin i,hCap i⟩
  have h := card_le_card hIS
  have he : (Finset.Icc 2 4).card = 3 := by decide
  omega
/-- Degree-four sites joined by an edge cannot hit the six-triangle
saturation unless their triangle counts coincide. -/
theorem odd_p4_degree_four_adj_triangle_ne_le_five (G : SimpleGraph V)
    {v w : V} (hvw : G.Adj v w)
    (hv : (cutNbrs G v).card=4) (hw : (cutNbrs G w).card=4)
    (hne : triangleCount G v ≠ triangleCount G w) : triangleCount G v ≤ 5 := by
  classical
  let N := cutNbrs G v
  have hNc : N.card=4 := hv
  have hct : triangleCount G v = (oddEdgePairs G N).card := odd_triangleCount_eq_edgePairs G v
  by_contra hBad
  have hEq : oddEdgePairs G N = N.powersetCard 2 := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change (N.powersetCard 2).card ≤ (oddEdgePairs G N).card
    rw [card_powersetCard,hNc,←hct]
    change 6 ≤ triangleCount G v
    omega
  have hClique (a b : V) (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) : G.Adj a b := by
    have hPair : ({a,b} : Finset V)∈N.powersetCard 2 := by
      exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩,
        by simp [hab]⟩
    rw [←hEq] at hPair
    exact (mem_filter.mp hPair).2 (by simp) (by simp) hab
  have hwN : w∈N := mem_cutNbrs.mpr hvw
  have hsub : insert v (N.erase w) ⊆ cutNbrs G w := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_cutNbrs.mpr hvw.symm
    · obtain ⟨hne',hxN⟩ := mem_erase.mp hx
      exact mem_cutNbrs.mpr (hClique w x hwN hxN hne'.symm)
  have hvN : v∉N := fun h => (mem_cutNbrs.mp h).ne rfl
  have hcard : (insert v (N.erase w)).card=4 := by
    rw [card_insert_of_notMem (fun h=>hvN (mem_erase.mp h).2),card_erase_of_mem hwN,hNc]
  have hSet := eq_of_subset_of_card_le hsub (by rw [hw,hcard])
  apply hne
  apply odd_closed_twins_triangleCount G v w hvw.ne
  intro x hxv hxw
  rw [←mem_cutNbrs,←mem_cutNbrs,←hSet,mem_insert,mem_erase]
  simp [hxv,hxw,N]
private theorem odd_p4_card_nbr_fixed_and_mobile
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : Fin 4 ↪ V)
    (S : Finset V) (T : Finset (Fin 4))
    (hSM : Disjoint S (Finset.univ.map m)) (w : V) :
    (cutNbrs G w ∩ (S ∪ T.map m)).card = (cutNbrs G w∩S).card +
      (T ∩ Finset.univ.filter (fun i => G.Adj w (m i))).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    (hSM.mono inter_subset_right (inter_subset_right.trans
      (map_subset_map.mpr (subset_univ _))))]
  congr 1
  rw [←Finset.card_map m]
  congr 1
  ext v
  simp only [mem_inter,mem_map,mem_filter,mem_univ,true_and,mem_cutNbrs]
  constructor
  · rintro ⟨ha,i,hi,rfl⟩
    exact ⟨i,⟨hi,ha⟩,rfl⟩
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨ha,i,hi,rfl⟩

private theorem odd_p4_fixed_mobile_role_data
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : Fin 4 ↪ V)
    (P Q : Finset V) (hPM : Disjoint P (Finset.univ.map m))
    (hQM : Disjoint Q (Finset.univ.map m))
    (hP1 : ∀ w∈P, ¬G.Adj w (m 0) → ¬G.Adj w (m 2) →
      (cutNbrs G w∩(P∪({1} : Finset (Fin 4)).map m)).card≤1)
    (hP2 : ∀ w∈P, ¬G.Adj w (m 1) → ¬G.Adj w (m 3) →
      (cutNbrs G w∩(P∪({2} : Finset (Fin 4)).map m)).card≤1)
    (hQ01 : ∀ w∈Q, ¬G.Adj w (m 0) →
      (cutNbrs G w∩(Q∪({2,3} : Finset (Fin 4)).map m)).card≤1)
    (hQ12 : ∀ w∈Q, ¬G.Adj w (m 1) → ¬G.Adj w (m 2) →
      (cutNbrs G w∩(Q∪({0,3} : Finset (Fin 4)).map m)).card≤1)
    (hQ23 : ∀ w∈Q, ¬G.Adj w (m 3) →
      (cutNbrs G w∩(Q∪({0,1} : Finset (Fin 4)).map m)).card≤1) :
    let XP := (P.filter (fun w => G.Adj w (m 0) ∨ G.Adj w (m 2))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 3))
    let XQ := (Q.filter (fun w => G.Adj w (m 0) ∧ G.Adj w (m 3))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 2))
    (∀ w∈P\XP, ((cutNbrs G w∩P).card=0 ∧ (cutNbrs G w∩Finset.univ.map m).card≤2) ∨
      ((cutNbrs G w∩P).card≤1 ∧ (cutNbrs G w∩Finset.univ.map m).card≤1)) ∧
    (∀ w∈Q\XQ, (cutNbrs G w∩Q).card=0 ∨
      ((cutNbrs G w∩Q).card≤1 ∧ (cutNbrs G w∩Finset.univ.map m).card=0)) := by
  let R (w : V) := Finset.univ.filter (fun i => G.Adj w (m i))
  have hRm (w : V) : (cutNbrs G w∩Finset.univ.map m).card = (R w).card := by
    simpa only [empty_union,inter_empty,card_empty,zero_add,univ_inter,R] using
      odd_p4_card_nbr_fixed_and_mobile G m ∅ Finset.univ (by simp) w
  let XP := (P.filter (fun w => G.Adj w (m 0) ∨ G.Adj w (m 2))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 3))
  let XQ := (Q.filter (fun w => G.Adj w (m 0) ∧ G.Adj w (m 3))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 2))
  change (∀ w∈P\XP, _) ∧ (∀ w∈Q\XQ, _)
  constructor
  · intro w hw
    obtain ⟨hwP,hwX⟩ := mem_sdiff.mp hw
    rw [hRm w]
    apply odd_p4_p_role (R w)
    · rintro ⟨h0,h2⟩
      have h := hP1 w hwP (by simpa [R] using h0) (by simpa [R] using h2)
      rw [odd_p4_card_nbr_fixed_and_mobile G m P _ hPM] at h
      change (cutNbrs G w∩P).card + (({1} : Finset (Fin 4))∩R w).card≤1 at h
      by_cases he : 1 ∈ R w <;> simpa [singleton_inter,he] using h
    · rintro ⟨h1,h3⟩
      have h := hP2 w hwP (by simpa [R] using h1) (by simpa [R] using h3)
      rw [odd_p4_card_nbr_fixed_and_mobile G m P _ hPM] at h
      change (cutNbrs G w∩P).card + (({2} : Finset (Fin 4))∩R w).card≤1 at h
      by_cases he : 2 ∈ R w <;> simpa [singleton_inter,he] using h
    · simp only [XP,mem_filter,hwP,true_and,not_and_or,not_or] at hwX
      simpa [R] using hwX
  · intro w hw
    obtain ⟨hwQ,hwX⟩ := mem_sdiff.mp hw
    rw [hRm w]
    have h := odd_p4_q_role (R w) ((cutNbrs G w∩Q).card)
      (fun hn => by
        have h := hQ01 w hwQ (by simpa [R] using hn)
        rw [odd_p4_card_nbr_fixed_and_mobile G m Q _ hQM] at h
        exact h)
      (fun ⟨h1,h2⟩ => by
        have h := hQ12 w hwQ (by simpa [R] using h1) (by simpa [R] using h2)
        rw [odd_p4_card_nbr_fixed_and_mobile G m Q _ hQM] at h
        exact h)
      (fun hn => by
        have h := hQ23 w hwQ (by simpa [R] using hn)
        rw [odd_p4_card_nbr_fixed_and_mobile G m Q _ hQM] at h
        exact h)
      (by
        simp only [XQ,mem_filter,hwQ,true_and,not_and_or,not_or] at hwX
        simpa [R,or_assoc,or_left_comm,or_comm] using hwX)
    exact h.2.elim Or.inl (fun h0 => Or.inr ⟨h.1,h0⟩)
/-- Excludes the exact graph profile of the five projected P4 cuts once their
small-side same-color capacities are available. No bound on exceptional
counts, mobile triangle values, or global fixed triangle ranks is assumed. -/
theorem odd_p4_projected_profile_cap_impossible
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (hP : P.card=13) (hQ : Q.card=12) (hPQ : Disjoint P Q)
    (hPM : Disjoint P (Finset.univ.map m)) (hQM : Disjoint Q (Finset.univ.map m))
    (hNbrM : ∀ i, cutNbrs G (m i) ∩ Finset.univ.map m = (oddP4MobileNbrs i).map m)
    (hNbrP : ∀ i, (cutNbrs G (m i)∩P).card = if i=0 ∨ i=3 then 2 else 1)
    (hNbrQ : ∀ i, (cutNbrs G (m i)∩Q).card = 1)
    (hNbrAll : ∀ i, cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hDegree : ∀ i, (cutNbrs G (m i)).card=4)
    (hH : highVertices G = (P∪Q)∪Finset.univ.map m)
    (hHc : (highVertices G).card=29)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ w∈highVertices G, 2≤triangleCount G w)
    (hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1)
    (hP1 : ∀ w∈P, ¬G.Adj w (m 0) → ¬G.Adj w (m 2) →
      (cutNbrs G w∩(P∪({1} : Finset (Fin 4)).map m)).card≤1)
    (hP2 : ∀ w∈P, ¬G.Adj w (m 1) → ¬G.Adj w (m 3) →
      (cutNbrs G w∩(P∪({2} : Finset (Fin 4)).map m)).card≤1)
    (hQ01 : ∀ w∈Q, ¬G.Adj w (m 0) →
      (cutNbrs G w∩(Q∪({2,3} : Finset (Fin 4)).map m)).card≤1)
    (hQ12 : ∀ w∈Q, ¬G.Adj w (m 1) → ¬G.Adj w (m 2) →
      (cutNbrs G w∩(Q∪({0,3} : Finset (Fin 4)).map m)).card≤1)
    (hQ23 : ∀ w∈Q, ¬G.Adj w (m 3) →
      (cutNbrs G w∩(Q∪({0,1} : Finset (Fin 4)).map m)).card≤1) : False := by
  classical
  let M := Finset.univ.map m
  let XP := (P.filter (fun w => G.Adj w (m 0) ∨ G.Adj w (m 2))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 3))
  let XQ := (Q.filter (fun w => G.Adj w (m 0) ∧ G.Adj w (m 3))).filter
      (fun w => G.Adj w (m 1) ∨ G.Adj w (m 2))
  have hmM (i : Fin 4) : m i ∈ M := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hmH (i : Fin 4) : m i ∈ highVertices G := hH.symm ▸ mem_union_right _ (hmM i)
  have hMc : M.card=4 := by
    change (Finset.univ.map m).card=4
    rw [card_map]
    decide
  have hXP : XP ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
  have hXQ : XQ ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
  have hXPc : XP.card≤2 := odd_p4_fixed_p_exception_cap G P Q m hPQ hPM hQM
    hNbrM hNbrP hNbrQ hNbrAll (fun i=>hMin _ (hmH i))
    (fun {i j} h => m.injective (hInj (hmH i) (hmH j) h))
  have hXQc : XQ.card≤1 := by
    have hs : XQ ⊆ cutNbrs G (m 0) ∩ Q := by
      intro w hw
      obtain ⟨hQ,ha⟩ := mem_filter.mp (mem_filter.mp hw).1
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr ha.1.symm,hQ⟩
    exact (card_le_card hs).trans_eq (hNbrQ 0)
  have hmP (v : V) (hv : v∈M) : (cutNbrs G v∩P).card≤2 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    rw [hNbrP i]
    split <;> decide
  have hmQ (v : V) (hv : v∈M) : (cutNbrs G v∩Q).card≤1 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    rw [hNbrQ i]
  have hmE : (oddEdgePairs G M).card≤5 := by
    have hsub : oddEdgePairs G M ⊆ M.powersetCard 2 := filter_subset _ _
    have h01 : m (0 : Fin 4) ≠ m (1 : Fin 4) := fun he => (by decide : (0 : Fin 4) ≠ 1) (m.injective he)
    have hn : ¬G.Adj (m 0) (m 1) := by
      intro he
      have hj : m (1 : Fin 4)∈cutNbrs G (m 0)∩Finset.univ.map m :=
        mem_inter.mpr ⟨mem_cutNbrs.mpr he,hmM 1⟩
      rw [hNbrM 0] at hj
      obtain ⟨k,hk,he'⟩ := mem_map.mp hj
      exact (by decide : (1 : Fin 4) ∉ oddP4MobileNbrs 0) (m.injective he' ▸ hk)
    have hne : oddEdgePairs G M ≠ M.powersetCard 2 := by
      intro he
      have ht : ({m 0,m 1} : Finset V) ∈ M.powersetCard 2 :=
        mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hmM 0,singleton_subset_iff.mpr (hmM 1)⟩,
          by simp [h01]⟩
      rw [←he] at ht
      exact hn ((mem_filter.mp ht).2 (by simp) (by simp) h01)
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
    rw [card_powersetCard,hMc] at hlt
    change (oddEdgePairs G M).card<6 at hlt
    omega
  have hmτ (v : V) (hv : v∈M) : triangleCount G v≤5 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    let j := oddP4TieMate i
    have ha : G.Adj (m i) (m j) := by
      have hj : m j ∈ (oddP4MobileNbrs i).map m :=
        mem_map.mpr ⟨j,odd_p4_mate_mem i,rfl⟩
      rw [←hNbrM i] at hj
      exact mem_cutNbrs.mp (mem_inter.mp hj).1
    have hne : i ≠ j := fun he => ha.ne (congrArg m he)
    exact odd_p4_degree_four_adj_triangle_ne_le_five G ha (hDegree i) (hDegree j)
      (fun he=>hne (m.injective (hInj (hmH i) (hmH j) he)))
  obtain ⟨hRegP,hRegQ⟩ := odd_p4_fixed_mobile_role_data G m P Q hPM hQM hP1 hP2 hQ01 hQ12 hQ23
  exact odd_p4_fixed_frame_rank_impossible G P Q M XP XQ hP hQ hMc hPQ hPM hQM
    hXP hXQ hXPc hXQc hmP hmQ hmE hmτ hRegP hRegQ hH hHc hInj hMin hBudget

/-- A projected cut specifies the actual large-side omit proof and identifies
all of its exactly-two outside rows. The statement allows extra listed
coordinates that are not exactly-two rows. -/
structure OddP4CutWitness (G : SimpleGraph V) (m : Fin 4 ↪ V) (A : Finset V)
    (T : Finset (Fin 4)) : Prop where
  omitLarge : CanOmit G A
  targetCard : A.card+1 = ((countSet G).card+1)/2
  rows : ∀ v ∈ A, ((cutNbrs G v)\A).card=2 → v∈T.map m

private theorem odd_p4_projected_cut_capacity (G : SimpleGraph V) (m : Fin 4 ↪ V)
    (L S : Finset V) (A B T : Finset (Fin 4))
    (hLS : Disjoint L S) (hLM : Disjoint L (Finset.univ.map m))
    (hSM : Disjoint S (Finset.univ.map m)) (hAB : Disjoint A B)
    (hCut : OddP4CutWitness G m (L∪A.map m) T) (hF : Fails G)
    {w : V} (hw : w∈S) (hAvoid : ∀ i∈T, ¬G.Adj w (m i)) :
    (cutNbrs G w ∩ (S∪B.map m)).card≤1 := by
  have hAm : A.map m ⊆ Finset.univ.map m := map_subset_map.mpr (subset_univ _)
  have hBm : B.map m ⊆ Finset.univ.map m := map_subset_map.mpr (subset_univ _)
  have hDmap : Disjoint (A.map m) (B.map m) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,he⟩ := mem_map.mp hy
    exact Finset.disjoint_left.mp hAB hi (m.injective he ▸ hj)
  have hD : Disjoint (L∪A.map m) (S∪B.map m) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hLS,hLM.mono_right hBm⟩,
       disjoint_union_right.mpr ⟨hSM.symm.mono_left hAm,hDmap⟩⟩
  apply odd_p4_avoid_fragiles_small_internal_le_one G _ _ hD hCut.omitLarge hF
    hCut.targetCard (mem_union_left _ hw)
  intro v hv he ha
  obtain ⟨i,hi,rfl⟩ := mem_map.mp (hCut.rows v hv he)
  exact hAvoid i hi ha.symm

/-- Actual P4 terminal: a graph with projected five-cut profile cannot be a
canonical (33,31,29) failure, provided the five projected cuts supply the
listed large-side omit row witnesses. This theorem does not project an
arbitrary max-cut flip path or assert that a P4 frame always exists. -/
theorem odd_p4_projected_five_cut_impossible
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (hP : P.card=13) (hQ : Q.card=12) (hPQ : Disjoint P Q)
    (hPM : Disjoint P (Finset.univ.map m)) (hQM : Disjoint Q (Finset.univ.map m))
    (hNbrM : ∀ i, cutNbrs G (m i) ∩ Finset.univ.map m = (oddP4MobileNbrs i).map m)
    (hNbrP : ∀ i, (cutNbrs G (m i)∩P).card = if i=0 ∨ i=3 then 2 else 1)
    (hNbrQ : ∀ i, (cutNbrs G (m i)∩Q).card = 1)
    (hNbrAll : ∀ i, cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hDegree : ∀ i, (cutNbrs G (m i)).card=4)
    (hH : highVertices G = (P∪Q)∪Finset.univ.map m)
    (hHc : (highVertices G).card=29)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ w∈highVertices G, 2≤triangleCount G w)
    (hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1)
    (hP1 : OddP4CutWitness G m (Q∪({0,2,3} : Finset (Fin 4)).map m) {0,2})
    (hP2 : OddP4CutWitness G m (Q∪({0,1,3} : Finset (Fin 4)).map m) {1,3})
    (hQ01 : OddP4CutWitness G m (P∪({0,1} : Finset (Fin 4)).map m) {0})
    (hQ12 : OddP4CutWitness G m (P∪({1,2} : Finset (Fin 4)).map m) {1,2})
    (hQ23 : OddP4CutWitness G m (P∪({2,3} : Finset (Fin 4)).map m) {3})
    (hF : Fails G) : False := by
  apply odd_p4_projected_profile_cap_impossible G m P Q hP hQ hPQ hPM hQM hNbrM
    hNbrP hNbrQ hNbrAll hDegree hH hHc hInj hMin hBudget
  · intro w hw h0 h2
    apply odd_p4_projected_cut_capacity G m Q P {0,2,3} {1} {0,2} hPQ.symm hQM hPM
      (by decide) hP1 hF hw
    intro i hi
    fin_cases i <;> simp_all
  · intro w hw h1 h3
    apply odd_p4_projected_cut_capacity G m Q P {0,1,3} {2} {1,3} hPQ.symm hQM hPM
      (by decide) hP2 hF hw
    intro i hi
    fin_cases i <;> simp_all
  · intro w hw h0
    apply odd_p4_projected_cut_capacity G m P Q {0,1} {2,3} {0} hPQ hPM hQM
      (by decide) hQ01 hF hw
    intro i hi
    rw [mem_singleton.mp hi]
    exact h0
  · intro w hw h1 h2
    apply odd_p4_projected_cut_capacity G m P Q {1,2} {0,3} {1,2} hPQ hPM hQM
      (by decide) hQ12 hF hw
    intro i hi
    fin_cases i <;> simp_all
  · intro w hw h3
    apply odd_p4_projected_cut_capacity G m P Q {2,3} {0,1} {3} hPQ hPM hQM
      (by decide) hQ23 hF hw
    intro i hi
    rw [mem_singleton.mp hi]
    exact h3

/-- All four projected mobile counts fill the interval 2 through 5.
In a profile with injective high counts, no degree-three high can remain. -/
theorem odd_p4_graph_no_degree_three_high
    (G : SimpleGraph V) (m : Fin 4 ↪ V)
    (hNbrM : ∀ i, cutNbrs G (m i) ∩ Finset.univ.map m = (oddP4MobileNbrs i).map m)
    (hDegree : ∀ i, (cutNbrs G (m i)).card=4)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ w∈highVertices G, 2≤triangleCount G w) :
    ∀ v∈highVertices G, (cutNbrs G v).card ≠ 3 := by
  classical
  have hmH (i : Fin 4) : m i ∈ highVertices G := by
    unfold highVertices
    simp [hDegree i]
  have hi : Function.Injective (fun i => triangleCount G (m i)) :=
    fun {i j} h => m.injective (hInj (hmH i) (hmH j) h)
  have hmτ (i : Fin 4) : triangleCount G (m i)≤5 := by
    let j := oddP4TieMate i
    have ha : G.Adj (m i) (m j) := by
      have hj : m j ∈ (oddP4MobileNbrs i).map m :=
        mem_map.mpr ⟨j,odd_p4_mate_mem i,rfl⟩
      rw [←hNbrM i] at hj
      exact mem_cutNbrs.mp (mem_inter.mp hj).1
    exact odd_p4_degree_four_adj_triangle_ne_le_five G ha (hDegree i) (hDegree j)
      (fun he=>ha.ne (congrArg m (hi he)))
  let I := (Finset.univ : Finset (Fin 4)).image (fun i => triangleCount G (m i))
  have hI : I.card=4 := by
    change (Finset.univ.image (fun i => triangleCount G (m i))).card=4
    rw [card_image_of_injective _ hi]
    decide
  have hIS : I = Finset.Icc 2 5 := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact mem_Icc.mpr ⟨hMin _ (hmH i),hmτ i⟩
    · rw [hI]
      decide
  intro v hv hDeg
  have hUp := triangleCount_le_choose_cutNbrs G v
  rw [hDeg] at hUp
  have hh : triangleCount G v ∈ I := by
    rw [hIS]
    exact mem_Icc.mpr ⟨hMin _ hv,hUp.trans (by decide)⟩
  obtain ⟨i,_,he⟩ := mem_image.mp hh
  have hv' : m i = v := hInj (hmH i) hv he
  rw [←hv',hDegree i] at hDeg
  contradiction

/-- Maximum-cut realization of a projected large side and its exact
degree-four fragile list. Unlike OddP4CutWitness this is a genuine max cut. -/
def OddP4MaxCutWitness (G : SimpleGraph V) (m : Fin 4 ↪ V) (A : Finset V)
    (T : Finset (Fin 4)) : Prop :=
  ∃ (c : V → Bool) (q : Bool), (∀ d, cutScore G d ≤ cutScore G c) ∧
    highSide G c q = A ∧
    ((oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)) = T.map m

private theorem odd_p4_cut_witness_from_max_cut
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (A : Finset V) (T : Finset (Fin 4))
    (ht : (countSet G).card=31) (hA : A.card=15)
    (hNo3 : ∀ v∈highVertices G, (cutNbrs G v).card≠3)
    (hMaxProj : OddP4MaxCutWitness G m A T) :
    OddP4CutWitness G m A T := by
  obtain ⟨c,q,hMax,hSide,hT⟩ := hMaxProj
  refine ⟨hSide ▸ highSide_omit G c hMax q,by rw [ht,hA],?_⟩
  intro v hv he
  rw [←hT]
  have hv' : v ∈ highSide G c q := hSide.symm ▸ hv
  have hRow : v ∈ oddEffectiveFragile G c q := mem_filter.mpr ⟨hv',hSide.symm ▸ he⟩
  have hHi := (highSide_mem.mp hv').1
  have hUp := odd_fragile_degree_at_most_four G c hMax q hRow
  have hLow := mem_highVertices.mp hHi
  have hn := hNo3 v hHi
  exact mem_filter.mpr ⟨hRow,by omega⟩

private theorem odd_p4_fixed_side_nbr_count_from_tie
    (G : SimpleGraph V) (m : Fin 4 ↪ V) (P Q : Finset V)
    (A B T : Finset (Fin 4)) (hAB : Disjoint A B)
    (hABu : A∪B=Finset.univ)
    (hPQ : Disjoint P Q) (hPM : Disjoint P (Finset.univ.map m))
    (hQM : Disjoint Q (Finset.univ.map m))
    (hMaxProj : OddP4MaxCutWitness G m (Q∪A.map m) T)
    {i : Fin 4} (hi : i∈T)
    (hAll : cutNbrs G (m i) ⊆ (P∪Q)∪Finset.univ.map m)
    (hM : cutNbrs G (m i) ∩ Finset.univ.map m = (oddP4MobileNbrs i).map m) :
    (cutNbrs G (m i)∩P).card + (oddP4MobileNbrs i ∩ B).card = 2 := by
  obtain ⟨c,q,_,hSide,hT⟩ := hMaxProj
  have hI : m i∈(oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4) :=
    hT.symm ▸ (mem_map.mpr ⟨i,hi,rfl⟩)
  have hRow := (mem_filter.mp (mem_filter.mp hI).1).2
  rw [hSide] at hRow
  have hAm : A.map m ⊆ Finset.univ.map m := map_subset_map.mpr (subset_univ _)
  have hBm : B.map m ⊆ Finset.univ.map m := map_subset_map.mpr (subset_univ _)
  have hDmap : Disjoint (A.map m) (B.map m) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    obtain ⟨k,hk,he⟩ := mem_map.mp hy
    exact Finset.disjoint_left.mp hAB hj (m.injective he ▸ hk)
  have hN : cutNbrs G (m i)\(Q∪A.map m) =
      (cutNbrs G (m i)∩P) ∪ (cutNbrs G (m i)∩B.map m) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_inter]
    constructor
    · rintro ⟨hN,hx⟩
      rcases mem_union.mp (hAll hN) with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact Or.inl ⟨hN,hp⟩
        · exact (hx (Or.inl hq)).elim
      · obtain ⟨j,_,rfl⟩ := mem_map.mp hm
        have hj : j∈A∪B := hABu.symm ▸ mem_univ _
        rcases mem_union.mp hj with hj|hj
        · exact (hx (Or.inr (mem_map.mpr ⟨j,hj,rfl⟩))).elim
        · exact Or.inr ⟨hN,mem_map.mpr ⟨j,hj,rfl⟩⟩
    · rintro (⟨hn,hp⟩|⟨hn,hb⟩)
      · exact ⟨hn,fun he => he.elim (Finset.disjoint_left.mp hPQ hp)
          (fun ha => Finset.disjoint_left.mp hPM hp (hAm ha))⟩
      · exact ⟨hn,fun he => he.elim (fun hq=>Finset.disjoint_left.mp hQM hq (hBm hb))
          (fun ha => Finset.disjoint_left.mp hDmap ha hb)⟩
  have hDp : Disjoint (cutNbrs G (m i)∩P) (cutNbrs G (m i)∩B.map m) :=
    hPM.mono inter_subset_right (inter_subset_right.trans hBm)
  have hMap : cutNbrs G (m i)∩B.map m = (oddP4MobileNbrs i ∩ B).map m := by
    have hEq : cutNbrs G (m i) ∩ B.map m =
        (cutNbrs G (m i) ∩ Finset.univ.map m) ∩ B.map m := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h=>⟨⟨h.1,hBm h.2⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
    rw [hEq,hM,map_inter]
  rw [hN,card_union_of_disjoint hDp,hMap,card_map] at hRow
  exact hRow
/-- Canonical graph-level P4 exclusion from five genuine max cuts. Inputs
give the exact projected large high sets and D4 ties; fixed incidence counts,
