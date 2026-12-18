import OddFragileBudget

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]

private theorem t33lo_no_edges_between {G : SimpleGraph V} {A L R : Finset V}
    (hR : ∀ w ∈ A, (∃ l ∈ L, G.Adj w l) → w ∈ R) :
    ∀ w ∈ A \ R, ∀ l ∈ L, ¬ G.Adj w l := by
  intro w hw l hl hwl
  exact (mem_sdiff.mp hw).2 (hR w (mem_sdiff.mp hw).1 ⟨l, hl, hwl⟩)

theorem t33lo_canOmit_replace_supports (G : SimpleGraph V) (A L R : Finset V)
    (hO : CanOmit G A)
    (hR : ∀ w ∈ A, (∃ l ∈ L, G.Adj w l) → w ∈ R)
    (hInd : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hW : ∀ l ∈ L, ∃ u v : V, u ≠ v ∧ G.Adj l u ∧ G.Adj l v) :
    CanOmit G ((A \ R) ∪ L) := by
  intro w hw
  rcases mem_union.mp hw with hwA | hwL
  · obtain ⟨u,v,hu,hv,huv,hwu,hwv⟩ := hO w (mem_sdiff.mp hwA).1
    refine ⟨u,v,?_,?_,huv,hwu,hwv⟩
    · intro hh
      exact (mem_union.mp hh).elim (fun h => hu (mem_sdiff.mp h).1)
        (fun h => t33lo_no_edges_between hR w hwA u h hwu)
    · intro hh
      exact (mem_union.mp hh).elim (fun h => hv (mem_sdiff.mp h).1)
        (fun h => t33lo_no_edges_between hR w hwA v h hwv)
  · obtain ⟨u,v,huv,hwu,hwv⟩ := hW w hwL
    refine ⟨u,v,?_,?_,huv,hwu,hwv⟩
    · intro hh
      exact (mem_union.mp hh).elim (fun h => t33lo_no_edges_between hR u h w hwL hwu.symm)
        (fun h => hInd w hwL u h hwu)
    · intro hh
      exact (mem_union.mp hh).elim (fun h => t33lo_no_edges_between hR v h w hwL hwv.symm)
        (fun h => hInd w hwL v h hwv)

theorem t33lo_support_mark_omission_bound [Fintype V] (G : SimpleGraph V)
    (A L R : Finset V) (hO : CanOmit G A) (hRA : R ⊆ A) (hD : Disjoint A L)
    (hR : ∀ w ∈ A, (∃ l ∈ L, G.Adj w l) → w ∈ R)
    (hInd : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hW : ∀ l ∈ L, ∃ u v : V, u ≠ v ∧ G.Adj l u ∧ G.Adj l v) (hF : Fails G) :
    (A.card - R.card) + L.card < ((countSet G).card + 1) / 2 := by
  have hDis : Disjoint (A \ R) L := hD.mono_left sdiff_subset
  have hCard : ((A \ R) ∪ L).card = (A.card - R.card) + L.card := by
    rw [card_union_of_disjoint hDis, card_sdiff_of_subset hRA]
  by_contra hn
  apply hF
  refine ⟨_,t33lo_canOmit_replace_supports G A L R hO hR hInd hW,?_⟩
  rw [hCard]
  omega

theorem t33lo_high_side_sizes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (m : ℕ) (hH : (highVertices G).card + 1 = 2*m)
    (hT : (countSet G).card = 2*m + 1) (hF : Fails G) (b : Bool) :
    ((highSide G c b).card = m ∧ (highSide G c (!b)).card + 1 = m) ∨
    ((highSide G c b).card + 1 = m ∧ (highSide G c (!b)).card = m) := by
  have hLe (q : Bool) : (highSide G c q).card ≤ m := by
    by_contra hh
    exact hF ⟨_,highSide_omit G c hMax q, by rw [hT]; omega⟩
  have hDis := highSides_disjoint G c b
  have hEq := congrArg Finset.card (highSides_union G c b)
  rw [card_union_of_disjoint hDis] at hEq
  have h0 := hLe b
  have h1 := hLe (!b)
  omega

theorem t33lo_large_omission_must_meet_support [Fintype V] (G : SimpleGraph V)
    (A : Finset V) (hO : CanOmit G A)
    (hSize : A.card + 1 = ((countSet G).card + 1) / 2) (hF : Fails G)
    {x : V} (hx : x ∉ A) (hW : ∃ u v : V, u ≠ v ∧ G.Adj x u ∧ G.Adj x v) :
    ∃ w ∈ A, G.Adj w x := by
  by_contra hh
  have hD : Disjoint A ({x}:Finset V) := Finset.disjoint_left.mpr
    (fun _ ha hb => hx (mem_singleton.mp hb ▸ ha))
  have hR : ∀ w ∈ A, (∃ l ∈ ({x}:Finset V), G.Adj w l) → w ∈ (∅:Finset V) := by
    intro w hw he
    obtain ⟨l,hl,hwl⟩ := he
    exact (hh ⟨w,hw,mem_singleton.mp hl ▸ hwl⟩).elim
  have hInd : ∀ u ∈ ({x}:Finset V), ∀ v ∈ ({x}:Finset V), ¬ G.Adj u v := by
    intro u hu v hv
    rw [mem_singleton.mp hu,mem_singleton.mp hv]
    exact fun h => h.ne rfl
  have hW' : ∀ l ∈ ({x}:Finset V), ∃ u v : V, u ≠ v ∧ G.Adj l u ∧ G.Adj l v := by
    intro l hl
    simpa only [mem_singleton.mp hl] using hW
  have hbad := t33lo_support_mark_omission_bound G A {x} ∅ hO (empty_subset _) hD hR hInd hW' hF
  simp only [card_empty, Nat.sub_zero, card_singleton] at hbad
  omega

theorem t33lo_canonical_zero_partition [Fintype V] (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hZero : 0 ∈ countSet G) :
    ∃ z w : V, cutNbrs G z = {w} ∧ w ∈ highVertices G ∧
      (highVertices G).card + (lowTwo G).card + 1 = Fintype.card V ∧
      (∀ v, v ∈ highVertices G ∨ v ∈ lowTwo G ∨ v = z) := by
  classical
  rcases hShape with ⟨_,hp⟩ | ⟨z,w,hz,hw,hzw,_,hUniq,hNbr⟩
  · obtain ⟨v,_,hv⟩ := mem_image.mp hZero
    have := hp v
    omega
  obtain ⟨hzL,hwH⟩ := canonical_leaf_support G hz hw hzw hNbr
  have hZ : cutNbrs G z={w} := by ext v; rw [mem_cutNbrs,mem_singleton,hNbr]
  have hzNotTwo : z ∉ lowTwo G := by rw [mem_lowTwo,hZ,card_singleton]; decide
  have hCover (x : V) : x ∈ highVertices G ∨ x ∈ lowTwo G ∨ x=z := by
    by_cases hxZ : triangleCount G x=0
    · exact Or.inr (Or.inr (hUniq x hxZ))
    · have hDeg := pos_triangle_degree_ge_two G x (Nat.pos_of_ne_zero hxZ)
      by_cases hxH : x∈highVertices G
      · exact Or.inl hxH
      · have hNo : ¬3≤(cutNbrs G x).card := by simpa only [mem_highVertices] using hxH
        exact Or.inr (Or.inl (mem_lowTwo.mpr (by omega)))
  have hUnion : highVertices G ∪ lowTwo G ∪ {z} = univ := by
    apply eq_univ_of_forall
    intro v
    rcases hCover v with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ (mem_singleton.mpr h)
  have hDis1 : Disjoint (highVertices G) (lowTwo G) := Finset.disjoint_left.mpr (by
    intro v hV hL
    have h1 := mem_highVertices.mp hV
    have h2 := mem_lowTwo.mp hL
    omega)
  have hDis2 : Disjoint (highVertices G ∪ lowTwo G) ({z}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    rw [mem_singleton.mp hxS] at hx
    exact (mem_union.mp hx).elim hzL hzNotTwo
  have hC := congrArg Finset.card hUnion
  rw [card_union_of_disjoint hDis2,card_union_of_disjoint hDis1,card_singleton,card_univ] at hC
  exact ⟨z,w,hZ,hwH,hC,hCover⟩

theorem t33lo_canonical_low_components_meet_large_maxcut_side [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hn : 3 < Fintype.card V)
    (hShape : CanonicalShape G) (hZero : 0 ∈ countSet G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (m : ℕ) (hT : (countSet G).card = 2*m+1) (hF : Fails G)
    (b : Bool) (hb : (highSide G c b).card = m)
    (a : V) (ha : a ∈ lowTwo G) :
    (∃ x y : V, x ∈ highVertices G ∧ y ∈ highVertices G ∧ G.Adj x y ∧
        cutNbrs G a = {x,y} ∧ (c x = b ∨ c y = b)) ∨
    (∃ l x : V, l ∈ lowTwo G ∧ x ∈ highVertices G ∧ c x = b ∧
      cutNbrs G a = {l,x} ∧ cutNbrs G l = {a,x}) := by
  classical
  have haH : a ∉ highVertices G := by
    intro hx
    have h1 := mem_highVertices.mp hx
    have h2 := mem_lowTwo.mp ha
    omega
  let A := highSide G c b
  have haA : a ∉ A := fun h=>haH (highSide_mem.mp h).1
  have hCard : A.card+1 = ((countSet G).card+1)/2 := by
    change (highSide G c b).card+1 = ((countSet G).card+1)/2
    rw [hb,hT]
    omega
  obtain ⟨z,w,hZ,hwH,_,hCover⟩ := t33lo_canonical_zero_partition G hShape hZero
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp
    (show 1 < (cutNbrs G a).card by rw [mem_lowTwo.mp ha]; decide)
  have hA : cutNbrs G a = {u,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [mem_lowTwo.mp ha]
    simp [huv]
  obtain ⟨p,hp,hpa⟩ := t33lo_large_omission_must_meet_support G A
    (highSide_omit G c hMax b) hCard hF haA
    ⟨u,v,huv,mem_cutNbrs.mp hu,mem_cutNbrs.mp hv⟩
  have hP : p ∈ cutNbrs G a := mem_cutNbrs.mpr hpa.symm
  by_cases hPair : ∃ l ∈ lowTwo G, G.Adj a l
  · obtain ⟨l,hl,hal⟩ := hPair
    obtain ⟨x,⟨hx,hX,hL⟩,_⟩ := low_pair_exact_high_support G hc hn hShape a l ha hl hal
    rw [hX,mem_insert,mem_singleton] at hP
    have hpx : p=x := hP.resolve_left (by
      intro he
      have h1 := mem_highVertices.mp (highSide_mem.mp hp).1
      have h2 := mem_lowTwo.mp hl
      rw [he] at h1
      omega)
    exact Or.inr ⟨l,x,hl,hx,hpx ▸ (highSide_mem.mp hp).2,hX,hL⟩
  · have H (x : V) (hx : x ∈ cutNbrs G a) : x ∈ highVertices G := by
      rcases hCover x with hh | hh | hh
      · exact hh
      · exact (hPair ⟨x,hh,mem_cutNbrs.mp hx⟩).elim
      · have hmem : a ∈ cutNbrs G z := mem_cutNbrs.mpr (hh ▸ (mem_cutNbrs.mp hx).symm)
        rw [hZ,mem_singleton] at hmem
        exact (haH (hmem.symm ▸ hwH)).elim
    have hAdj := adjacent_of_two_neighbors_in_low_triangle G ha
      (lowTwo_pos_of_canonical G hShape ha) (mem_cutNbrs.mp hu) (mem_cutNbrs.mp hv) huv
    rw [hA,mem_insert,mem_singleton] at hP
    exact Or.inl ⟨u,v,H u hu,H v hv,hAdj,hA,
      hP.elim (fun he=>Or.inl (he ▸ (highSide_mem.mp hp).2))
        (fun he=>Or.inr (he ▸ (highSide_mem.mp hp).2))⟩


theorem t33lo_exact_low_shape [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (hF : Fails G) (b : Bool) (hb : (highSide G c b).card = 16) :
    ∃ z w l x y : V, cutNbrs G z = {w} ∧ w ∈ highVertices G ∧
      lowTwo G = {l} ∧ x ∈ highSide G c b ∧ y ∈ highVertices G ∧
      x ≠ y ∧ G.Adj x y ∧ cutNbrs G l = {x,y} := by
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,hw,hCard,_⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hc1 : (lowTwo G).card = 1 := by omega
  obtain ⟨l,hl⟩ := card_eq_one.mp hc1
  obtain hc0 | hcP := t33lo_canonical_low_components_meet_large_maxcut_side G hc
    (by omega) hShape hZero c hMax 16 (by omega) hF b hb l (by simp [hl])
  · obtain ⟨x,y,hx,hy,hxy,hL,hSide⟩ := hc0
    rcases hSide with h | h
    · exact ⟨z,w,l,x,y,hZ,hw,hl,highSide_mem.mpr ⟨hx,h⟩,hy,hxy.ne,hxy,hL⟩
    · exact ⟨z,w,l,y,x,hZ,hw,hl,highSide_mem.mpr ⟨hy,h⟩,hx,hxy.ne.symm,hxy.symm,by rw [hL, pair_comm]⟩
  · obtain ⟨l',v,hl',_,_,hL,_⟩ := hcP
    have hEq : l' = l := by simpa [hl] using hl'
    have hAdj : G.Adj l l' := mem_cutNbrs.mp (by simp [hL])
    exact (hAdj.ne hEq.symm).elim

theorem t33lo_split_support_has_no_regular_linked_small [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (hF : Fails G) (q : Bool) (hA : (highSide G c q).card = 16)
    (ht : (countSet G).card = 33) {x y l b v : V}
    (hx : x ∈ highSide G c q) (hy : y ∈ highSide G c (!q))
    (hl : l ∈ lowTwo G) (hL : cutNbrs G l = {x,y})
    (hb : b ∈ highSide G c (!q)) (hv : v ∈ highSide G c (!q))
    (hbx : G.Adj b x) (hbv : G.Adj b v)
    (hReg : ∀ w ∈ highSide G c q, G.Adj w b →
      3 ≤ ((cutNbrs G w) \ highSide G c q).card) : False := by
  let A := highSide G c q
  let B := highSide G c (!q)
  have hDis (z : V) (hz : z ∈ B) : z ∉ A := fun h => disjoint_left.mp (highSides_disjoint G c q) h hz
  have hlo : l ∉ highVertices G := by
    have hd := mem_lowTwo.mp hl
    intro h
    have hd' := mem_highVertices.mp h
    omega
  have l_not_side (q' : Bool) : l ∉ highSide G c q' := fun h => hlo (highSide_mem.mp h).1
  have high_ne_l (q' : Bool) {t : V} (h : t ∈ highSide G c q') : t ≠ l :=
    fun e => l_not_side q' (e ▸ h)
  have hBase : CanOmit G A := highSide_omit G c hMax q
  have hSize : A.card + 1 = ((countSet G).card+1)/2 := by
    change (highSide G c q).card + 1 = _
    omega
  by_cases hby : b = y
  · subst b
    have hyl : G.Adj y l := (mem_cutNbrs.mp (by simp [hL] : y ∈ cutNbrs G l)).symm
    exact odd_regular_add_one_failure G A hBase hF hSize (hDis y hy) (hDis v hv)
      (l_not_side q) hbv.ne.symm (high_ne_l (!q) hy).symm (high_ne_l (!q) hv) hbv hyl hReg
  · exact odd_single_split_retain_failure G A hBase hF hSize hx (hDis y hy) (l_not_side q)
      (hDis b hb) (hDis v hv) hby (high_ne_l (!q) hb) (high_ne_l (!q) hy)
      hbv.ne.symm (high_ne_l (!q) hv) hL hbx hbv hReg

theorem t33lo_count_of_bounded_high_sameside [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (m : ℕ) (hSides : ∀ b, (highSide G c b).card≤m)
    (hMatch : ∀ v∈highVertices G, ((cutNbrs G v) ∩ highSide G c (c v)).card≤1)
    (v : V) (hv : v∈highVertices G) :
    triangleCount G v≤m+m/2+(Fintype.card V-(highVertices G).card) := by
  classical
  let H := highVertices G
  let N := cutNbrs G
  let K := highSide G c (!c v)
  let I := incidentPairImage G v
  let Q := I.filter (fun A=>A⊆H)
  let R := I.filter (fun A=>¬ A⊆H)
  let U := Q.filter (fun A=>A⊆K)
  let W := Q.filter (fun A=>¬ A⊆K)
  have hK : K.card≤m := hSides _
  have hP {A : Finset V} (h : A∈I) : A⊆N v ∧ A.card=2 :=
    mem_powersetCard.mp (incidentPairImage_sub G v h)
  have hM {x y z : V} (hx : x∈H) (hyn : y∈N x) (hzn : z∈N x) (hyH : y∈H) (hzH : z∈H)
      (hyc : c y=c x) (hzc : c z=c x) : y=z :=
    (Finset.card_le_one.mp (hMatch x hx)) y (mem_inter.mpr ⟨hyn,highSide_mem.mpr ⟨hyH,hyc⟩⟩)
      z (mem_inter.mpr ⟨hzn,highSide_mem.mpr ⟨hzH,hzc⟩⟩)
  have hUM {A : Finset V} (hA : A∈U) : A∈I ∧ A⊆K := by
    exact ⟨(mem_filter.mp (mem_filter.mp hA).1).1,(mem_filter.mp hA).2⟩
  have hUdis : (↑U:Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    change Disjoint A B
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    have hAc := (hP (hUM hA).1).2
    have hBc := (hP (hUM hB).1).2
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (A.erase x).card=1 by rw [card_erase_of_mem hx,hAc])
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (B.erase x).card=1 by rw [card_erase_of_mem hxB,hBc])
    have hyA := mem_of_mem_erase (hy.symm ▸ mem_singleton_self y)
    have hzB := mem_of_mem_erase (hz.symm ▸ mem_singleton_self z)
    have hyne := (mem_erase.mp (hy.symm ▸ mem_singleton_self y)).1
    have hzne := (mem_erase.mp (hz.symm ▸ mem_singleton_self z)).1
    have hX := highSide_mem.mp ((hUM hA).2 hx)
    have hY := highSide_mem.mp ((hUM hA).2 hyA)
    have hZ := highSide_mem.mp ((hUM hB).2 hzB)
    have hEq : y=z := hM hX.1
      (mem_cutNbrs.mpr (incidentPair_clique G v (hUM hA).1 hx hyA hyne.symm))
      (mem_cutNbrs.mpr (incidentPair_clique G v (hUM hB).1 hxB hzB hzne.symm))
      hY.1 hZ.1 (hY.2.trans hX.2.symm) (hZ.2.trans hX.2.symm)
    apply hne
    rw [←insert_erase hx,←insert_erase hxB,hy,hz,hEq]
  have hUsub : U.biUnion id⊆K := by
    intro x hx
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
    exact (hUM hA).2 hx
  have hU2 : 2*U.card≤m := by
    have h := card_le_card hUsub
    rw [card_biUnion hUdis] at h
    have hC : ∑ A∈U,A.card = U.card*2 := by
      rw [sum_const_nat (fun A hA=>(hP (hUM hA).1).2)]
    change (∑ A∈U,A.card)≤K.card at h
    rw [hC] at h
    omega
  have hWmem {A : Finset V} (hA : A∈W) : A∈I ∧ A⊆H ∧ ¬A⊆K :=
    ⟨(mem_filter.mp (mem_filter.mp hA).1).1,(mem_filter.mp (mem_filter.mp hA).1).2,(mem_filter.mp hA).2⟩
  have hSame {A : Finset V} (hA : A∈W) : ∃ x∈A,c x=c v := by
    by_contra he
    apply (hWmem hA).2.2
    intro x hx
    refine highSide_mem.mpr ⟨(hWmem hA).2.1 hx,?_⟩
    have hne : c x≠c v := fun h=>he ⟨x,hx,h⟩
    exact Bool.eq_not_of_ne hne
  have hWbd : W.card≤m := by
    by_cases hW : W.Nonempty
    · obtain ⟨A,hA⟩ := hW
      obtain ⟨a,ha,hac⟩ := hSame hA
      have hAn := (hP (hWmem hA).1).1 ha
      have ha' {B : Finset V} (hB : B∈W) : a∈B := by
        obtain ⟨b,hb,hbc⟩ := hSame hB
        have he := hM hv hAn ((hP (hWmem hB).1).1 hb) ((hWmem hA).2.1 ha) ((hWmem hB).2.1 hb) hac hbc
        exact he.symm ▸ hb
      have hE : W.card≤(K.powersetCard 1).card := by
        apply card_le_card_of_injOn (fun A=>A.erase a)
        · intro B hB
          apply mem_powersetCard.mpr
          refine ⟨?_,by rw [card_erase_of_mem (ha' hB),(hP (hWmem hB).1).2]⟩
          intro b hb
          obtain ⟨hbne,hbB⟩ := mem_erase.mp hb
          refine highSide_mem.mpr ⟨(hWmem hB).2.1 hbB,?_⟩
          have he : c b≠c v := fun h=>hbne (hM hv ((hP (hWmem hB).1).1 hbB) hAn ((hWmem hB).2.1 hbB) ((hWmem hA).2.1 ha) h hac)
          exact Bool.eq_not_of_ne he
        · intro C hC D hD he
          change C.erase a=D.erase a at he
          rw [←insert_erase (ha' hC),←insert_erase (ha' hD),he]
      rw [card_powersetCard,Nat.choose_one_right] at hE
      exact hE.trans hK
    · simp [Finset.not_nonempty_iff_eq_empty.mp hW]
  let L := Hᶜ∩N v
  have hRs : R⊆L.biUnion (fun z=>I.filter (fun A=>z∈A)) := by
    intro A hA
    obtain ⟨hI,hNot⟩ := mem_filter.mp hA
    obtain ⟨z,hzA,hzH⟩ : ∃ z∈A,z∉H := by
      by_contra he
      exact hNot (fun z hz=>by by_contra hc; exact he ⟨z,hz,hc⟩)
    exact mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨mem_compl.mpr hzH,(hP hI).1 hzA⟩,mem_filter.mpr ⟨hI,hzA⟩⟩
  have hRbd : R.card≤Fintype.card V-H.card := by
    refine (card_le_card hRs).trans (card_biUnion_le.trans ?_)
    have hsum : (∑ _z∈L,(1:ℕ))=L.card := by simp
    have hM' : ∑ z∈L,(I.filter (fun A=>z∈A)).card≤∑ _z∈L,(1:ℕ) := by
      apply sum_le_sum
      intro z hz
      have hLz : z∉H := mem_compl.mp (mem_inter.mp hz).1
      have hd : ¬ 3≤(cutNbrs G z).card := fun he=>hLz (mem_highVertices.mpr he)
      exact (incidentPairs_through_neighbor_card G v z (mem_inter.mp hz).2).trans (by omega)
    have hLbd : L.card≤Fintype.card V-H.card := by
      rw [←card_compl]
      exact card_le_card inter_subset_left
    rw [hsum] at hM'
    exact hM'.trans hLbd
  have hSum := card_filter_add_card_filter_not (s:=I) (p:=fun A=>A⊆H)
  have hSum2 := card_filter_add_card_filter_not (s:=Q) (p:=fun A=>A⊆K)
  change Q.card+R.card=I.card at hSum
  change U.card+W.card=Q.card at hSum2
  rw [incidentPairImage_card G v] at hSum
  change R.card≤Fintype.card V-(highVertices G).card at hRbd
  omega


theorem t33lo_not_both_high_sides_matching [Fintype V]
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c) :
    ∃ v ∈ highVertices G, 2 ≤ ((cutNbrs G v) ∩ highSide G c (c v)).card := by
  classical
  by_contra h
  have hMatch (v : V) (hv : v ∈ highVertices G) :
      ((cutNbrs G v) ∩ highSide G c (c v)).card ≤ 1 := by
    by_contra hn
    exact h ⟨v,hv,by omega⟩
  have hSides (b : Bool) : (highSide G c b).card ≤ 16 := by
    by_contra hb
    exact hF ⟨_,highSide_omit G c hMax b, by rw [ht]; omega⟩
  obtain ⟨_,_,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hSub : (highVertices G).image (triangleCount G) ⊆ Finset.range 27 := by
    intro t ht'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht'
    have htC := t33lo_count_of_bounded_high_sameside G c 16 hSides hMatch v hv
    rw [mem_range]
    omega
  have hCap := card_le_card hSub
  rw [card_image_of_injOn hInj,card_range,hh] at hCap
  omega

#print axioms t33lo_not_both_high_sides_matching

theorem t33lo_split_large_support_linked_if_clean [Fintype V]
    (G : SimpleGraph V) (hShape : CanonicalShape G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (hF : Fails G) (q : Bool) (hA : (highSide G c q).card = 16)
    (ht : (countSet G).card = 33) (hh : (highVertices G).card = 31)
    (hn : Fintype.card V = 33) {x y l z w : V}
    (hx : x ∈ highSide G c q) (hy : y ∈ highSide G c (!q))
    (hLow : lowTwo G = {l}) (hL : cutNbrs G l = {x,y})
    (hZ : cutNbrs G z = {w})
    (hCover : ∀ v, v ∈ highVertices G ∨ v ∈ lowTwo G ∨ v = z)
    (hClean : oddEffectiveFragile G c q = ∅) :
    ∃ a ∈ highSide G c q, G.Adj x a := by
  classical
  by_contra hNo
  let I := incidentPairImage G x
  have hReg (a : V) (ha : a ∈ highSide G c q) :
      3 ≤ ((cutNbrs G a) \ highSide G c q).card := by
    obtain ⟨u,v,hu,hv,huv,had,hav⟩ := highSide_omit G c hMax q a ha
    have hTwo : 1 < ((cutNbrs G a) \ highSide G c q).card := one_lt_card.mpr
      ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,hu⟩,v,
        mem_sdiff.mpr ⟨mem_cutNbrs.mpr hav,hv⟩,huv⟩
    by_contra hc
    have hhf : a ∈ oddEffectiveFragile G c q := mem_filter.mpr ⟨ha,by omega⟩
    rw [hClean] at hhf
    exact notMem_empty a hhf
  have hl : l ∈ lowTwo G := by simp [hLow]
  have hxH := (highSide_mem.mp hx).1
  have hxl : l ∈ cutNbrs G x := mem_cutNbrs.mpr (mem_cutNbrs.mp (by simp [hL] : x ∈ cutNbrs G l)).symm
  have hAll : ∀ P ∈ I, l ∈ P := by
    intro P hP
    by_contra hn
    have hPN := (mem_powersetCard.mp (incidentPairImage_sub G x hP)).1
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp
      (show 1 < P.card by rw [(mem_powersetCard.mp (incidentPairImage_sub G x hP)).2]; decide)
    have hAdj := incidentPair_clique G x hP hu hv huv
    have hSide {a} (ha : a ∈ P) {b} (hb : b ∈ P) (hab : G.Adj a b) :
        a ∈ highSide G c (!q) := by
      rcases hCover a with h | h | h
      · refine highSide_mem.mpr ⟨h,Bool.eq_not_of_ne (fun hc => ?_)⟩
        exact hNo ⟨a,highSide_mem.mpr ⟨h,hc⟩,mem_cutNbrs.mp (hPN ha)⟩
      · have he : a = l := by simpa [hLow] using h
        exact (hn (he ▸ ha)).elim
      · subst a
        have h1 : x ∈ cutNbrs G z := mem_cutNbrs.mpr (mem_cutNbrs.mp (hPN ha)).symm
        have h2 : b ∈ cutNbrs G z := mem_cutNbrs.mpr hab
        rw [hZ,mem_singleton] at h1 h2
        have hbX : G.Adj x b := mem_cutNbrs.mp (hPN hb)
        exact (hbX.ne (h1.trans h2.symm)).elim
    exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hA ht hx hy hl hL
      (hSide hu hv hAdj) (hSide hv hu hAdj.symm)
      (mem_cutNbrs.mp (hPN hu)).symm hAdj (fun a ha _=>hReg a ha)
  have hFil : I.filter (fun P => l ∈ P) = I := filter_true_of_mem hAll
  have hLe := incidentPairs_through_neighbor_card G x l hxl
  rw [show incidentPairImage G x = I from rfl,hFil] at hLe
  rw [show (cutNbrs G l).card = 2 from mem_lowTwo.mp hl,incidentPairImage_card G x] at hLe
  obtain ⟨_,hCounts,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hLower := hCounts x hxH
  omega

#print axioms t33lo_split_large_support_linked_if_clean
#print axioms t33lo_exact_low_shape
#print axioms t33lo_split_support_has_no_regular_linked_small

variable [Fintype V]

private theorem t33lo_tri_restricted_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

private theorem t33lo_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem t33lo_restricted_common_inter (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  classical
  rw [inter_right_comm,t33lo_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,t33lo_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem t33lo_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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


private theorem t33lo_triangle_local_bound (G : SimpleGraph V) (A B : Finset V)
    (v : V) (hv : v ∈ A) (k : ℕ)
    (hDeg : (cutNbrs G v ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj v a → ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G v ≤ (adjacentPairFamily G B).card + k +
      ∑ z ∈ (cutNbrs G v \ (A ∪ B)), ((cutNbrs G z).card - 1) := by
  classical
  let H := A ∪ B
  let J := highRestrictionGraph G H
  have hvH : v ∈ H := mem_union_left _ hv
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT => (erase_subset _ _).trans (t33lo_tri_restricted_subset G H hT))
    (by rw [t33lo_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33lo_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33lo_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right)] at hGeom
  have hEdge : adjacentPairFamily G (cutNbrs J v ∩ B) ⊆ adjacentPairFamily G B := by
    intro P hP
    obtain ⟨hP0,hPC⟩ := mem_filter.mp hP
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hP0
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans inter_subset_right,hCard⟩,hPC⟩
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right
    (hGeom.trans (Nat.add_le_add_right (card_le_card hEdge) k)) _)

private theorem t33lo_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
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

theorem t33lo_clean_large_implies_small_matching (G : SimpleGraph V)
    (hF : Fails G) (ht : (countSet G).card = 33)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hClean : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    {b : V} (hb : b ∈ highSide G c (!q)) :
    (cutNbrs G b ∩ highSide G c (!q)).card ≤ 1 := by
  by_contra hh
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp
    (show 1 < (cutNbrs G b ∩ highSide G c (!q)).card by omega)
  have hOut {x : V} (hx : x ∈ highSide G c (!q)) : x ∉ highSide G c q :=
    fun hm => disjoint_left.mp (highSides_disjoint G c q) hm hx
  have huA := mem_cutNbrs.mp (mem_inter.mp hu).1
  have hvA := mem_cutNbrs.mp (mem_inter.mp hv).1
  exact odd_regular_add_one_failure G _ (highSide_omit G c hMax q) hF (by omega)
    (hOut hb) (hOut (mem_inter.mp hu).2) (hOut (mem_inter.mp hv).2)
    huA.ne.symm hvA.ne.symm huv huA hvA (fun a ha _=>hClean a ha)

theorem t33lo_clean_large_linked_small_avoids_low (G : SimpleGraph V)
    (hF : Fails G) (ht : (countSet G).card = 33)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hClean : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    {b b' l : V} (hb : b ∈ highSide G c (!q)) (hb' : b' ∈ highSide G c (!q))
    (hbb : G.Adj b b') (hl : l ∈ lowTwo G) : ¬G.Adj b l := by
  intro hbl
  have hlH : l ∉ highVertices G := by
    intro h
    have hh := mem_highVertices.mp h
    have hC := mem_lowTwo.mp hl
    omega
  have hlA : l ∉ highSide G c q := fun h=>hlH (highSide_mem.mp h).1
  have hb'l : b' ≠ l := fun e=>hlH (e ▸ (highSide_mem.mp hb').1)
  have hOut {x : V} (hx : x ∈ highSide G c (!q)) : x ∉ highSide G c q :=
    fun hm => disjoint_left.mp (highSides_disjoint G c q) hm hx
  exact odd_regular_add_one_failure G _ (highSide_omit G c hMax q) hF (by omega)
    (hOut hb) (hOut hb') hlA hbb.ne.symm hbl.ne.symm hb'l hbb hbl (fun a ha _=>hClean a ha)

private theorem t33lo_leaf_not_in_triangle (G : SimpleGraph V) {z w v : V}
    (hZ : cutNbrs G z = {w}) {T : Finset V} (hT : T ∈ triangleFamily G v) : z ∉ T := by
  intro hz
  have hc := (mem_triangleFamily.mp hT).1
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp
    (show 1 < (T.erase z).card by rw [card_erase_of_mem hz,hc.card_eq]; decide)
  have ha' := mem_erase.mp ha
  have hb' := mem_erase.mp hb
  have haW : a ∈ cutNbrs G z := mem_cutNbrs.mpr (hc.isClique hz ha'.2 ha'.1.symm)
  have hbW : b ∈ cutNbrs G z := mem_cutNbrs.mpr (hc.isClique hz hb'.2 hb'.1.symm)
  rw [hZ,mem_singleton] at haW hbW
  exact hab (haW.trans hbW.symm)


theorem t33lo_clean_large_has_two_internal_branching
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hClean : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card) :
    ∃ a ∈ highSide G c q, ∃ b ∈ highSide G c q, a ≠ b ∧
      2 ≤ (cutNbrs G a ∩ highSide G c q).card ∧
      2 ≤ (cutNbrs G b ∩ highSide G c q).card := by
  classical
  by_contra hNo
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  have hAB : A ∪ B = H := highSides_union G c q
  have hBA : B ∪ A = H := by rw [union_comm,hAB]
  have hCardA : A.card = 16 := hBig
  have hHighCard : H.card = 31 := hh
  have hCardB : B.card = 15 := by
    have hSum := highSide_card_add G c q
    change A.card + B.card = H.card at hSum
    omega
  have hB (v : V) (hv : v ∈ B) : (cutNbrs G v ∩ B).card ≤ 1 :=
    t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hClean hv
  let E := A.filter (fun a => 2 ≤ (cutNbrs G a ∩ A).card)
  have hE : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hn'
    exact hNo ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hn',
      (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  obtain ⟨u,hu,hRest⟩ : ∃ u ∈ A, ∀ v ∈ A, v ≠ u → (cutNbrs G v ∩ A).card ≤ 1 := by
    by_cases hem : E.Nonempty
    · obtain ⟨u,hu⟩ := hem
      refine ⟨u,(mem_filter.mp hu).1,?_⟩
      intro v hv hvu
      by_contra h
      exact hvu (card_le_one.mp hE v (mem_filter.mpr ⟨hv,by omega⟩) u hu)
    · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
      refine ⟨u,hu,?_⟩
      intro v hv _
      by_contra h
      exact hem ⟨v,mem_filter.mpr ⟨hv,by omega⟩⟩
  have hEAB : (adjacentPairFamily G A).card ≤ 15 := by
    have hCh := adjacentPairFamily_card_le_charged_edges G A {u} (A.erase u)
      (fun v hv hnu=>hRest v hv (fun e=>hnu (mem_singleton.mpr e)))
      (fun v hv hnu _=>mem_erase.mpr ⟨fun e=>hnu (mem_singleton.mpr e),hv⟩)
    have h0 : adjacentPairFamily G ({u} : Finset V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hP' := mem_powersetCard.mp (mem_filter.mp hP).1
      have hle := card_le_card hP'.1
      simp [hP'.2] at hle
    rw [h0,card_empty,card_erase_of_mem hu] at hCh
    omega
  have hEB : (adjacentPairFamily G B).card ≤ 7 := by
    have h := adjacent_pairs_card_le_half G B hB
    omega
  obtain ⟨hZero,hLower,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hAll,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  obtain ⟨l,hl0⟩ := card_eq_one.mp (show (lowTwo G).card = 1 by omega)
  have hl : l ∈ lowTwo G := by simp [hl0]
  have hCover (a : V) : a ∈ H ∨ a = l ∨ a = z := by
    rcases hCover0 a with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [hl0] using h))
    · exact Or.inr (Or.inr h)
  have hARegular (v : V) (hv : v ∈ A) (hvu : v ≠ u) : triangleCount G v ≤ 23 := by
    have hBound := t33lo_triangle_local_bound G A B v hv 15 (hRest v hv hvu)
      (fun a _ _=>by
        have h := card_le_card (inter_subset_right : ((cutNbrs G v ∩ cutNbrs G a) ∩ B) ⊆ B)
        omega)
    rw [hAB] at hBound
    have hLow := t33lo_triangle_low_sum_bound G H hl hZ hCover v 1 (fun _=>le_rfl)
    omega
  have hBAll (b : V) (hb : b ∈ B) : triangleCount G b ≤ 30 := by
    by_contra hTau
    by_cases hM : (cutNbrs G b ∩ B).Nonempty
    · obtain ⟨d,hd⟩ := hM
      obtain ⟨hbdN,hdB⟩ := mem_inter.mp hd
      have hbd : G.Adj b d := mem_cutNbrs.mp hbdN
      have hbLow := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hClean hb hdB hbd hl
      have hdLow := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hClean hdB hb hbd.symm hl
      have hLow := t33lo_triangle_low_sum_bound G H hl hZ hCover b 0
        (fun h=>False.elim (hbLow (mem_cutNbrs.mp h)))
      obtain ⟨d',hd'B,hbd',hOne⟩ : ∃ d' ∈ B, G.Adj b d' ∧
          16 ≤ ((cutNbrs G b ∩ cutNbrs G d') ∩ A).card := by
        by_contra hNone
        have hCommon (a : V) (ha : a ∈ B) (hba : G.Adj b a) :
            ((cutNbrs G b ∩ cutNbrs G a) ∩ A).card ≤ 15 := by
          by_contra hBad
          exact hNone ⟨a,ha,hba,by omega⟩
        have hBound := t33lo_triangle_local_bound G B A b hb 15 (hB b hb) hCommon
        rw [hBA] at hBound
        omega
      have he : d' = d := card_le_one.mp (hB b hb) d'
        (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd',hd'B⟩) d hd
      subst d'
      have hCommonAll : A ⊆ (cutNbrs G b ∩ cutNbrs G d) ∩ A :=
        (eq_of_subset_of_card_le inter_subset_right (by omega)).ge
      have hTwin : triangleCount G b = triangleCount G d := by
        apply triangleCount_eq_of_twins_on G H
        · intro v hv hne1 hne2
          rw [←hAB] at hv
          rcases mem_union.mp hv with hva | hvb
          · have he := (mem_inter.mp (hCommonAll hva)).1
            exact ⟨fun _=>mem_cutNbrs.mp (mem_inter.mp he).2,fun _=>mem_cutNbrs.mp (mem_inter.mp he).1⟩
          · have hNA : ¬G.Adj b v := by
              intro e
              exact hne2 (card_le_one.mp (hB b hb) v (mem_inter.mpr ⟨mem_cutNbrs.mpr e,hvb⟩) d hd)
            have hNB : ¬G.Adj d v := by
              intro e
              exact hne1 (card_le_one.mp (hB d hdB) v (mem_inter.mpr ⟨mem_cutNbrs.mpr e,hvb⟩)
                b (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd.symm,hb⟩))
            exact ⟨fun e=>False.elim (hNA e),fun e=>False.elim (hNB e)⟩
        · intro v hv T hT a ha
          rcases hCover a with h | h | h
          · exact h
          · subst a
            have hvNe : v ≠ l := by
              obtain h | h := hv
              · subst v
                have h1 := mem_highVertices.mp (highSide_mem.mp hb).1
                have h2 := mem_lowTwo.mp hl
                exact fun e=>by rw [e] at h1; omega
              · subst v
                have h1 := mem_highVertices.mp (highSide_mem.mp hdB).1
                have h2 := mem_lowTwo.mp hl
                exact fun e=>by rw [e] at h1; omega
            have hhT := mem_triangleFamily.mp hT
            have hAdj := hhT.1.isClique hhT.2 ha hvNe
            exact hv.elim (fun he=>False.elim (hbLow (he ▸ hAdj))) (fun he=>False.elim (hdLow (he ▸ hAdj)))
          · exact False.elim (t33lo_leaf_not_in_triangle G hZ hT (h ▸ ha))
      exfalso
      exact hbd.ne (hInj (highSide_mem.mp hb).1 (highSide_mem.mp hdB).1 hTwin)
    · have hCommon (a : V) (ha : a ∈ B) (hba : G.Adj b a) :
          ((cutNbrs G b ∩ cutNbrs G a) ∩ A).card ≤ 0 :=
        False.elim (hM ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr hba,ha⟩⟩)
      have hBound := t33lo_triangle_local_bound G B A b hb 0 (hB b hb) hCommon
      rw [hBA] at hBound
      have hLow := t33lo_triangle_low_sum_bound G H hl hZ hCover b 1 (fun _=>le_rfl)
      omega
  have hSub : (H.erase u).image (triangleCount G) ⊆ Finset.Icc 2 30 := by
    intro n hn'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn'
    have hvH := (mem_erase.mp hv).2
    have hv' : v ∈ A ∪ B := hAB.symm ▸ hvH
    have hLo := hLower v hvH
    have hHi : triangleCount G v ≤ 30 := by
      rcases mem_union.mp hv' with h | h
      · have hs := hARegular v h (mem_erase.mp hv).1
        omega
      · exact hBAll v h
    exact mem_Icc.mpr ⟨hLo,hHi⟩
  have hCards := card_le_card hSub
  have huH : u ∈ H := hAB ▸ mem_union_left B hu
  rw [card_image_of_injOn (hInj.mono (fun _ h => (mem_erase.mp h).2)),
    card_erase_of_mem huH] at hCards
  have hI : (Finset.Icc 2 30 : Finset ℕ).card = 29 := by decide
  rw [hI] at hCards
  change H.card = 31 at hh
  omega

#print axioms t33lo_clean_large_has_two_internal_branching

end Wowii384b.Kernel
