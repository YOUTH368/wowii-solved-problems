import OddFragileBudget

namespace Wowii384b.Kernel
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

private theorem odd_no_edges_between {G : SimpleGraph V} {A L R : Finset V}
    (hR : ∀ w ∈ A, (∃ l ∈ L, G.Adj w l) → w ∈ R) :
    ∀ w ∈ A \ R, ∀ l ∈ L, ¬ G.Adj w l := by
  intro w hw l hl hwl
  exact (mem_sdiff.mp hw).2 (hR w (mem_sdiff.mp hw).1 ⟨l, hl, hwl⟩)

theorem odd_canOmit_replace_supports (G : SimpleGraph V) (A L R : Finset V)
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
        (fun h => odd_no_edges_between hR w hwA u h hwu)
    · intro hh
      exact (mem_union.mp hh).elim (fun h => hv (mem_sdiff.mp h).1)
        (fun h => odd_no_edges_between hR w hwA v h hwv)
  · obtain ⟨u,v,huv,hwu,hwv⟩ := hW w hwL
    refine ⟨u,v,?_,?_,huv,hwu,hwv⟩
    · intro hh
      exact (mem_union.mp hh).elim (fun h => odd_no_edges_between hR u h w hwL hwu.symm)
        (fun h => hInd w hwL u h hwu)
    · intro hh
      exact (mem_union.mp hh).elim (fun h => odd_no_edges_between hR v h w hwL hwv.symm)
        (fun h => hInd w hwL v h hwv)

theorem odd_support_mark_omission_bound [Fintype V] (G : SimpleGraph V)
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
  refine ⟨_,odd_canOmit_replace_supports G A L R hO hR hInd hW,?_⟩
  rw [hCard]
  omega

theorem odd_two_split_lows_cannot_share_large_support [Fintype V] (G : SimpleGraph V)
    (A : Finset V) (hO : CanOmit G A)
    (hSize : A.card + 1 = ((countSet G).card + 1) / 2)
    (hF : Fails G) {a b s u v : V}
    (ha : a ∉ A) (hb : b ∉ A) (hab : a ≠ b)
    (hs : s ∈ A) (hu : u ∉ A) (hv : v ∉ A)
    (had : ¬ G.Adj a b) (haN : cutNbrs G a = {s,u}) (hbN : cutNbrs G b = {s,v}) : False := by
  classical
  let L : Finset V := {a,b}
  let R : Finset V := {s}
  have hD : Disjoint A L := by
    apply Finset.disjoint_left.mpr
    intro x hx hxL
    rcases (by simpa [L] using hxL : x = a ∨ x = b) with e | e
    · exact ha (e ▸ hx)
    · exact hb (e ▸ hx)
  have hR : ∀ w ∈ A, (∃ l ∈ L, G.Adj w l) → w ∈ R := by
    intro w hw hex
    obtain ⟨l,hl,hwl⟩ := hex
    rcases (by simpa [L] using hl : l = a ∨ l = b) with rfl | rfl
    · have hh := mem_cutNbrs.mpr hwl.symm
      rw [haN, mem_insert, mem_singleton] at hh
      exact hh.elim (fun h => by simp [R,h]) (fun h => (hu (h ▸ hw)).elim)
    · have hh := mem_cutNbrs.mpr hwl.symm
      rw [hbN, mem_insert, mem_singleton] at hh
      exact hh.elim (fun h => by simp [R,h]) (fun h => (hv (h ▸ hw)).elim)
  have hInd : ∀ x ∈ L, ∀ y ∈ L, ¬ G.Adj x y := by
    intro x hx y hy
    rcases (by simpa [L] using hx : x = a ∨ x = b) with hx' | hx' <;>
      rcases (by simpa [L] using hy : y = a ∨ y = b) with hy' | hy' <;> rw [hx', hy']
    · exact fun h=>h.ne rfl
    · exact had
    · exact fun h=>had h.symm
    · exact fun h=>h.ne rfl
  have hW : ∀ l ∈ L, ∃ x y : V, x ≠ y ∧ G.Adj l x ∧ G.Adj l y := by
    intro l hl
    rcases (by simpa [L] using hl : l = a ∨ l = b) with rfl | rfl
    · refine ⟨s,u,fun e=>hu (e ▸ hs),mem_cutNbrs.mp ?_,mem_cutNbrs.mp ?_⟩ <;> simp [haN]
    · refine ⟨s,v,fun e=>hv (e ▸ hs),mem_cutNbrs.mp ?_,mem_cutNbrs.mp ?_⟩ <;> simp [hbN]
  have hbnd := odd_support_mark_omission_bound G A L R hO
    (by simpa [R] using hs) hD hR hInd hW hF
  have hSc : 0 < A.card := card_pos.mpr ⟨s,hs⟩
  have hLc : L.card = 2 := by simp [L,hab]
  have hRc : R.card = 1 := by simp [R]
  omega

theorem odd_high_side_sizes {V : Type*} [Fintype V] [DecidableEq V]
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

theorem odd_large_omission_must_meet_support [Fintype V] (G : SimpleGraph V)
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
  have hbad := odd_support_mark_omission_bound G A {x} ∅ hO (empty_subset _) hD hR hInd hW' hF
  simp only [card_empty, Nat.sub_zero, card_singleton] at hbad
  omega

theorem odd_canonical_zero_partition [Fintype V] (G : SimpleGraph V) (hShape : CanonicalShape G)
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

theorem odd_canonical_low_components_meet_large_maxcut_side [Fintype V]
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
  obtain ⟨z,w,hZ,hwH,_,hCover⟩ := odd_canonical_zero_partition G hShape hZero
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp
    (show 1 < (cutNbrs G a).card by rw [mem_lowTwo.mp ha]; decide)
  have hA : cutNbrs G a = {u,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [mem_lowTwo.mp ha]
    simp [huv]
  obtain ⟨p,hp,hpa⟩ := odd_large_omission_must_meet_support G A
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

theorem order33_t31_h29_split_singleton_exists [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V = 33) (hH : (highVertices G).card = 29)
    (hT : (countSet G).card = 31) (hZero : 0 ∈ countSet G) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c) (b : Bool)
    (hb : (highSide G c b).card = 15) :
    ∃ a ∈ lowTwo G, ∃ x y : V, x ∈ highVertices G ∧ y ∈ highVertices G ∧
      G.Adj x y ∧ cutNbrs G a = {x,y} ∧ c x ≠ c y := by
  classical
  have hn : 3 < Fintype.card V := by omega
  obtain ⟨_,_,_,_,hCard,_⟩ := odd_canonical_zero_partition G hShape hZero
  have hThree : 2 < (lowTwo G).card := by omega
  let B := highSide G c (!b)
  have hB : B.card = 14 := by
    have hh := odd_high_side_sizes G c hMax 15 (by omega) (by omega) hF b
    change (highSide G c (!b)).card = 14
    rcases hh with h | h <;> omega
  by_contra hNo
  have invis : ∀ a ∈ lowTwo G, ∀ w ∈ B, ¬ G.Adj w a := by
    intro a ha w hw hwa
    rcases odd_canonical_low_components_meet_large_maxcut_side G hc hn hShape hZero
      c hMax 15 (by omega) hF b hb a ha with ⟨x,y,hx,hy,hxy,hcut,hside⟩ | ⟨l,x,hl,hx,hxside,haN,_⟩
    · have hSame : c x = c y := by
        by_contra he
        exact hNo ⟨a,ha,x,y,hx,hy,hxy,hcut,he⟩
      have hX : c x = b := hside.elim id (fun h=>hSame.trans h)
      have hY : c y = b := hSame.symm.trans hX
      have hmem := mem_cutNbrs.mpr hwa.symm
      rw [hcut,mem_insert,mem_singleton] at hmem
      have hwc := (highSide_mem.mp hw).2
      have hOpp : c w = b := hmem.elim (fun he=>he ▸ hX) (fun he=>he ▸ hY)
      have hbad : b = !b := hOpp.symm.trans hwc
      cases b <;> cases hbad
    · have hmem := mem_cutNbrs.mpr hwa.symm
      rw [haN,mem_insert,mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · have h1 := mem_highVertices.mp (highSide_mem.mp hw).1
        have h2 := mem_lowTwo.mp hl
        omega
      · have hwc := (highSide_mem.mp hw).2
        have hbad : b = !b := hxside.symm.trans hwc
        cases b <;> cases hbad
  obtain ⟨a,ha,x,hx,y,hy,hax,hay,hxy⟩ := two_lt_card.mp hThree
  obtain ⟨l,hl,hal,haNl⟩ : ∃ l ∈ lowTwo G, a ≠ l ∧ ¬ G.Adj a l := by
    by_cases he : G.Adj a x
    · refine ⟨y,hy,hay,fun hh=>?_⟩
      exact hxy (lowTwo_at_most_one_low_neighbor G hc hn hShape a ha x hx y hy
        (mem_cutNbrs.mpr he) (mem_cutNbrs.mpr hh))
    · exact ⟨x,hx,hax,he⟩
  let L : Finset V := {a,l}
  have hL : ∀ w ∈ L, w ∈ lowTwo G := by
    intro w hw
    have h : w=a ∨ w=l := by simpa [L] using hw
    exact h.elim (fun e=>e ▸ ha) (fun e=>e ▸ hl)
  have hD : Disjoint B L := Finset.disjoint_left.mpr (by
    intro w hw hg
    have h1 := mem_highVertices.mp (highSide_mem.mp hw).1
    have h2 := mem_lowTwo.mp (hL w hg)
    omega)
  have hR : ∀ w ∈ B, (∃ u ∈ L, G.Adj w u) → w ∈ (∅ : Finset V) := by
    intro w hw he
    obtain ⟨u,hu,hwu⟩ := he
    exact (invis u (hL u hu) w hw hwu).elim
  have hInd : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v := by
    intro u hu v hv
    rcases (by simpa [L] using hu : u = a ∨ u = l) with hu' | hu' <;>
      rcases (by simpa [L] using hv : v = a ∨ v = l) with hv' | hv' <;> rw [hu',hv']
    · exact fun h=>h.ne rfl
    · exact haNl
    · exact fun h=>haNl h.symm
    · exact fun h=>h.ne rfl
  have hW : ∀ a ∈ L, ∃ u v : V, u ≠ v ∧ G.Adj a u ∧ G.Adj a v := by
    intro w hw
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp
      (show 1 < (cutNbrs G w).card by rw [mem_lowTwo.mp (hL w hw)]; decide)
    exact ⟨u,v,huv,mem_cutNbrs.mp hu,mem_cutNbrs.mp hv⟩
  have hbad := odd_support_mark_omission_bound G B L ∅ (highSide_omit G c hMax (!b))
    (empty_subset _) hD hR hInd hW hF
  have hLc : L.card = 2 := by simp [L,hal]
  rw [hB, hLc, hT, card_empty] at hbad
  omega

noncomputable def oddSupportMarks (G : SimpleGraph V) (A L : Finset V) : Finset V := by
  classical
  exact A.filter (fun v => ∃ l∈L, G.Adj v l)

theorem odd_hall_mark_gap [Fintype V]
    (G : SimpleGraph V) (S L : Finset V) (hS : CanOmit G S) (hF : Fails G)
    (hD : Disjoint S L) (hInd : ∀ u∈L, ∀ v∈L, ¬G.Adj u v)
    (hTwo : ∀ l∈L, 2≤(cutNbrs G l).card) (g : ℕ)
    (hSize : S.card+g=((countSet G).card+1)/2) :
    L.card+1 ≤ (oddSupportMarks G S L).card+g := by
  classical
  let R := oddSupportMarks G S L
  have hSub : R⊆S := filter_subset _ _
  have hMarked : ∀ v∈S, (∃ l∈L, G.Adj v l) → v∈R := fun v hv he => mem_filter.mpr ⟨hv,he⟩
  have hW (l : V) (hl : l∈L) : ∃ u v : V, u≠v ∧ G.Adj l u ∧ G.Adj l v := by
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (hTwo l hl)
    exact ⟨u,v,hne,mem_cutNbrs.mp hu,mem_cutNbrs.mp hv⟩
  have h := odd_support_mark_omission_bound G S L R hS hSub hD hMarked hInd hW hF
  have hRC := card_le_card hSub
  change L.card+1≤R.card+g
  omega

theorem order33_t31_h29_hall_marks_of_independent_low_subset [Fintype V]
    (G : SimpleGraph V) (hH : (highVertices G).card=29) (hT : (countSet G).card=31)
    (hF : Fails G) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15)
    (L : Finset V) (hLow : L⊆lowTwo G)
    (hInd : ∀ u∈L, ∀ v∈L, ¬G.Adj u v) :
    L.card ≤ (oddSupportMarks G (highSide G c q) L).card ∧
      L.card ≤ (oddSupportMarks G (highSide G c (!q)) L).card+1 := by
  have hSum := highSide_card_add G c q
  have hB : (highSide G c (!q)).card=14 := by omega
  have hD (b : Bool) : Disjoint (highSide G c b) L := Finset.disjoint_left.mpr (by
    intro v hv hvL
    have h1 := mem_lowTwo.mp (hLow hvL)
    have h2 := mem_highVertices.mp (highSide_mem.mp hv).1
    omega)
  have hTwo (v : V) (hv : v∈L) : 2≤(cutNbrs G v).card := (mem_lowTwo.mp (hLow hv)).ge
  have hHi := odd_hall_mark_gap G (highSide G c q) L (highSide_omit G c hMax q) hF (hD q) hInd hTwo 1 (by omega)
  have hLo := odd_hall_mark_gap G (highSide G c (!q)) L (highSide_omit G c hMax (!q)) hF
    (hD (!q)) hInd hTwo 2 (by omega)
  omega

theorem odd_support_marks_of_exact_pairs [Fintype V]
    (G : SimpleGraph V) (A L P : Finset V)
    (hBound : ∀ v∈L, cutNbrs G v⊆P) :
    oddSupportMarks G A L ⊆ A∩P := by
  classical
  intro w hw
  obtain ⟨hA,l,hL,hadj⟩ := mem_filter.mp hw
  exact mem_inter.mpr ⟨hA,hBound l hL (mem_cutNbrs.mpr hadj.symm)⟩

theorem odd_order33_t31_h29_large_support_frame [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V=33) (hH : (highVertices G).card=29)
    (hT : (countSet G).card=31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15)
    (hInd : ∀ u∈lowTwo G, ∀ v∈lowTwo G, ¬G.Adj u v) :
    ∃ x y l : Fin 3 → V, Function.Injective l ∧ univ.image l = lowTwo G ∧
      (∀ i, x i∈highSide G c q) ∧ (∀ i, y i∈highVertices G) ∧
      (∀ i, G.Adj (x i) (y i)) ∧ (∀ i, cutNbrs G (l i) = {x i,y i}) ∧
      (∃ i, y i∈highSide G c (!q)) := by
  classical
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨_,_,_,_,hCard,_⟩ := odd_canonical_zero_partition G hShape hZero
  have h3 : (lowTwo G).card=3 := by omega
  let e : Fin 3 ≃ (lowTwo G : Set V) := (Fintype.equivFinOfCardEq (by rw [← Set.toFinset_card,Finset.toFinset_coe]; exact h3)).symm
  let l : Fin 3 → V := Subtype.val ∘ e
  have hl : Function.Injective l := Subtype.val_injective.comp e.injective
  have hImg : univ.image l=lowTwo G := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact (e i).property
    · intro hv
      exact mem_image.mpr ⟨e.symm ⟨v,hv⟩,mem_univ _,by simp [l]⟩
  have hL (v : V) (hv : v∈lowTwo G) : ∃ x y : V,
      x∈highSide G c q ∧ y∈highVertices G ∧ G.Adj x y ∧ cutNbrs G v={x,y} := by
    rcases odd_canonical_low_components_meet_large_maxcut_side G hc (by omega) hShape hZero c hMax
      15 (by omega) hF q hA v hv with ⟨x,y,hx,hy,hxy,he,hq⟩ | ⟨u,x,hu,_,_,he,_⟩
    · rcases hq with h|h
      · exact ⟨x,y,highSide_mem.mpr ⟨hx,h⟩,hy,hxy,he⟩
      · exact ⟨y,x,highSide_mem.mpr ⟨hy,h⟩,hx,hxy.symm,he.trans (pair_comm _ _)⟩
    · have had : G.Adj v u := mem_cutNbrs.mp (by rw [he]; simp)
      exact (hInd v hv u hu had).elim
  choose x y hx hy hxy hL' using (fun i : Fin 3 => hL (l i) (e i).property)
  refine ⟨x,y,l,hl,hImg,hx,hy,hxy,hL',?_⟩
  obtain ⟨v,hv,p,r,hp,hr,_,hNpr,hC⟩ :=
    order33_t31_h29_split_singleton_exists G hc hShape hN hH hT hZero hF c hMax q hA
  have hvI : v ∈ univ.image l := hImg.symm ▸ hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hvI
  refine ⟨i,highSide_mem.mpr ⟨hy i,?_⟩⟩
  have hxq := (highSide_mem.mp (hx i)).2
  have hpair := (hL' i).symm.trans hNpr
  have hu : x i ∈ ({p,r}:Finset V) := hpair ▸ mem_insert_self _ _
  have hv' : y i ∈ ({p,r}:Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hu hv'
  have hNe : c (x i) ≠ c (y i) := by
    rcases hu with hu|hu <;> rcases hv' with hv'|hv'
    · exact ((hxy i).ne (hu.trans hv'.symm)).elim
    · simpa only [hu,hv'] using hC
    · simpa only [hu,hv'] using hC.symm
    · exact ((hxy i).ne (hu.trans hv'.symm)).elim
  exact Bool.eq_not_of_ne (by simpa only [hxq] using hNe.symm)


theorem odd_order33_t31_h29_frame_image_packing [Fintype V]
    (G : SimpleGraph V) (hH : (highVertices G).card=29) (hT : (countSet G).card=31)
    (hF : Fails G) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15)
    (x y l : Fin 3 → V) (hl : Function.Injective l)
    (hLow : ∀ i, l i∈lowTwo G)
    (hxSide : ∀ i, x i∈highSide G c q)
    (hL : ∀ i, cutNbrs G (l i) = {x i,y i})
    (hInd : ∀ u∈lowTwo G, ∀ v∈lowTwo G, ¬G.Adj u v) :
    ∀ I : Finset (Fin 3),
      I.card ≤ (I.image x ∪ (I.filter (fun i => y i∈highSide G c q)).image y).card ∧
      I.card ≤ ((I.filter (fun i => y i∈highSide G c (!q))).image y).card+1 := by
  classical
  intro I
  let A := highSide G c q
  let B := highSide G c (!q)
  let L := I.image l
  let X := I.image x ∪ (I.filter (fun i => y i∈A)).image y
  let Y := (I.filter (fun i => y i∈B)).image y
  have hSub : L⊆lowTwo G := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hLow i
  obtain ⟨hMa,hMb⟩ := order33_t31_h29_hall_marks_of_independent_low_subset
    G hH hT hF c hMax q hA L hSub (fun u hu v hv => hInd u (hSub hu) v (hSub hv))
  have hLC : L.card=I.card := card_image_of_injective _ hl
  have hAB : Disjoint A B := highSides_disjoint G c q
  have hX : oddSupportMarks G A L⊆X := by
    intro v hv
    obtain ⟨hvA,w,hwL,hadj⟩ := mem_filter.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hwL
    have hin := mem_cutNbrs.mpr hadj.symm
    rw [hL j,mem_insert,mem_singleton] at hin
    rcases hin with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hvA⟩,rfl⟩)
  have hY : oddSupportMarks G B L⊆Y := by
    intro v hv
    obtain ⟨hvB,w,hwL,hadj⟩ := mem_filter.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hwL
    have hin := mem_cutNbrs.mpr hadj.symm
    rw [hL j,mem_insert,mem_singleton] at hin
    rcases hin with rfl|rfl
    · exact (Finset.disjoint_left.mp hAB (hxSide j) hvB).elim
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hvB⟩,rfl⟩
  have hCX := card_le_card hX
  have hCY := card_le_card hY
  change L.card ≤ (oddSupportMarks G A L).card at hMa
  change L.card ≤ (oddSupportMarks G B L).card+1 at hMb
  change I.card≤X.card ∧ I.card≤Y.card+1
  omega

theorem odd_fin3_support_frame_packing_restrictions
    {V : Type*} [DecidableEq V] (A B : Finset V) (hAB : Disjoint A B)
    (x y : Fin 3 → V)
    (hPack : ∀ I : Finset (Fin 3),
      I.card ≤ (I.image x ∪ (I.filter (fun i => y i∈A)).image y).card ∧
      I.card ≤ ((I.filter (fun i => y i∈B)).image y).card+1) :
    let T := univ.filter (fun i => y i∈B)
    Set.InjOn x (T : Set (Fin 3)) ∧
    ((T=univ ∧ Function.Injective x ∧ Function.Injective y) ∨
      (T=univ ∧ Function.Injective x ∧ (T.image y).card=2) ∨
      (T.card=2 ∧ (T.image y).card=2)) := by
  classical
  let T := (univ : Finset (Fin 3)).filter (fun i => y i∈B)
  change _ ∧ ((T=univ ∧ _) ∨ (T=univ ∧ _) ∨ (T.card=2 ∧ _))
  have hImg : 2≤(T.image y).card := by
    have h := (hPack univ).2
    change (univ : Finset (Fin 3)).card ≤ (T.image y).card+1 at h
    simp only [card_univ,Fintype.card_fin] at h
    omega
  have hxInj : Set.InjOn x (T : Set (Fin 3)) := by
    intro i hi j hj he
    by_contra hne
    have hiB : y i∈B := (mem_filter.mp (mem_coe.mp hi)).2
    have hjB : y j∈B := (mem_filter.mp (mem_coe.mp hj)).2
    have hiA : y i∉A := fun h => Finset.disjoint_left.mp hAB h hiB
    have hjA : y j∉A := fun h => Finset.disjoint_left.mp hAB h hjB
    have hFilt : ({i,j} : Finset (Fin 3)).filter (fun k => y k∈A)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk,hA⟩ := mem_filter.mp hk
      rcases (by simpa only [mem_insert,mem_singleton] using hk : k=i ∨ k=j) with rfl|rfl
      · exact hiA hA
      · exact hjA hA
    have h := (hPack {i,j}).1
    rw [hFilt,image_empty,union_empty,image_insert,image_singleton,he,insert_eq_of_mem (mem_singleton_self _),
      card_singleton] at h
    have hSize : ({i,j} : Finset (Fin 3)).card=2 := by simp [hne]
    omega
  refine ⟨hxInj,?_⟩
  have hT2 := (hImg.trans (card_image_le : (T.image y).card≤T.card))
  have hT3 : T.card≤3 := by simpa using (card_le_card (subset_univ T))
  by_cases hEq : T=univ
  · have hX : Function.Injective x := by
      intro i j he
      exact hxInj (by simp [hEq]) (by simp [hEq]) he
    by_cases hIm : (T.image y).card=2
    · exact Or.inr (Or.inl ⟨hEq,hX,hIm⟩)
    · have hTc : T.card=3 := by simp [hEq]
      have hImgEq : (T.image y).card=T.card := by
        have h := card_image_le (s:=T) (f:=y)
        omega
      have hY := injOn_of_card_image_eq hImgEq
      exact Or.inl ⟨hEq,hX,fun i j he => hY (by simp [hEq]) (by simp [hEq]) he⟩
  · have hTc : T.card=2 := by
      by_contra h
      have h3 : T.card=3 := by omega
      apply hEq
      exact eq_of_subset_of_card_le (subset_univ T) (by simp [h3])
    have hIm := card_image_le (s:=T) (f:=y)
    have hIm' : (T.image y).card=2 := by omega
    exact Or.inr (Or.inr ⟨hTc,hIm'⟩)


private theorem odd_selected_cut_flip_larger [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) {v : V} (hv : v∈highSide G c q)
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    let f := Function.update c v (!c v)
    (∀ d, cutScore G d≤cutScore G f) ∧
    highSide G f (!q) = insert v (highSide G c (!q)) := by
  let f := Function.update c v (!c v)
  have hSum := flip_row_sum G c v
  have hR : rowCost G c v=rowCost G f v := by
    rw [←rowCost_eq_card] at hTie
    change rowCost G c v + rowCost G f v = _ at hSum
    omega
  have hSame : cutScore G c=cutScore G f := by
    rw [cutScore_split G c v,cutScore_split G f v,maxCut_flip_sub G c v,hR]
  refine ⟨fun d => (hMax d).trans_eq hSame,?_⟩
  obtain ⟨hvH,hvc⟩ := highSide_mem.mp hv
  ext w
  rw [highSide_mem,mem_insert]
  by_cases hw : w=v
  · subst w
    simp [hvH,hvc]
  · simp [hw,highSide_mem]

theorem odd_Aonly_low_restricts_large_tie [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hB : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2)
    (hF : Fails G)
    {v l x y : V} (hv : v∈highSide G c q) (hl : l∈lowTwo G)
    (hx : x∈highSide G c q) (hy : y∈highSide G c q) (hxy : x≠y)
    (hL : cutNbrs G l={x,y})
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    v=x ∨ v=y := by
  by_contra hn
  let f := Function.update c v (!c v)
  let A' := highSide G f (!q)
  obtain ⟨hfMax,hNew⟩ := odd_selected_cut_flip_larger G c hMax q hv hTie
  change A'=insert v (highSide G c (!q)) at hNew
  have hD := highSides_disjoint G c q
  have hvB : v∉highSide G c (!q) := fun h => Finset.disjoint_left.mp hD hv h
  have hA' : A'.card+1=((countSet G).card+1)/2 := by
    rw [hNew,card_insert_of_notMem hvB]
    omega
  have hlA : l∉A' := by
    intro h
    have h1 := mem_highVertices.mp (highSide_mem.mp h).1
    have h2 := mem_lowTwo.mp hl
    omega
  have hxA : x∉A' := by
    rw [hNew,mem_insert]
    exact fun h=>h.elim (fun e=>hn (Or.inl e.symm)) (Finset.disjoint_left.mp hD hx)
  have hyA : y∉A' := by
    rw [hNew,mem_insert]
    exact fun h=>h.elim (fun e=>hn (Or.inr e.symm)) (Finset.disjoint_left.mp hD hy)
  obtain ⟨w,hw,hwL⟩ := odd_large_omission_must_meet_support G A'
    (highSide_omit G f hfMax (!q)) hA' hF hlA
    ⟨x,y,hxy,mem_cutNbrs.mp (by rw [hL]; simp),mem_cutNbrs.mp (by rw [hL]; simp)⟩
  have h := mem_cutNbrs.mpr hwL.symm
  rw [hL,mem_insert,mem_singleton] at h
  exact h.elim (fun e => hxA (e ▸ hw)) (fun e => hyA (e ▸ hw))

theorem odd_repeated_small_support_restricts_large_tie [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hB : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2)
    (hF : Fails G)
    {v l m x z y : V} (hv : v∈highSide G c q)
    (hl : l∈lowTwo G) (hm : m∈lowTwo G) (hlm : l≠m) (hAdj : ¬G.Adj l m)
    (hx : x∈highSide G c q) (hz : z∈highSide G c q) (hy : y∈highSide G c (!q))
    (hL : cutNbrs G l={x,y}) (hM : cutNbrs G m={z,y})
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    v=x ∨ v=z := by
  by_contra hn
  let f := Function.update c v (!c v)
  let A' := highSide G f (!q)
  obtain ⟨hfMax,hNew⟩ := odd_selected_cut_flip_larger G c hMax q hv hTie
  change A'=insert v (highSide G c (!q)) at hNew
  have hD := highSides_disjoint G c q
  have hvB : v∉highSide G c (!q) := fun h => Finset.disjoint_left.mp hD hv h
  have hA' : A'.card+1=((countSet G).card+1)/2 := by
    rw [hNew,card_insert_of_notMem hvB]
    omega
  have hOut (t : V) (ht : t∈lowTwo G) : t∉A' := by
    intro h
    have h1 := mem_highVertices.mp (highSide_mem.mp h).1
    have h2 := mem_lowTwo.mp ht
    omega
  have hxA : x∉A' := by
    rw [hNew,mem_insert]
    exact fun h=>h.elim (fun e=>hn (Or.inl e.symm)) (Finset.disjoint_left.mp hD hx)
  have hzA : z∉A' := by
    rw [hNew,mem_insert]
    exact fun h=>h.elim (fun e=>hn (Or.inr e.symm)) (Finset.disjoint_left.mp hD hz)
  have hyA : y∈A' := by rw [hNew]; exact mem_insert_of_mem hy
  exact odd_two_split_lows_cannot_share_large_support G A' (highSide_omit G f hfMax (!q))
    hA' hF (hOut l hl) (hOut m hm) hlm hyA hxA hzA hAdj
    (by simpa only [pair_comm] using hL) (by simpa only [pair_comm] using hM)

#print axioms odd_Aonly_low_restricts_large_tie
#print axioms odd_repeated_small_support_restricts_large_tie


theorem odd_order33_t31_h29_adjacent_low_baseline [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V=33) (hH : (highVertices G).card=29)
    (hT : (countSet G).card=31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15)
    {a b : V} (ha : a∈lowTwo G) (hb : b∈lowTwo G) (hab : G.Adj a b) :
    ∃ s w x y : V,
      s∈highSide G c q ∧ w∈lowTwo G ∧ w≠a ∧ w≠b ∧ x∈highSide G c q ∧ y∈highSide G c (!q) ∧
      s≠x ∧ cutNbrs G a={b,s} ∧ cutNbrs G b={a,s} ∧ cutNbrs G w={x,y} ∧
      CanOmit G (insert a (highSide G c (!q))) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  have hD := highSides_disjoint G c q
  have hTwo (v : V) (hv : v∈lowTwo G) : v∉highVertices G := by
    intro h
    have h1 := mem_lowTwo.mp hv
    have h2 := mem_highVertices.mp h
    omega
  have haA : a∉A := fun h=>hTwo a ha (highSide_mem.mp h).1
  have hbA : b∉A := fun h=>hTwo b hb (highSide_mem.mp h).1
  have haB : a∉B := fun h=>hTwo a ha (highSide_mem.mp h).1
  have hSwap : A.card+1=((countSet G).card+1)/2 := by change A.card=15 at hA; omega
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨s,⟨hs,haN,hbN⟩,_⟩ := low_pair_exact_high_support G hc (by omega) hShape a b ha hb hab
  have hsA : s∈A := by
    obtain ⟨v,hv,had⟩ := odd_large_omission_must_meet_support G A (highSide_omit G c hMax q)
      hSwap hF haA ⟨b,s,fun e=>hTwo b hb (e ▸ hs),
        mem_cutNbrs.mp (by rw [haN]; simp),mem_cutNbrs.mp (by rw [haN]; simp)⟩
    have h := mem_cutNbrs.mpr had.symm
    rw [haN,mem_insert,mem_singleton] at h
    exact (h.resolve_left (fun e=>hbA (e ▸ hv))) ▸ hv
  obtain ⟨w,hw,p,r,hp,hr,_,hwN,hCut⟩ :=
    order33_t31_h29_split_singleton_exists G hc hShape hN hH hT hZero hF c hMax q hA
  have hwa : w≠a := by
    intro e
    have he := e ▸ hwN
    have h : b∈cutNbrs G a := mem_cutNbrs.mpr hab
    rw [he,mem_insert,mem_singleton] at h
    exact h.elim (fun e=>hTwo b hb (e ▸ hp)) (fun e=>hTwo b hb (e ▸ hr))
  have hwb : w≠b := by
    intro e
    have he := e ▸ hwN
    have h : a∈cutNbrs G b := mem_cutNbrs.mpr hab.symm
    rw [he,mem_insert,mem_singleton] at h
    exact h.elim (fun e=>hTwo a ha (e ▸ hp)) (fun e=>hTwo a ha (e ▸ hr))
  have hwA : w∉A := fun h=>hTwo w hw (highSide_mem.mp h).1
  have hInd : ¬G.Adj a w := by
    intro h
    have h1 := mem_cutNbrs.mpr h
    rw [haN,mem_insert,mem_singleton] at h1
    exact h1.elim hwb (fun e=>hTwo w hw (e ▸ hs))
  obtain ⟨x,y,hx,hy,hWN⟩ : ∃ x y, x∈A ∧ y∈B ∧ cutNbrs G w={x,y} := by
    by_cases hpq : c p=q
    · exact ⟨p,r,highSide_mem.mpr ⟨hp,hpq⟩,
        highSide_mem.mpr ⟨hr,Bool.eq_not_of_ne (by simpa only [hpq] using hCut.symm)⟩,hwN⟩
    · have he : c p = !q := Bool.eq_not_of_ne hpq
      have hrq : c r=q := by
        rw [he] at hCut
        simpa only [Bool.not_not] using Bool.eq_not_of_ne hCut.symm
      exact ⟨r,p,highSide_mem.mpr ⟨hr,hrq⟩,highSide_mem.mpr ⟨hp,he⟩,hwN.trans (pair_comm _ _)⟩
  have hne : s≠x := by
    intro he
    subst x
    exact odd_two_split_lows_cannot_share_large_support G A (highSide_omit G c hMax q)
      hSwap hF haA hwA hwa.symm hsA hbA (fun h=>Finset.disjoint_left.mp hD h hy) hInd
      (haN.trans (pair_comm _ _)) hWN
  have hInv : ∀ v∈B, ¬ G.Adj v a := by
    intro v hv he
    have hh := mem_cutNbrs.mpr he.symm
    rw [haN,mem_insert,mem_singleton] at hh
    exact hh.elim (fun e=>hTwo b hb (e ▸ (highSide_mem.mp hv).1))
      (fun e=>Finset.disjoint_left.mp hD hsA (e ▸ hv))
  have hBase := odd_canOmit_replace_supports G B ({a}:Finset V) ∅ (highSide_omit G c hMax (!q))
    (by
      intro v hv he
      obtain ⟨l,hl,had⟩ := he
      have h := mem_singleton.mp hl
      exact (hInv v hv (h ▸ had)).elim)
    (by
      intro u hu v hv
      have h1 := mem_singleton.mp hu
      have h2 := mem_singleton.mp hv
      subst u
      subst v
      exact G.irrefl)
    (by
      intro v hv
      have h := mem_singleton.mp hv
      subst v
      exact ⟨b,s,fun e=>hTwo b hb (e ▸ hs),
        mem_cutNbrs.mp (by rw [haN]; simp),mem_cutNbrs.mp (by rw [haN]; simp)⟩)
  have heq : B∪({a}:Finset V) = insert a B := by ext v; simp
  rw [sdiff_empty,heq] at hBase
  exact ⟨s,w,x,y,hsA,hw,hwa,hwb,hx,hy,hne,haN,hbN,hWN,hBase⟩

#print axioms odd_order33_t31_h29_adjacent_low_baseline


theorem odd_order33_t31_h29_independent_support_trichotomy [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V=33) (hH : (highVertices G).card=29)
    (hT : (countSet G).card=31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15)
    (hInd : ∀ u∈lowTwo G, ∀ v∈lowTwo G, ¬G.Adj u v) :
    ∃ x y l : Fin 3 → V, Function.Injective l ∧ univ.image l = lowTwo G ∧
      (∀ i, x i∈highSide G c q) ∧ (∀ i, y i∈highVertices G) ∧
      (∀ i, G.Adj (x i) (y i)) ∧ (∀ i, cutNbrs G (l i) = {x i,y i}) ∧
