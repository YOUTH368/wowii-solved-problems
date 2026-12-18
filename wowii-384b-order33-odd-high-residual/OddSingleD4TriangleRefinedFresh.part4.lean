theorem odd_order33_t31_h29_D4_adjacent_triangle_three_ordinary_flip_creates_D4_or_triangle_two
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {x a : V} (hx4 : (cutNbrs G x).card=4)
    (ha3 : (cutNbrs G a).card=3) (haT : triangleCount G a=3) (hax : G.Adj a x)
    (hSmall : oddEffectiveFragile G c (!q)=∅)
    (hLarge : oddEffectiveFragile G c q={x,a}) :
    let d := Function.update c x (!c x)
    ∃ w ∈ oddEffectiveFragile G d (!q), w≠x ∧
      ((cutNbrs G w).card=4 ∨ ((cutNbrs G w).card=3 ∧ triangleCount G w=2)) := by
  classical
  let d := Function.update c x (!c x)
  let A := highSide G c q
  change ∃ w ∈ oddEffectiveFragile G d (!q), w≠x ∧
    ((cutNbrs G w).card=4 ∨ ((cutNbrs G w).card=3 ∧ triangleCount G w=2))
  have hxF : x∈oddEffectiveFragile G c q := hLarge.symm ▸ mem_insert_self _ _
  have haF : a∈oddEffectiveFragile G c q :=
    hLarge.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hxA,_⟩ := mem_filter.mp hxF
  obtain ⟨haA,haR⟩ := mem_filter.mp haF
  obtain ⟨hxH,hxC⟩ := highSide_mem.mp hxA
  obtain ⟨hd,hd15,hEQ,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF c hMax q hA hxF hx4
  have hxD : x ∈ oddEffectiveFragile G d (!q) :=
    (mem_filter.mp (hEQ.symm ▸ mem_insert_self _ _)).1
  have haD : a ∈ highSide G d q := by
    obtain ⟨haH,haC⟩ := highSide_mem.mp haA
    exact highSide_mem.mpr ⟨haH,by simp [d,hax.ne,haC]⟩
  have hSide : highSide G d q = A.erase x := by
    ext w
    rw [highSide_mem,mem_erase,highSide_mem]
    by_cases h : w=x
    · subst w
      cases q <;> simp [d,hxH,hxC]
    · simp [d,h]
  have hNewSmall : oddEffectiveFragile G d q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwA,hwR⟩ := mem_filter.mp hw
    change w ∈ highSide G d q at hwA
    change (cutNbrs G w\highSide G d q).card=2 at hwR
    rw [hSide,mem_erase] at hwA
    have hSub : cutNbrs G w\A ⊆ cutNbrs G w\highSide G d q := by
      intro t ht
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,?_⟩
      rw [hSide]
      exact fun e=>(mem_sdiff.mp ht).2 (mem_erase.mp e).2
    have hHi := (card_le_card hSub).trans_eq hwR
    obtain ⟨u,z,hu,hz,huz,hwu,hwz⟩ := highSide_omit G c hMax q w hwA.2
    have hLo : 1<(cutNbrs G w\A).card :=
      one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,hu⟩,
        z,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwz,hz⟩,huz⟩
    have hw2 : (cutNbrs G w\A).card=2 := by omega
    have hwF : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hwA.2,hw2⟩
    have hWa := (mem_insert.mp (hLarge ▸ hwF)).resolve_left hwA.1
    rw [mem_singleton] at hWa
    subst w
    have hEx : x ∈ (cutNbrs G a\highSide G d q) :=
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hax,by rw [hSide]; simp⟩
    have haEq : cutNbrs G a \ highSide G d q = insert x (cutNbrs G a \ A) := by
      ext t
      by_cases h : t=x
      · subst t
        simp [hEx]
      · simp [h,hSide]
    have hXnot : x ∉ cutNbrs G a\A := fun he => (mem_sdiff.mp he).2 hxA
    rw [haEq,card_insert_of_notMem hXnot,hw2] at hwR
    omega
  have hInv : Function.update d x (!d x) = c := by
    funext w
    by_cases hw : w=x
    · subst w
      simp [d]
    · simp [d,hw]
  by_contra hNo
  have hNewLarge : oddEffectiveFragile G d (!q) = {x} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro hw
      by_contra hne
      have hwH := (highSide_mem.mp (mem_filter.mp hw).1).1
      have hGe := mem_highVertices.mp hwH
      have hLe := odd_fragile_degree_at_most_four G d hd (!q) hw
      have hn4 : (cutNbrs G w).card≠4 := fun h=>hNo ⟨w,hw,hne,Or.inl h⟩
      have hw3 : (cutNbrs G w).card=3 := by omega
      have hNT2 : triangleCount G w≠2 := fun h=>hNo ⟨w,hw,hne,Or.inr ⟨hw3,h⟩⟩
      obtain ⟨_,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
      have hLo := hCount w hwH
      have hUp := triangleCount_le_choose_cutNbrs G w
      rw [hw3,show (3:ℕ).choose 2=3 by decide] at hUp
      have hwT : triangleCount G w=3 := by omega
      have he := hInj hwH (highSide_mem.mp haA).1 (hwT.trans haT.symm)
      exact Finset.disjoint_left.mp (highSides_disjoint G d q) haD (he ▸ (mem_filter.mp hw).1)
    · exact fun he=>he.symm ▸ hxD
  have hBack := odd_order33_t31_h29_clean_single_D4_creates_D4_or_triangle_two_ordinary
    G hc hShape hn hh ht hF d hd (!q) hd15 x hx4
    (by simpa only [Bool.not_not] using hNewSmall) hNewLarge
  dsimp only at hBack
  rw [hInv,Bool.not_not,hLarge] at hBack
  obtain ⟨w,hw,hne,hW⟩ := hBack
  have he := mem_singleton.mp ((mem_insert.mp hw).resolve_left hne)
  rw [he,ha3,haT] at hW
  omega

#print axioms odd_order33_t31_h29_D4_adjacent_triangle_three_ordinary_flip_creates_D4_or_triangle_two

theorem odd_order33_t31_h29_D4_nonadjacent_triangle_three_ordinary_contained_marks_flip_creates_D4_or_triangle_two
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {x a : V} (hx4 : (cutNbrs G x).card=4)
    (ha3 : (cutNbrs G a).card=3) (haT : triangleCount G a=3) (hax : ¬G.Adj a x)
    (hSmall : oddEffectiveFragile G c (!q)=∅)
    (hLarge : oddEffectiveFragile G c q={x,a})
    (hMarks : cutNbrs G a ∩ highSide G c (!q) ⊆ cutNbrs G x) :
    let d := Function.update c x (!c x)
    ∃ w ∈ oddEffectiveFragile G d (!q), w≠x ∧
      ((cutNbrs G w).card=4 ∨ ((cutNbrs G w).card=3 ∧ triangleCount G w=2)) := by
  classical
  let d := Function.update c x (!c x)
  let A := highSide G c q
  let B := highSide G c (!q)
  change ∃ w ∈ oddEffectiveFragile G d (!q), w≠x ∧
    ((cutNbrs G w).card=4 ∨ ((cutNbrs G w).card=3 ∧ triangleCount G w=2))
  have hxF : x∈oddEffectiveFragile G c q := hLarge.symm ▸ mem_insert_self _ _
  have haF : a∈oddEffectiveFragile G c q :=
    hLarge.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hxA,_⟩ := mem_filter.mp hxF
  obtain ⟨haA,haR⟩ := mem_filter.mp haF
  obtain ⟨hxH,hxC⟩ := highSide_mem.mp hxA
  have haxne : a≠x := by
    intro h
    rw [h,hx4] at ha3
    omega
  obtain ⟨hd,_,hEQ,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF c hMax q hA hxF hx4
  have hxDF : x ∈ oddEffectiveFragile G d (!q) :=
    (mem_filter.mp (hEQ.symm ▸ mem_insert_self _ _)).1
  have hxD := (mem_filter.mp hxDF).1
  have hSideBig : highSide G d (!q) = insert x B := odd_transport_flip_to_small G c q hxA
  have hSide : highSide G d q = A.erase x := by
    ext w
    rw [highSide_mem,mem_erase,highSide_mem]
    by_cases h : w=x
    · subst w
      cases q <;> simp [d,hxH,hxC]
    · simp [d,h]
  have haD : a∈highSide G d q := hSide.symm ▸ mem_erase.mpr ⟨haxne,haA⟩
  have haEq : cutNbrs G a \ highSide G d q = cutNbrs G a \ A := by
    ext t
    by_cases h : t=x
    · subst t
      have hNo : x ∉ cutNbrs G a := fun g=>hax (mem_cutNbrs.mp g)
      simp [hNo]
    · simp [h,hSide]
  have hNewSmall : oddEffectiveFragile G d q = {a} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro hw
      obtain ⟨hwA,hwR⟩ := mem_filter.mp hw
      change w ∈ highSide G d q at hwA
      change (cutNbrs G w\highSide G d q).card=2 at hwR
      rw [hSide,mem_erase] at hwA
      have hSub : cutNbrs G w\A ⊆ cutNbrs G w\highSide G d q := by
        intro t ht
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,?_⟩
        rw [hSide]
        exact fun e=>(mem_sdiff.mp ht).2 (mem_erase.mp e).2
      have hHi := (card_le_card hSub).trans_eq hwR
      obtain ⟨u,z,hu,hz,huz,hwu,hwz⟩ := highSide_omit G c hMax q w hwA.2
      have hLo : 1<(cutNbrs G w\A).card :=
        one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,hu⟩,
          z,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwz,hz⟩,huz⟩
      have hw2 : (cutNbrs G w\A).card=2 := by omega
      have hwF : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hwA.2,hw2⟩
      exact mem_singleton.mp ((mem_insert.mp (hLarge ▸ hwF)).resolve_left hwA.1)
    · rintro rfl
      exact mem_filter.mpr ⟨haD,by rw [haEq]; exact haR⟩
  have hInv : Function.update d x (!d x) = c := by
    funext w
    by_cases hw : w=x
    · subst w
      simp [d]
    · simp [d,hw]
  by_contra hNo
  have hNewLarge : oddEffectiveFragile G d (!q) = {x} := by
    ext w
    rw [mem_singleton]
    constructor
    · intro hw
      by_contra hne
      have hwH := (highSide_mem.mp (mem_filter.mp hw).1).1
      have hGe := mem_highVertices.mp hwH
      have hLe := odd_fragile_degree_at_most_four G d hd (!q) hw
      have hn4 : (cutNbrs G w).card≠4 := fun h=>hNo ⟨w,hw,hne,Or.inl h⟩
      have hw3 : (cutNbrs G w).card=3 := by omega
      have hNT2 : triangleCount G w≠2 := fun h=>hNo ⟨w,hw,hne,Or.inr ⟨hw3,h⟩⟩
      obtain ⟨_,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
      have hLo := hCount w hwH
      have hUp := triangleCount_le_choose_cutNbrs G w
      rw [hw3,show (3:ℕ).choose 2=3 by decide] at hUp
      have hwT : triangleCount G w=3 := by omega
      have he := hInj hwH (highSide_mem.mp haA).1 (hwT.trans haT.symm)
      exact Finset.disjoint_left.mp (highSides_disjoint G d q) haD (he ▸ (mem_filter.mp hw).1)
    · exact fun he=>he.symm ▸ hxDF
  apply odd_order33_t31_h29_marked_D4_flip_impossible G hc hShape hn hh ht hF c hMax q hA
    x hx4 hxF
  · intro b hb hR
    have hF' : b∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hb,hR⟩
    simp [hSmall] at hF'
  · intro b hb hR
    have hF' : b∈oddEffectiveFragile G d q := mem_filter.mpr ⟨hb,hR⟩
    have he := mem_singleton.mp (hNewSmall ▸ hF')
    subst b
    refine ⟨hax,?_⟩
    intro y hy hNot hay
    change y∈highSide G d (!q) at hy
    rw [hSideBig,mem_insert] at hy
    rcases hy with h|h
    · exact hax (h ▸ hay)
    · exact hNot (mem_cutNbrs.mp (hMarks (mem_inter.mpr ⟨mem_cutNbrs.mpr hay,h⟩)))
  · intro w hw hR b hb hwb
    have hwF : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hw,hR⟩
    rcases mem_insert.mp (hLarge ▸ hwF) with h|h
    · exact h ▸ hwb
    · have h' := mem_singleton.mp h
      exact mem_cutNbrs.mp (hMarks (mem_inter.mpr ⟨mem_cutNbrs.mpr (h' ▸ hwb),hb⟩))
  · intro w hw hR b _ hwb
    have hwF : w∈oddEffectiveFragile G d (!q) := mem_filter.mpr ⟨hw,hR⟩
    exact (mem_singleton.mp (hNewLarge ▸ hwF)) ▸ hwb
  · intro b hb hR hbx _ _ _ _
    have hb' := odd_single_d4_old_B_row_three_new_fragile G c q hxA hb hR hbx
    exact (hbx.ne (mem_singleton.mp (hNewLarge ▸ hb'))).elim
  · intro b hb hR hbx _ _ _ _
    have hb' : b∈highSide G d (!(!q)) := by simpa only [Bool.not_not] using hb
    have hR' : (cutNbrs G b \ highSide G d (!(!q))).card=3 := by
      simpa only [Bool.not_not] using hR
    have hf := odd_single_d4_old_B_row_three_new_fragile G d (!q) hxD hb' hR' hbx
    rw [hInv,Bool.not_not,hLarge,mem_insert,mem_singleton] at hf
    exact (hf.elim (fun h=>hbx.ne h) (fun h=>hax (h ▸ hbx))).elim

#print axioms odd_order33_t31_h29_D4_nonadjacent_triangle_three_ordinary_contained_marks_flip_creates_D4_or_triangle_two

private theorem odd_transport_small_fragile_joins_large_after_flip
    (G : SimpleGraph V) (c : V→Bool) (q : Bool) {x w : V}
    (hx : x ∈ highSide G c q) (hw : w ∈ oddEffectiveFragile G c (!q))
    (hMax : ∀ e,cutScore G e≤cutScore G c)
    (hTie : (cutNbrs G x).card = 2*(crossNbrs G c x).card) :
    w ∈ oddEffectiveFragile G (Function.update c x (!c x)) (!q) := by
  let d := Function.update c x (!c x)
  have hd := odd_transport_flip_maximum G c hMax x hTie
  have hSide : highSide G d (!q) = insert x (highSide G c (!q)) :=
    odd_transport_flip_to_small G c q hx
  obtain ⟨hwS,hwR⟩ := mem_filter.mp hw
  have hwS' : w ∈ highSide G d (!q) := hSide.symm ▸ mem_insert_of_mem hwS
  have hSub : cutNbrs G w \ highSide G d (!q) ⊆ cutNbrs G w \ highSide G c (!q) := by
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun h=>(mem_sdiff.mp hy).2
      (hSide.symm ▸ mem_insert_of_mem h)⟩
  have hHi := (card_le_card hSub).trans_eq hwR
  obtain ⟨u,v,hu,hv,huv,hwu,hwv⟩ := highSide_omit G d hd (!q) w hwS'
  have hLo : 1 < (cutNbrs G w \ highSide G d (!q)).card :=
    one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,hu⟩,
      v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwv,hv⟩,huv⟩
  change w ∈ oddEffectiveFragile G d (!q)
  exact mem_filter.mpr ⟨hwS',by omega⟩

/-- Actual canonical (33,31,29) three-way normal form. Either a maximum cut
has two large-side degree-four effective fragiles, or one large-side D4
and a large-side ordinary fragile with triangle count two, or the only
other effective fragile is a large-side ordinary with triangle count
three, nonadjacent to the D4 and with a mark outside its crossing row. -/
theorem odd_order33_t31_h29_exists_maxcut_D4_triangle_refined_normal_form
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15) :
    ∃ d : V→Bool, ∃ b : Bool, (∀ e, cutScore G e≤cutScore G d) ∧
      (highSide G d b).card=15 ∧
      ∃ x ∈ oddEffectiveFragile G d b, (cutNbrs G x).card=4 ∧
        ∃ a ∈ oddEffectiveFragile G d b, a≠x ∧
          ((cutNbrs G a).card=4 ∨ ((cutNbrs G a).card=3 ∧ triangleCount G a=2) ∨
            ((cutNbrs G a).card=3 ∧ triangleCount G a=3 ∧ ¬G.Adj a x ∧
              ¬(cutNbrs G a ∩ highSide G d (!b) ⊆ cutNbrs G x) ∧
              oddEffectiveFragile G d (!b)=∅ ∧ oddEffectiveFragile G d b={x,a} ∧
              (∀ w∈highSide G d (!b), G.Adj w x → G.Adj w a →
                4 ≤ (cutNbrs G w \ highSide G d (!b)).card))) := by
  classical
  let good := fun a : V => (cutNbrs G a).card=4 ∨
    ((cutNbrs G a).card=3 ∧ triangleCount G a=2)
  by_cases hGood : ∃ d : V→Bool, ∃ b : Bool, (∀ e, cutScore G e≤cutScore G d) ∧
      (highSide G d b).card=15 ∧
      ∃ x ∈ oddEffectiveFragile G d b, (cutNbrs G x).card=4 ∧
        ∃ a ∈ oddEffectiveFragile G d b, a≠x ∧ good a
  · obtain ⟨d,b,hd,hb,x,hx,hx4,a,ha,hne,haGood⟩ := hGood
    rcases haGood with h|h
    · exact ⟨d,b,hd,hb,x,hx,hx4,a,ha,hne,Or.inl h⟩
    · exact ⟨d,b,hd,hb,x,hx,hx4,a,ha,hne,Or.inr (Or.inl h)⟩
  obtain ⟨d,b,hd,hb,x,hx,hx4,a,ha,hne,_⟩ :=
    odd_order33_t31_h29_exists_maxcut_with_two_large_fragiles_one_D4 G hc hShape hn hh ht hF
      c hMax q hA
  obtain ⟨_,hCount,hCountInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hDegT {e : V→Bool} {p : Bool} (he : ∀ f,cutScore G f≤cutScore G e)
      {z : V} (hz : z∈oddEffectiveFragile G e p) (hNG : ¬good z) :
      (cutNbrs G z).card=3 ∧ triangleCount G z=3 := by
    have hzH := (highSide_mem.mp (mem_filter.mp hz).1).1
    have hLoD := mem_highVertices.mp hzH
    have hHiD := odd_fragile_degree_at_most_four G e he p hz
    have hNo4 : (cutNbrs G z).card≠4 := fun h=>hNG (Or.inl h)
    have hd3 : (cutNbrs G z).card=3 := by omega
    have hNT : triangleCount G z≠2 := fun h=>hNG (Or.inr ⟨hd3,h⟩)
    have hLo := hCount z hzH
    have hUp := triangleCount_le_choose_cutNbrs G z
    rw [hd3,show (3:ℕ).choose 2=3 by decide] at hUp
    exact ⟨hd3,by omega⟩
  have hNoGoodL (z : V) (hz : z∈oddEffectiveFragile G d b) (hzx : z≠x) :
      ¬good z := fun h=>hGood ⟨d,b,hd,hb,x,hx,hx4,z,hz,hzx,h⟩
  obtain ⟨ha3,haT⟩ := hDegT hd ha (hNoGoodL a ha hne)
  let e := Function.update d x (!d x)
  obtain ⟨he,he15,hEQ,_⟩ := odd_order33_t31_h29_large_degree_four_fragile_flip_profile
    G hc hShape hn hh ht hF d hd b hb hx hx4
  have hxe : x∈oddEffectiveFragile G e (!b) :=
    (mem_filter.mp (hEQ.symm ▸ mem_insert_self _ _)).1
  have hNoGoodNew (z : V) (hz : z∈oddEffectiveFragile G e (!b)) (hzx : z≠x) :
      ¬good z := fun h=>hGood ⟨e,!b,he,he15,x,hxe,hx4,z,hz,hzx,h⟩
  have hSmall : oddEffectiveFragile G d (!b)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hxA := (mem_filter.mp hx).1
    have hwB := (mem_filter.mp hw).1
    have hwne : w≠x := fun h=>Finset.disjoint_left.mp (highSides_disjoint G d b) hxA (h ▸ hwB)
    have hxTie := (odd_degree_four_fragile_avoids_pendant_and_split_lows G d hd b hx hx4).1
    have hwe : w∈oddEffectiveFragile G e (!b) :=
      odd_transport_small_fragile_joins_large_after_flip G d b hxA hw hd hxTie
    obtain ⟨_,hwT⟩ := hDegT he hwe (hNoGoodNew w hwe hwne)
    have haA := (mem_filter.mp ha).1
    have heq : w=a := hCountInj (highSide_mem.mp hwB).1 (highSide_mem.mp haA).1
      (hwT.trans haT.symm)
    exact Finset.disjoint_left.mp (highSides_disjoint G d b) haA (heq ▸ hwB)
  have hLarge : oddEffectiveFragile G d b={x,a} := by
    ext w
    rw [mem_insert,mem_singleton]
    constructor
    · intro hw
      by_cases h : w=x
      · exact Or.inl h
      · obtain ⟨_,hwT⟩ := hDegT hd hw (hNoGoodL w hw h)
        exact Or.inr (hCountInj (highSide_mem.mp (mem_filter.mp hw).1).1
          (highSide_mem.mp (mem_filter.mp ha).1).1 (hwT.trans haT.symm))
    · rintro (rfl|rfl) <;> assumption
  have hNotAdj : ¬G.Adj a x := by
    intro h
    obtain ⟨w,hw,hwne,hwGood⟩ :=
      odd_order33_t31_h29_D4_adjacent_triangle_three_ordinary_flip_creates_D4_or_triangle_two
        G hc hShape hn hh ht hF d hd b hb hx4 ha3 haT h hSmall hLarge
    exact hNoGoodNew w hw hwne hwGood
  have hNotMarks : ¬(cutNbrs G a ∩ highSide G d (!b) ⊆ cutNbrs G x) := by
    intro h
    obtain ⟨w,hw,hwne,hwGood⟩ :=
      odd_order33_t31_h29_D4_nonadjacent_triangle_three_ordinary_contained_marks_flip_creates_D4_or_triangle_two
        G hc hShape hn hh ht hF d hd b hb hx4 ha3 haT hNotAdj hSmall hLarge h
    exact hNoGoodNew w hw hwne hwGood
  have hShared : ∀ w∈highSide G d (!b), G.Adj w x → G.Adj w a →
      4 ≤ (cutNbrs G w \ highSide G d (!b)).card := by
    intro w hw hwx hwa
    by_contra h
    have hR2 : 2 ≤ (cutNbrs G w \ highSide G d (!b)).card := by
      obtain ⟨u,v,hu,hv,huv,hwu,hwv⟩ := highSide_omit G d hd (!b) w hw
      exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,hu⟩,
        v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwv,hv⟩,huv⟩
    have hRne : (cutNbrs G w \ highSide G d (!b)).card ≠ 2 := by
      intro h
      have hwF : w∈oddEffectiveFragile G d (!b) := mem_filter.mpr ⟨hw,h⟩
      simp [hSmall] at hwF
    have hR3 : (cutNbrs G w \ highSide G d (!b)).card=3 := by omega
    have hwe : w ∈ oddEffectiveFragile G e (!b) :=
      odd_single_d4_old_B_row_three_new_fragile G d b (mem_filter.mp hx).1 hw hR3 hwx
    obtain ⟨hw3,hwT⟩ := hDegT he hwe (hNoGoodNew w hwe hwx.ne)
    exact hNotAdj (odd_single_d4_degree3_triangle3_clique G hw3 hwT hwa hwx hne)
  exact ⟨d,b,hd,hb,x,hx,hx4,a,ha,hne,Or.inr (Or.inr
    ⟨ha3,haT,hNotAdj,hNotMarks,hSmall,hLarge,hShared⟩)⟩

#print axioms odd_order33_t31_h29_exists_maxcut_D4_triangle_refined_normal_form

end Wowii384b.Kernel
