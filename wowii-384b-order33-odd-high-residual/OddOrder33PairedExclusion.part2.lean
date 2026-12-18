      (let T := univ.filter (fun i => y i∈highSide G c (!q))
       Set.InjOn x (T : Set (Fin 3)) ∧
       ((T=univ ∧ Function.Injective x ∧ Function.Injective y) ∨
        (T=univ ∧ Function.Injective x ∧ (T.image y).card=2) ∨
        (T.card=2 ∧ (T.image y).card=2))) := by
  obtain ⟨x,y,l,hl,hImg,hx,hy,hxy,hL,_⟩ :=
    odd_order33_t31_h29_large_support_frame G hc hShape hN hH hT hF c hMax q hA hInd
  have hLow (i : Fin 3) : l i∈lowTwo G := hImg ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hPack := odd_order33_t31_h29_frame_image_packing G hH hT hF c hMax q hA x y l hl hLow hx hL hInd
  exact ⟨x,y,l,hl,hImg,hx,hy,hxy,hL,
    odd_fin3_support_frame_packing_restrictions _ _ (highSides_disjoint G c q) x y hPack⟩


theorem odd_repeated_small_support_tie_creates_same_side_low [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hB : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2)
    (hF : Fails G)
    {v l m x z y : V} (hv : v∈highSide G c q)
    (hl : l∈lowTwo G) (hm : m∈lowTwo G) (hlm : l≠m) (hAdj : ¬G.Adj l m)
    (hx : x∈highSide G c q) (hz : z∈highSide G c q) (hy : y∈highSide G c (!q))
    (hL : cutNbrs G l={x,y}) (hM : cutNbrs G m={z,y})
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    ∃ f : V → Bool, (∀ d, cutScore G d≤cutScore G f) ∧
      (highSide G f (!q)).card+1=((countSet G).card+1)/2 ∧
      ∃ u∈lowTwo G, ∃ s t : V, s∈highSide G f (!q) ∧ t∈highSide G f (!q) ∧ cutNbrs G u={s,t} := by
  rcases odd_repeated_small_support_restricts_large_tie G c hMax q hB hF hv hl hm hlm hAdj hx hz hy hL hM hTie
    with rfl|rfl
  · obtain ⟨hfMax,hNew⟩ := odd_selected_cut_flip_larger G c hMax q hx hTie
    have hxB : v∉highSide G c (!q) := fun h=>Finset.disjoint_left.mp (highSides_disjoint G c q) hx h
    refine ⟨_,hfMax,by rw [hNew,card_insert_of_notMem hxB]; omega,l,hl,v,y,?_,?_,hL⟩
    · rw [hNew]; exact mem_insert_self _ _
    · rw [hNew]; exact mem_insert_of_mem hy
  · obtain ⟨hfMax,hNew⟩ := odd_selected_cut_flip_larger G c hMax q hz hTie
    have hzB : v∉highSide G c (!q) := fun h=>Finset.disjoint_left.mp (highSides_disjoint G c q) hz h
    refine ⟨_,hfMax,by rw [hNew,card_insert_of_notMem hzB]; omega,m,hm,v,y,?_,?_,hM⟩
    · rw [hNew]; exact mem_insert_self _ _
    · rw [hNew]; exact mem_insert_of_mem hy

#print axioms odd_repeated_small_support_tie_creates_same_side_low


theorem odd_paired_support_effective_outside_at_least_three [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    {a b s : V} (hsH : s∈highVertices G)
    (ha : a∈lowTwo G) (hb : b∈lowTwo G)
    (haN : cutNbrs G a={b,s}) (hbN : cutNbrs G b={a,s}) :
    3≤((cutNbrs G s)\highSide G c (c s)).card := by
  let A := highSide G c (c s)
  have haAdj : G.Adj a s := mem_cutNbrs.mp (by rw [haN]; simp)
  have hbAdj : G.Adj b s := mem_cutNbrs.mp (by rw [hbN]; simp)
  have hC3 (d : V → Bool) (hD : ∀ f, cutScore G f≤cutScore G d)
      (u : V) (huLow : u∈lowTwo G) (huS : G.Adj u s)
      (hu : d u=d s) (hAgree : ∀ v∈highVertices G, d v=c v) :
      3≤((cutNbrs G s)\A).card := by
    have hSub : crossNbrs G d s ⊆ ((cutNbrs G s)\A).erase u := by
      intro v hv
      obtain ⟨hadj,hCross⟩ := mem_crossNbrs.mp hv
      refine mem_erase.mpr ⟨fun e=>hCross (e.symm ▸ hu.symm),mem_sdiff.mpr ⟨mem_cutNbrs.mpr hadj,?_⟩⟩
      intro hA
      obtain ⟨hH,hC⟩ := highSide_mem.mp hA
      exact hCross ((hAgree s hsH).trans (hC.symm.trans (hAgree v hH).symm))
    have hOut : u∉A := by
      intro h
      have hHigh := mem_highVertices.mp (highSide_mem.mp h).1
      have hLow := mem_lowTwo.mp huLow
      omega
    have huMem : u∈(cutNbrs G s)\A := mem_sdiff.mpr ⟨mem_cutNbrs.mpr huS.symm,hOut⟩
    have hLe := card_le_card hSub
    rw [card_erase_of_mem huMem] at hLe
    have hSt := maximal_cut_stable G d hD s
    have hHi := mem_highVertices.mp hsH
    omega
  by_cases hAS : c a=c s
  · exact hC3 c hMax a ha haAdj hAS (fun _ _ => rfl)
  by_cases hBS : c b=c s
  · exact hC3 c hMax b hb hbAdj hBS (fun _ _ => rfl)
  have hAB : c a=c b := (Bool.eq_not_of_ne hAS).trans (Bool.eq_not_of_ne hBS).symm
  have hCross : crossNbrs G c a={s} := by
    ext v
    rw [mem_crossNbrs,mem_singleton]
    constructor
    · rintro ⟨hadj,hne⟩
      have h := mem_cutNbrs.mpr hadj
      rw [haN,mem_insert,mem_singleton] at h
      exact h.resolve_left (fun he => hne (he.symm ▸ hAB))
    · rintro rfl
      exact ⟨haAdj,hAS⟩
  let d := Function.update c a (!c a)
  have hOld : rowCost G c a=1 := by rw [rowCost_eq_card,hCross,card_singleton]
  have hNew : rowCost G d a=1 := by
    have he := flip_row_sum G c a
    change rowCost G c a+rowCost G d a=(cutNbrs G a).card at he
    rw [hOld,mem_lowTwo.mp ha] at he
    omega
  have hSame : cutScore G c=cutScore G d := by
    rw [cutScore_split G c a,cutScore_split G d a,maxCut_flip_sub G c a,hOld,hNew]
  have hDMax (f : V → Bool) : cutScore G f≤cutScore G d := (hMax f).trans_eq hSame
  have hDa : d a=d s := by
    change Function.update c a (!c a) a = Function.update c a (!c a) s
    rw [Function.update_self,Function.update_of_ne haAdj.ne.symm]
    exact (Bool.eq_not_of_ne (Ne.symm hAS)).symm
  have hAgree (v : V) (hv : v∈highVertices G) : d v=c v := by
    have hne : v≠a := by
      intro e
      subst v
      have hHigh := mem_highVertices.mp hv
      have hLow := mem_lowTwo.mp ha
      omega
    simp [d,hne]
  exact hC3 d hDMax a ha haAdj hDa hAgree

theorem odd_paired_lows_restrict_large_tie [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hB : (highSide G c (!q)).card+2=((countSet G).card+1)/2)
    (hF : Fails G)
    {v a b s : V} (hv : v∈highSide G c q)
    (ha : a∈lowTwo G) (hb : b∈lowTwo G) (hs : s∈highSide G c q)
    (haN : cutNbrs G a={b,s}) (hTie : (cutNbrs G v).card=2*(crossNbrs G c v).card) :
    v=s := by
  by_contra hne
  let f := Function.update c v (!c v)
  let A := highSide G f (!q)
  obtain ⟨hfMax,hNew⟩ := odd_selected_cut_flip_larger G c hMax q hv hTie
  change A=insert v (highSide G c (!q)) at hNew
  have hD := highSides_disjoint G c q
  have hvB : v∉highSide G c (!q) := fun h => Finset.disjoint_left.mp hD hv h
  have hA : A.card+1=((countSet G).card+1)/2 := by
    rw [hNew,card_insert_of_notMem hvB]
    omega
  have hOut (t : V) (ht : t∈lowTwo G) : t∉A := by
    intro h
    have h1 := mem_highVertices.mp (highSide_mem.mp h).1
    have h2 := mem_lowTwo.mp ht
    omega
  have hsOut : s∉A := by
    rw [hNew,mem_insert]
    exact fun h=>h.elim (fun e => hne e.symm) (Finset.disjoint_left.mp hD hs)
  have hbs : b≠s := by
    intro e
    subst b
    have h1 := mem_highVertices.mp (highSide_mem.mp hs).1
    have h2 := mem_lowTwo.mp hb
    omega
  obtain ⟨w,hw,hadj⟩ := odd_large_omission_must_meet_support G A (highSide_omit G f hfMax (!q))
    hA hF (hOut a ha) ⟨b,s,hbs,mem_cutNbrs.mp (by rw [haN]; simp),mem_cutNbrs.mp (by rw [haN]; simp)⟩
  have h := mem_cutNbrs.mpr hadj.symm
  rw [haN,mem_insert,mem_singleton] at h
  exact h.elim (fun e => hOut b hb (e ▸ hw)) (fun e => hsOut (e ▸ hw))

#print axioms odd_paired_support_effective_outside_at_least_three
#print axioms odd_paired_lows_restrict_large_tie


theorem odd_order33_t31_h29_adjacent_low_fragile_budgets [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V=33) (hH : (highVertices G).card=29)
    (hT : (countSet G).card=31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15)
    {a b : V} (ha : a∈lowTwo G) (hb : b∈lowTwo G) (hab : G.Adj a b) :
    let F := oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)
    F.card≤2 ∧ ∀ v∈F, (cutNbrs G v).card=3 ∧
      (triangleCount G v=2 ∨ triangleCount G v=3) ∧ cutNbrs G v⊆highVertices G := by
  classical
  let F := oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q)
  let A := highSide G c q
  let B := highSide G c (!q)
  have hSum := highSide_card_add G c q
  have hAs : A.card+1=((countSet G).card+1)/2 := by change A.card=15 at hA; omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by
    change A.card+B.card=(highVertices G).card at hSum
    change A.card=15 at hA
    omega
  obtain ⟨hZero,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨zz,zw,hZ,_,hPart,hCover⟩ := odd_canonical_zero_partition G hShape hZero
  obtain ⟨s,w,x,y,hs,hw,hwa,hwb,hx,hy,hsx,haN,hbN,hwN,_⟩ :=
    odd_order33_t31_h29_adjacent_low_baseline G hc hShape hN hH hT hF c hMax q hA ha hb hab
  have hLow3 : lowTwo G=({a,b,w}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hw)))
      (by simp [hab.ne,hwa.symm,hwb.symm]; omega)
  have hSHigh := (highSide_mem.mp hs).1
  have hSPair := odd_paired_support_effective_outside_at_least_three G c hMax hSHigh ha hb haN hbN
  have hsNot (j : Bool) : s∉oddEffectiveFragile G c j := by
    intro he
    have hsQ := (highSide_mem.mp (mem_filter.mp he).1).2
    rw [hsQ,(mem_filter.mp he).2] at hSPair
    omega
  have hFhigh : F⊆highVertices G := by
    intro v hv
    rcases mem_union.mp hv with h|h <;> exact (highSide_mem.mp (mem_filter.mp h).1).1
  have hMain (v : V) (hv : v∈F) : (cutNbrs G v).card=3 ∧
      (triangleCount G v=2 ∨ triangleCount G v=3) ∧ cutNbrs G v⊆highVertices G := by
    have hVH := hFhigh hv
    have hDeg : (cutNbrs G v).card=3 := by
      rcases mem_union.mp hv with h|h
      · have hHi := odd_fragile_degree_at_most_four G c hMax q h
        have hLo := mem_highVertices.mp hVH
        by_contra hn
        have h4 : (cutNbrs G v).card=4 := by omega
        have hTie := (odd_degree_four_fragile_avoids_pendant_and_split_lows G c hMax q h h4).1
        have he := odd_paired_lows_restrict_large_tie G c hMax q hBs hF (mem_filter.mp h).1 ha hb hs haN hTie
        exact hsNot q (he ▸ h)
      · exact odd_small_fragile_degree_three G c hMax q hAs hF h
    have htLo := hCount v hVH
    have htHi := triangleCount_le_choose_cutNbrs G v
    rw [hDeg] at htHi
    have h3 : (3:ℕ).choose 2=3 := by decide
    rw [h3] at htHi
    have hVal : triangleCount G v=2 ∨ triangleCount G v=3 := by omega
    refine ⟨hDeg,hVal,?_⟩
    intro u hu
    rcases hCover u with huH | huLow | he
    · exact huH
    · have hN' := mem_cutNbrs.mpr (mem_cutNbrs.mp hu).symm
      rw [hLow3,mem_insert,mem_insert,mem_singleton] at huLow
      rcases huLow with rfl|rfl|rfl
      · rw [haN,mem_insert,mem_singleton] at hN'
        rcases hN' with rfl|rfl
        · have h1 := mem_highVertices.mp hVH
          have h2 := mem_lowTwo.mp hb
          omega
        · exact ((mem_union.mp hv).elim (hsNot q) (hsNot (!q))).elim
      · rw [hbN,mem_insert,mem_singleton] at hN'
        rcases hN' with rfl|rfl
        · have h1 := mem_highVertices.mp hVH
          have h2 := mem_lowTwo.mp ha
          omega
        · exact ((mem_union.mp hv).elim (hsNot q) (hsNot (!q))).elim
      · have hColors : c x≠c y := by
          rw [(highSide_mem.mp hx).2,(highSide_mem.mp hy).2]
          cases q <;> decide
        have h3' := lowTwo_support_effective_outside_at_least_three G c hMax hw hVH hwN hColors
          (mem_cutNbrs.mp hu).symm
        rcases mem_union.mp hv with h|h
        · obtain ⟨hVA,hRow⟩ := mem_filter.mp h
          rw [(highSide_mem.mp hVA).2,hRow] at h3'
          omega
        · obtain ⟨hVB,hRow⟩ := mem_filter.mp h
          rw [(highSide_mem.mp hVB).2,hRow] at h3'
          omega
    · subst u
      have he := triangle_count_le_of_low_neighbor G v zz (mem_cutNbrs.mp hu)
      rw [hDeg,hZ,card_singleton] at he
      have hOne : (3-1:ℕ).choose 2+(1-1) = 1 := by decide
      rw [hOne] at he
      omega
  have hi : F.image (triangleCount G)⊆({2,3}:Finset ℕ) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    simpa only [mem_insert,mem_singleton] using (hMain v hv).2.1
  have hCard := card_le_card hi
  rw [card_image_of_injOn (hInj.mono (show (F : Set V)⊆highVertices G from hFhigh))] at hCard
  exact ⟨by simpa using hCard,hMain⟩

#print axioms odd_order33_t31_h29_adjacent_low_fragile_budgets


theorem odd_paired_two_baseline_regular_internal_le_one [Fintype V]
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hAs : (highSide G c q).card+1=((countSet G).card+1)/2)
    (hBs : (highSide G c (!q)).card+2=((countSet G).card+1)/2) (hF : Fails G)
    {a b s : V} (ha : a∈lowTwo G) (hb : b∈lowTwo G) (hs : s∈highSide G c q)
    (haN : cutNbrs G a={b,s})
    (hBase : CanOmit G (insert a (highSide G c (!q)))) :
    (∀ v∈highSide G c q, v≠s →
       (∀ w∈oddEffectiveFragile G c (!q), ¬G.Adj w v) →
       (cutNbrs G v∩highSide G c q).card≤1) ∧
    (∀ v∈highSide G c (!q),
       (∀ w∈oddEffectiveFragile G c q, ¬G.Adj w v) →
       (cutNbrs G v∩highSide G c (!q)).card≤1) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let P := insert a B
  have hAB := highSides_disjoint G c q
  have hAH : A⊆highVertices G := fun _ hv => (highSide_mem.mp hv).1
  have hBH : B⊆highVertices G := fun _ hv => (highSide_mem.mp hv).1
  have hLowNot (v : V) (hv : v∈lowTwo G) : v∉highVertices G := by
    intro hh
    have h1 := mem_lowTwo.mp hv
    have h2 := mem_highVertices.mp hh
    omega
  have haB : a∉B := fun h => hLowNot a ha (hBH h)
  have haA : a∉A := fun h => hLowNot a ha (hAH h)
  have hbB : b∉B := fun h => hLowNot b hb (hBH h)
  have hbA : b∉A := fun h => hLowNot b hb (hAH h)
  have hPs : P.card+1=((countSet G).card+1)/2 := by
    change (insert a B).card+1 = _
    rw [card_insert_of_notMem haB]
    omega
  have hNoLowB (w : V) (hw : w∈B) : ¬ G.Adj w a := by
    intro h
    have he := mem_cutNbrs.mpr h.symm
    rw [haN,mem_insert,mem_singleton] at he
    exact he.elim (fun e=>hbB (e ▸ hw))
      (fun e=>Finset.disjoint_left.mp hAB hs (e ▸ hw))
  have hH (D : Finset V) (hO : CanOmit G D) (v : V) (hv : v∈D) :
      2≤((cutNbrs G v)\D).card := by
    obtain ⟨u,w,hu,hw,huw,hvu,hvw⟩ := hO v hv
    exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvu,hu⟩,
      w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvw,hw⟩,huw⟩
  constructor
  · intro v hv hvs hReg
    change v∈A at hv
    by_contra hFail
    obtain ⟨u,hu,w,hw,huw⟩ := one_lt_card.mp (Nat.lt_of_not_ge hFail)
    obtain ⟨huN,huA⟩ := mem_inter.mp hu
    obtain ⟨hwN,hwA⟩ := mem_inter.mp hw
    have hOut (r : V) (hr : r∈A) : r∉P := by
      intro h
      rcases mem_insert.mp h with h|h
      · exact haA (h ▸ hr)
      · exact Finset.disjoint_left.mp hAB hr h
    refine odd_regular_add_one_failure G P hBase hF hPs (hOut v hv) (hOut u huA) (hOut w hwA)
      (mem_cutNbrs.mp huN).ne.symm (mem_cutNbrs.mp hwN).ne.symm huw
      (mem_cutNbrs.mp huN) (mem_cutNbrs.mp hwN) ?_
    intro t ht htv
    rcases mem_insert.mp ht with rfl|htB
    · have he := mem_cutNbrs.mpr htv
      rw [haN,mem_insert,mem_singleton] at he
      exact (he.elim (fun e=>hbA (e ▸ hv)) hvs).elim
    · have hEq : cutNbrs G t\P = cutNbrs G t\B := by
        ext r
        simp only [P,mem_sdiff,mem_insert,not_or]
        constructor
        · exact fun h => ⟨h.1,h.2.2⟩
        · exact fun h => ⟨h.1,fun he => hNoLowB t htB (he ▸ mem_cutNbrs.mp h.1),h.2⟩
      rw [hEq]
      have hLo := hH B (highSide_omit G c hMax (!q)) t htB
      have hn : ((cutNbrs G t)\B).card≠2 := fun e =>
        hReg t (mem_filter.mpr ⟨htB,e⟩) htv
      omega
  · intro v hv hReg
    change v∈B at hv
    by_contra hFail
    obtain ⟨u,hu,w,hw,huw⟩ := one_lt_card.mp (Nat.lt_of_not_ge hFail)
    obtain ⟨huN,huB⟩ := mem_inter.mp hu
    obtain ⟨hwN,hwB⟩ := mem_inter.mp hw
    have hOut (r : V) (hr : r∈B) : r∉A := fun h=>Finset.disjoint_left.mp hAB h hr
    refine odd_regular_add_one_failure G A (highSide_omit G c hMax q) hF hAs (hOut v hv)
      (hOut u huB) (hOut w hwB) (mem_cutNbrs.mp huN).ne.symm (mem_cutNbrs.mp hwN).ne.symm
      huw (mem_cutNbrs.mp huN) (mem_cutNbrs.mp hwN) ?_
    intro t ht htv
    have hLo := hH A (highSide_omit G c hMax q) t ht
    have hn : ((cutNbrs G t)\A).card≠2 := fun e => hReg t (mem_filter.mpr ⟨ht,e⟩) htv
    omega

#print axioms odd_paired_two_baseline_regular_internal_le_one

#print axioms odd_order33_t31_h29_independent_support_trichotomy

#print axioms odd_fin3_support_frame_packing_restrictions
#print axioms odd_order33_t31_h29_frame_image_packing
#print axioms odd_hall_mark_gap
#print axioms order33_t31_h29_hall_marks_of_independent_low_subset
#print axioms odd_support_marks_of_exact_pairs
#print axioms odd_order33_t31_h29_large_support_frame
#print axioms odd_canOmit_replace_supports
#print axioms odd_support_mark_omission_bound
#print axioms odd_two_split_lows_cannot_share_large_support
#print axioms odd_high_side_sizes
#print axioms odd_large_omission_must_meet_support
#print axioms odd_canonical_zero_partition
#print axioms odd_canonical_low_components_meet_large_maxcut_side
#print axioms order33_t31_h29_split_singleton_exists
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def oddPairBlockers (G : SimpleGraph V) (B : Finset V) (u v : V) : Finset V := by
  classical
  exact B.filter (fun t => ((cutNbrs G t)\B).card=3 ∧ G.Adj t u ∧ G.Adj t v)

theorem odd_retarget_two_original_blockers_required
    (G : SimpleGraph V) (B : Finset V) (hBase : CanOmit G B)
    (hBs : B.card+1=((countSet G).card+1)/2) (hF : Fails G)
    {u v x u₀ v₀ : V} (hu : u∉B) (hv : v∉B) (huv : u≠v)
    (hx : x∈B) (hxu : G.Adj x u) (hxv : G.Adj x v)
    (hu₀ : u₀∉B) (hv₀ : v₀∉B)
    (hu₀u : u₀≠u) (hu₀v : u₀≠v) (hv₀u : v₀≠u) (hv₀v : v₀≠v)
    (huAdj : G.Adj u u₀) (hvAdj : G.Adj v v₀)
    (hNoFragile : ∀ t∈B, ((cutNbrs G t)\B).card=2 → ¬G.Adj t u ∧ ¬G.Adj t v) :
    2 ≤ (oddPairBlockers G B u v).card := by
  classical
  let Q := oddPairBlockers G B u v
  by_contra hn
  have hcd : Q.card≤1 := by change ¬2≤Q.card at hn; omega
  obtain ⟨w,hw,hwu,hwv,hUnique⟩ : ∃ w∈B, G.Adj w u ∧ G.Adj w v ∧ ∀ t∈Q, t=w := by
    by_cases hQ : Q.Nonempty
    · obtain ⟨w,hw⟩ := hQ
      have h : w∈B ∧ ((cutNbrs G w)\B).card=3 ∧ G.Adj w u ∧ G.Adj w v := mem_filter.mp hw
      exact ⟨w,h.1,h.2.2.1,h.2.2.2,fun t ht=>card_le_one.mp hcd t ht w hw⟩
    · refine ⟨x,hx,hxu,hxv,?_⟩
      intro t ht
      exact (hQ ⟨t,ht⟩).elim
  let O := B.erase w ∪ ({u,v}:Finset V)
  have hDis : Disjoint (B.erase w) ({u,v}:Finset V) := Finset.disjoint_left.mpr (by
    intro z hz he
    rcases (by simpa only [mem_insert,mem_singleton] using he : z=u ∨ z=v) with rfl|rfl
    · exact hu (mem_erase.mp hz).2
    · exact hv (mem_erase.mp hz).2)
  have hOC : O.card=B.card+1 := by
    change (B.erase w ∪ ({u,v}:Finset V)).card=_
    rw [card_union_of_disjoint hDis,card_erase_of_mem hw]
    have hBpos := card_pos.mpr ⟨w,hw⟩
    have hPair : ({u,v}:Finset V).card=2 := by simp [huv]
    omega
  have hwOut : w∉O := by
    have hwu' : w≠u := fun e=>hu (e ▸ hw)
    have hwv' : w≠v := fun e=>hv (e ▸ hw)
    simp [O,hwu',hwv']
  have hOutside (z : V) (hz : z∉B) (hzu : z≠u) (hzv : z≠v) : z∉O := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hz (mem_erase.mp h).2
    · exact (by simpa only [mem_insert,mem_singleton,not_or] using (show z≠u ∧ z≠v from ⟨hzu,hzv⟩) :
          z∉({u,v}:Finset V)) h
  apply hF
  refine ⟨O,?_,by omega⟩
  intro t ht
  rcases mem_union.mp ht with ht|ht
  · let N := cutNbrs G t\B
    let P := ({u,v}:Finset V)
    have htB := (mem_erase.mp ht).2
    have hRow : 2≤N.card := by
      obtain ⟨r,s,hr,hs,hrs,htr,hts⟩ := hBase t htB
      exact one_lt_card.mpr ⟨r,mem_sdiff.mpr ⟨mem_cutNbrs.mpr htr,hr⟩,
        s,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hts,hs⟩,hrs⟩
    have hP2 : P.card=2 := by simp [P,huv]
    have hCard := card_sdiff_add_card_inter N P
    have hLoss : (N∩P).card≤2 := (card_le_card inter_subset_right).trans_eq hP2
    have hWitness : 2≤(N\P).card := by
      by_contra hbad
      by_cases h2 : N.card=2
      · have hOld := hNoFragile t htB h2
        have hEmpty : N∩P=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨hzN,hzP⟩ := mem_inter.mp hz
          have had := mem_cutNbrs.mp (mem_sdiff.mp hzN).1
          rcases (by simpa only [P,mem_insert,mem_singleton] using hzP : z=u ∨ z=v) with rfl|rfl
          · exact hOld.1 had
          · exact hOld.2 had
        rw [hEmpty,card_empty] at hCard
        omega
      · have h3 : N.card=3 := by omega
        have hInt : N∩P=P := eq_of_subset_of_card_le inter_subset_right (by omega)
        have hUv : u∈N∩P := by rw [hInt]; simp [P]
        have hVv : v∈N∩P := by rw [hInt]; simp [P]
        have htQ : t∈Q := mem_filter.mpr ⟨htB,h3,
          mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hUv).1).1,
          mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hVv).1).1⟩
        exact (mem_erase.mp ht).1 (hUnique t htQ)
    obtain ⟨r,hr,s,hs,hrs⟩ := one_lt_card.mp hWitness
    have hRet (z : V) (hz : z∈N\P) : z∉O ∧ G.Adj t z := by
      obtain ⟨hzN,hzP⟩ := mem_sdiff.mp hz
      obtain ⟨hzAdj,hzB⟩ := mem_sdiff.mp hzN
      exact ⟨fun h => (mem_union.mp h).elim (fun h' => hzB (mem_erase.mp h').2) hzP,
        mem_cutNbrs.mp hzAdj⟩
    exact ⟨r,s,(hRet r hr).1,(hRet s hs).1,hrs,(hRet r hr).2,(hRet s hs).2⟩
  · rcases (by simpa only [mem_insert,mem_singleton] using ht : t=u ∨ t=v) with rfl|rfl
    · exact ⟨w,u₀,hwOut,hOutside u₀ hu₀ hu₀u hu₀v,fun h=>hu₀ (h ▸ hw),hwu.symm,huAdj⟩
    · exact ⟨w,v₀,hwOut,hOutside v₀ hv₀ hv₀u hv₀v,fun h=>hv₀ (h ▸ hw),hwv.symm,hvAdj⟩

#print axioms odd_retarget_two_original_blockers_required
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_linked_candidate_pair_double_budget
    (G : SimpleGraph V) (A R : Finset V) (hBase : CanOmit G A)
    (hSize : A.card+1=((countSet G).card+1)/2) (hF : Fails G)
    (x : V) (hx : x∈A) (hAR : Disjoint A R)
    (hParent : ∀ r∈R, ∃ p, p∉A ∧ G.Adj r p) (hX : ∀ r∈R,G.Adj x r)
    (hNoFragile : ∀ w∈A, ((cutNbrs G w)\A).card=2 →
      ∀ r∈R, ¬G.Adj w r) :
    2*R.card.choose 2 ≤ 2*(adjacentPairFamily G R).card+
      ∑ w ∈ A.filter (fun w => ((cutNbrs G w)\A).card=3),
        min 3 (capMissingPairs G w).card := by
  classical
  let E := adjacentPairFamily G R
  let P := (R.powersetCard 2)\E
  let C := A.filter (fun w => ((cutNbrs G w)\A).card=3)
  let Q (w : V) := P ∩ ((cutNbrs G w\A).powersetCard 2)
  have hES : E ⊆ R.powersetCard 2 := filter_subset _ _
  have hP (S : Finset V) (hS : S∈P) :
      2≤(C.filter (fun w=>S∈Q w)).card := by
    obtain ⟨hS0,hSE⟩ := mem_sdiff.mp hS
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hS0
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hCard
    have hUne : ¬G.Adj u v := by
      intro hada
      apply hSE
      refine mem_filter.mpr ⟨hS0,?_⟩
      intro p hp q hq hpq
      have hp' := mem_coe.mp hp
      have hq' := mem_coe.mp hq
      simp only [mem_insert,mem_singleton] at hp' hq'
      rcases hp' with rfl|rfl <;> rcases hq' with rfl|rfl
      · exact (hpq rfl).elim
      · exact hada
      · exact hada.symm
      · exact (hpq rfl).elim
    have huR := hSub (mem_insert_self _ _)
    have hvR := hSub (mem_insert_of_mem (mem_singleton_self _))
    have huA : u∉A := fun e=>Finset.disjoint_left.mp hAR e huR
    have hvA : v∉A := fun e=>Finset.disjoint_left.mp hAR e hvR
    obtain ⟨a,haA,hua⟩ := hParent u huR
    obtain ⟨b,hbA,hvb⟩ := hParent v hvR
    have hTwo : 2≤(oddPairBlockers G A u v).card :=
      odd_retarget_two_original_blockers_required G A hBase hSize hF huA hvA huv hx (hX u huR) (hX v hvR)
        haA hbA hua.ne.symm (fun e=>hUne (e ▸ hua)) (fun e=>hUne (e ▸ hvb).symm) hvb.ne.symm hua hvb
        (fun w hw hw2=>⟨hNoFragile w hw hw2 u huR,hNoFragile w hw hw2 v hvR⟩)
    have hSub' : oddPairBlockers G A u v ⊆ C.filter (fun w=>({u,v}:Finset V)∈Q w) := by
      intro w hw
      obtain ⟨hwA,hw3,hwu,hwv⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hwA,hw3⟩,mem_inter.mpr ⟨hS,?_⟩⟩
      exact mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,huA⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwv,hvA⟩)),by simp [huv]⟩
    exact hTwo.trans (card_le_card hSub')
  have hQ (w : V) (hw : w∈C) : (Q w).card≤min 3 (capMissingPairs G w).card := by
    apply le_min
    · have h := card_le_card (s:=Q w) inter_subset_right
      rw [card_powersetCard,(mem_filter.mp hw).2] at h
      exact h.trans_eq (by decide)
    · apply card_le_card
      intro S hS
      obtain ⟨hP',hQ'⟩ := mem_inter.mp hS
      obtain ⟨hN,hSCard⟩ := mem_powersetCard.mp hQ'
      have hN' : S⊆cutNbrs G w := hN.trans sdiff_subset
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hN',hSCard⟩,?_⟩
      intro hi
      have hSE := (mem_sdiff.mp hP').2
      apply hSE
      refine mem_filter.mpr ⟨(mem_sdiff.mp hP').1,?_⟩
      obtain ⟨T,hT,he⟩ := mem_image.mp hi
      exact fun a ha b hb hne => (mem_triangleFamily.mp hT).1.isClique
        (mem_erase.mp (he.symm ▸ (mem_coe.mp ha))).2 (mem_erase.mp (he.symm ▸ (mem_coe.mp hb))).2 hne
  have hSum (w : V) : (Q w).card = ∑ S∈P, (if S∈Q w then (1:ℕ) else 0) := by
    rw [←Finset.card_filter]
    congr 1
    ext S
    simp [Q]
  have hSym : (∑ S∈P, (C.filter (fun w=>S∈Q w)).card) = ∑ w∈C,(Q w).card := by
    simp_rw [hSum,Finset.card_filter]
    exact sum_comm
  have hLB : 2*P.card ≤ ∑ S∈P, (C.filter (fun w=>S∈Q w)).card := by
    have hh := sum_le_sum hP
    rwa [sum_const_nat (m:=2) (fun _ _ => rfl),Nat.mul_comm] at hh
  rw [hSym] at hLB
  have hUB := hLB.trans (sum_le_sum hQ)
  have hEC := card_le_card hES
  rw [card_powersetCard] at hEC
  change (2*((R.powersetCard 2)\E).card) ≤
    ∑ w∈C, min 3 (capMissingPairs G w).card at hUB
  rw [card_sdiff_of_subset hES,card_powersetCard] at hUB
  change _ ≤ 2*E.card+∑ w∈C, min 3 (capMissingPairs G w).card
  omega

#print axioms odd_linked_candidate_pair_double_budget
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_canonical_high_cutoff_light_card (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V)
    (ht : (countSet G).card=(highVertices G).card+2) (k : ℕ) :
    ((highVertices G).filter (fun v=>triangleCount G v≤k)).card≤k-1 := by
  classical
  let H := highVertices G
  let S := H.filter (fun v => triangleCount G v≤k)
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape hn ht
  have hSH : S⊆H := filter_subset _ _
  have hSub : S.image (triangleCount G)⊆Finset.Icc 2 k := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨hMin v (hSH hv),(mem_filter.mp hv).2⟩
  have hC := card_le_card hSub
  rw [card_image_of_injOn (hInj.mono (show (S:Set V) ⊆ H from hSH)),Nat.card_Icc] at hC
  change S.card≤k-1
  omega

theorem odd_canonical_high_weight_budget (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V)
    (ht : (countSet G).card=(highVertices G).card+2) :
    (∑ v ∈ highVertices G, outsideBlockWeight (triangleCount G v))≤9 := by
  classical
  let H := highVertices G
  have hl (n : ℕ) : outsideBlockWeight n =
      (if n≤5 then 1 else 0)+(if n≤4 then 1 else 0)+(if n≤3 then 1 else 0) := by
    unfold outsideBlockWeight
    split <;> split <;> split <;> omega
  have hh (k : ℕ) : (∑ v∈H, if triangleCount G v≤k then 1 else 0)≤k-1 := by
    rw [←card_filter]
    exact odd_canonical_high_cutoff_light_card G hShape hn ht k
  simp only [hl,sum_add_distrib]
  have h5 := hh 5
  have h4 := hh 4
  have h3 := hh 3
  change (∑ v ∈ H, if triangleCount G v≤5 then 1 else 0) +
      (∑ v ∈ H, if triangleCount G v≤4 then 1 else 0) +
      (∑ v ∈ H, if triangleCount G v≤3 then 1 else 0) ≤ 9
  omega

theorem odd_canonical_regular_block_budget (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V)
    (ht : (countSet G).card=(highVertices G).card+2)
    (D F : Finset V) (hDH : D⊆highVertices G) (hFH : F⊆highVertices G)
    (hDF : Disjoint D F)
    (hD : ∀ w∈D, (cutNbrs G w).card≤4)
    (hF : ∀ w∈F, triangleCount G w=2 ∨ triangleCount G w=3) :
    (∑ w∈D, min 3 (capMissingPairs G w).card) + 3*F.card≤9 := by
  classical
  have hReg : (∑ w∈D, min 3 (capMissingPairs G w).card)≤
      ∑ w∈D, outsideBlockWeight (triangleCount G w) := by
    apply sum_le_sum
    intro w hw
    rw [capMissingPairs_card]
    have hC : (cutNbrs G w).card.choose 2≤6 :=
      (Nat.choose_le_choose 2 (hD w hw)).trans_eq (by decide)
    unfold outsideBlockWeight
    omega
  have hFrag : (∑ w∈F, outsideBlockWeight (triangleCount G w))=3*F.card := by
    rw [sum_const_nat (m:=3) (fun w hw => by rcases hF w hw with e|e <;> rw [e] <;> decide),Nat.mul_comm]
  have hSub : D∪F ⊆ highVertices G := union_subset hDH hFH
  have hSum : (∑ w ∈ D∪F, outsideBlockWeight (triangleCount G w)) ≤
      ∑ w ∈ highVertices G, outsideBlockWeight (triangleCount G w) :=
    sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hDF,hFrag] at hSum
  have hh := odd_canonical_high_weight_budget G hShape hn ht
  omega

#print axioms odd_canonical_regular_block_budget
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_linked_double_with_canonical_weight
    (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V)
    (ht : (countSet G).card=(highVertices G).card+2)
    (A R E F : Finset V) (hBase : CanOmit G A)
    (hSize : A.card+1=((countSet G).card+1)/2) (hFail : Fails G)
    (x : V) (hx : x∈A) (hAR : Disjoint A R)
    (hParent : ∀ r∈R, ∃ p,p∉A ∧ G.Adj r p) (hX : ∀ r∈R, G.Adj x r)
    (hNoFragile : ∀ w∈A, ((cutNbrs G w)\A).card=2 → ∀ r∈R, ¬G.Adj w r)
    (hRowHigh : ∀ w∈A, ((cutNbrs G w)\A).card=3 → w∈highVertices G)
    (hRowNoF : ∀ w∈A, ((cutNbrs G w)\A).card=3 → w∉F)
    (hRowDeg : ∀ w∈A, ((cutNbrs G w)\A).card=3 → w∉E → (cutNbrs G w).card≤4)
    (hFH : F⊆highVertices G) (hFT : ∀ w∈F, triangleCount G w=2 ∨ triangleCount G w=3)
    (hRmatch : ∀ v∈R,(cutNbrs G v∩R).card≤1) :
    2*R.card.choose 2+3*F.card≤2*(R.card/2)+9+3*E.card := by
  classical
  let C := A.filter (fun w => ((cutNbrs G w)\A).card=3)
  let M := C\E
  let E₀ := C∩E
  let weight (w : V) := min 3 (capMissingPairs G w).card
  have hB := odd_linked_candidate_pair_double_budget G A R hBase hSize hFail x hx hAR hParent hX hNoFragile
  change 2*R.card.choose 2≤2*(adjacentPairFamily G R).card+∑ w∈C,weight w at hB
  have hMH : M⊆highVertices G := fun w hw =>
    hRowHigh w (mem_filter.mp (mem_sdiff.mp hw).1).1 (mem_filter.mp (mem_sdiff.mp hw).1).2
  have hMF : Disjoint M F := Finset.disjoint_left.mpr (fun w hw =>
    hRowNoF w (mem_filter.mp (mem_sdiff.mp hw).1).1 (mem_filter.mp (mem_sdiff.mp hw).1).2)
  have hMD (w : V) (hw : w∈M) : (cutNbrs G w).card≤4 :=
    hRowDeg w (mem_filter.mp (mem_sdiff.mp hw).1).1 (mem_filter.mp (mem_sdiff.mp hw).1).2
      (mem_sdiff.mp hw).2
  have hW := odd_canonical_regular_block_budget G hShape hn ht M F hMH hFH hMF hMD hFT
  change (∑ w∈M,weight w)+3*F.card ≤9 at hW
  have hE₀ : E₀⊆C := inter_subset_left
  have hEq : C\E₀=M := by ext w; simp [M,E₀]
  have hSplit := sum_sdiff (f:=weight) hE₀
  rw [hEq] at hSplit
  have hSmall : (∑ w∈E₀,weight w)≤3*E.card := by
    calc
      _ ≤ ∑ _w∈E₀,3 := sum_le_sum (fun _ _=>min_le_left _ _)
      _ = E₀.card*3 := by rw [sum_const_nat (m:=3) (fun _ _ => rfl)]
      _ ≤ 3*E.card := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 3 (card_le_card inter_subset_right)
  have hM := adjacent_pairs_card_le_half G R hRmatch
  omega

#print axioms odd_linked_double_with_canonical_weight
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

structure OddPairedBranchFrame (G : SimpleGraph V) where
  conn : G.Connected
  shape : CanonicalShape G
  n : Fintype.card V = 33
  h : (highVertices G).card = 29
  t : (countSet G).card = 31
  fail : Fails G
  color : V → Bool
  maximum : ∀ d, cutScore G d≤cutScore G color
  large : Bool
  sizeA : (highSide G color large).card=15
  p : V
  q : V
  hs : V
  l : V
  x : V
  y : V
  lowP : p∈lowTwo G
  lowQ : q∈lowTwo G
  lowL : l∈lowTwo G
  pq : G.Adj p q
  lp : l≠p
  lq : l≠q
  supportA : hs∈highSide G color large
  splitA : x∈highSide G color large
  splitB : y∈highSide G color (!large)
  supportNe : hs≠x
  nbrP : cutNbrs G p={q,hs}
  nbrQ : cutNbrs G q={p,hs}
  nbrL : cutNbrs G l={x,y}
  smallBaseline : CanOmit G (insert p (highSide G color (!large)))

namespace OddPairedBranchFrame
variable {G : SimpleGraph V} (f : OddPairedBranchFrame G)

noncomputable def side (j : Bool) : Finset V := highSide G f.color j
noncomputable def baseline (j : Bool) : Finset V := if j=f.large then f.side j else insert f.p (f.side j)
noncomputable def fragile (j : Bool) : Finset V := oddEffectiveFragile G f.color j
noncomputable def exceptional (j : Bool) : Finset V :=
  (if j=f.large then ({f.hs}:Finset V) else ∅) ∪
    (f.fragile (!j)).biUnion (fun w => cutNbrs G w ∩ f.side j)
noncomputable def linked (j : Bool) (v : V) : Finset V :=
  (cutNbrs G v∩f.side j).filter (fun w => w∉f.exceptional j ∧ (cutNbrs G w∩f.side j).Nonempty)
noncomputable def allFragile : Finset V := f.fragile f.large ∪ f.fragile (!f.large)

theorem side_disjoint (j : Bool) : Disjoint (f.side j) (f.side (!j)) :=
  highSides_disjoint G f.color j
theorem side_union (j : Bool) : f.side j ∪ f.side (!j) = highVertices G :=
  highSides_union G f.color j
theorem side_high {j : Bool} {v : V} (hv : v∈f.side j) : v∈highVertices G :=
  (highSide_mem.mp hv).1
theorem sideB_card : (f.side (!f.large)).card=14 := by
  have h := highSide_card_add G f.color f.large
  have hA := f.sizeA
  have hH := f.h
  change (highSide G f.color (!f.large)).card=14
  omega
theorem side_card_le_fifteen (j : Bool) : (f.side j).card≤15 := by
  by_cases hj : j=f.large
  · subst j
    exact f.sizeA.le
  · have he := Bool.eq_not_of_ne hj
    rw [he,f.sideB_card]
    decide

omit [DecidableEq V] in
private theorem low_not_high {v : V} (hv : v∈lowTwo G) : v∉highVertices G := by
