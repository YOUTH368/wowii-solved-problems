  rcases odd_maxcut_15_14 G hF hh ht e.1 e.2 b with ⟨b',_⟩|⟨b',_⟩ <;> omega

#print axioms oddD4State_compl
#print axioms oddD4_highSide_fixed_union
#print axioms oddD4State_all_triangle_pairs
#print axioms oddD4_fixed_color_card_thirteen

/-- A two-D4-only reachable cut component in the actual residual branch
would produce the forbidden mobile triangle and its support path. -/
theorem odd_t31_h29_pure_two_ties_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (C : OddMaxColoring G)
    (hTwo : ∀ d, (oddD4FlipGraph G).Reachable C d → (oddD4Ties G d.1).card = 2) :
    False := by
  classical
  let M := oddD4Mobile G C
  obtain ⟨hCli,hM3,b,hLevels,hSingles,hSites⟩ :=
    odd_t31_h29_pure_mobile_triangle G hc hShape hn hh ht hF C hTwo
  let B := (Finset.equivFinOfCardEq hM3).symm
  let m (i : Fin 3) : V := (B i).val
  have hm : Function.Injective m := fun _ _ he => B.injective (Subtype.ext he)
  have hMi (i : Fin 3) : m i ∈ M := (B i).property
  have hIm : (univ : Finset (Fin 3)).image m = M := by
    ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hMi i
    · intro hv
      obtain ⟨i,hi⟩ := B.surjective ⟨v,hv⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have hSupport (i : Fin 3) := oddD4_color_site_has_support G C b hCli (hMi i)
    (hSites (m i) (hMi i)).1 (hSites (m i) (hMi i)).2
  choose x y hxM hyM hxC hyC hxA hyA hN using hSupport
  have hMhigh (u : V) (hu : u ∈ M) : u ∈ highVertices G := by
    obtain ⟨s,_,hv⟩ := mem_oddD4Mobile.mp hu
    exact mem_highVertices.mpr (by rw [(mem_oddD4Ties.mp hv).1]; decide)
  have hMobileDeg (u : V) (hu : u ∈ M) : (cutNbrs G u).card=4 := by
    obtain ⟨s,_,hv⟩ := mem_oddD4Mobile.mp hu
    exact (mem_oddD4Ties.mp hv).1
  have hHs (u : V) (hu : u ∈ M) : cutNbrs G u ⊆ highVertices G := by
    obtain ⟨s,_,hsv⟩ := mem_oddD4Mobile.mp hu
    obtain ⟨q,hL⟩ : ∃ q, (highSide G s.1 q).card=15 := by
      rcases odd_maxcut_15_14 G hF hh ht s.1 s.2 true with ⟨a,_⟩|⟨_,a⟩
      · exact ⟨true,a⟩
      · exact ⟨false,a⟩
    obtain ⟨hD,hTie⟩ := mem_oddD4Ties.mp hsv
    exact (odd_t31_h29_degree_four_tie_actual G hc hShape hn hh ht hF s.1 s.2 q hL hD hTie).2
  have hxy (i j : Fin 3) : x i ≠ y j := by
    intro he
    have hb := (hxC i).symm.trans ((congrArg C.1 he).trans (hyC j))
    exact Bool.not_ne_self b hb.symm
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨⟨p,t,r,hpt,hpr,htr,hxP,hxR,hyT,hyP⟩,hMobV,⟨v₂,hv₂,h₂⟩,⟨v₃,hv₃,h₃⟩⟩ :=
    oddD4_triangle_support_path_model G M m x y hIm hm hCli hxM hyM hxy hN
      (fun u hu => hMin u (hMhigh u hu)) (hInj.mono hMhigh)
  have hpT : m p ≠ m t := fun he => hpt (hm he)
  have hpR : m p ≠ m r := fun he => hpr (hm he)
  have htR : m t ≠ m r := fun he => htr (hm he)
  have hME : M = {m p,m t,m r} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (hMi p) (insert_subset (hMi t) (singleton_subset_iff.mpr (hMi r))))
    rw [card_insert_of_notMem (by simp [hpT,hpR]),card_pair htR,hM3]
  have hNoD3 (w : V) (hw : w ∈ highVertices G) : (cutNbrs G w).card ≠ 3 := by
    intro he
    have hC := triangleCount_le_choose_cutNbrs G w
    rw [he,show (3 : ℕ).choose 2 = 3 by decide] at hC
    have hLo := hMin w hw
    have h : triangleCount G w = 2 ∨ triangleCount G w = 3 := by omega
    rcases h with h|h
    · have hEq := hInj hw (hMhigh v₂ hv₂) (h.trans h₂.symm)
      have hD := hMobileDeg v₂ hv₂
      rw [←hEq,he] at hD
      omega
    · have hEq := hInj hw (hMhigh v₃ hv₃) (h.trans h₃.symm)
      have hD := hMobileDeg v₃ hv₃
      rw [←hEq,he] at hD
      omega
  let P := highSide G C.1 b \ M
  let Q := highSide G C.1 (!b) \ M
  have hPQ : Disjoint P Q :=
    (highSides_disjoint G C.1 b).mono sdiff_subset sdiff_subset
  have hMP : Disjoint M P := Finset.disjoint_left.mpr (fun _ hM hP => (mem_sdiff.mp hP).2 hM)
  have hMQ : Disjoint M Q := Finset.disjoint_left.mpr (fun _ hM hQ => (mem_sdiff.mp hQ).2 hM)
  have hH : highVertices G = (P∪Q)∪M := by
    rw [←highSides_union G C.1 b]
    ext u
    simp only [P,Q,mem_union,mem_sdiff]
    constructor
    · rintro (h|h)
      · by_cases hu : u ∈ M
        · exact Or.inr hu
        · exact Or.inl (Or.inl ⟨h,hu⟩)
      · by_cases hu : u ∈ M
        · exact Or.inr hu
        · exact Or.inl (Or.inr ⟨h,hu⟩)
    · rintro ((h|h)|hu)
      · exact Or.inl h.1
      · exact Or.inr h.1
      · have he := hMhigh u hu
        by_cases hb : C.1 u=b
        · exact Or.inl (highSide_mem.mpr ⟨he,hb⟩)
        · exact Or.inr (highSide_mem.mpr ⟨he,Bool.eq_not_of_ne hb⟩)
  have hxP' (i : Fin 3) : x i∈P :=
    mem_sdiff.mpr ⟨highSide_mem.mpr ⟨hHs (m i) (hMi i) (mem_cutNbrs.mpr (hxA i)),hxC i⟩,hxM i⟩
  have hyQ' (i : Fin 3) : y i∈Q :=
    mem_sdiff.mpr ⟨highSide_mem.mpr ⟨hHs (m i) (hMi i) (mem_cutNbrs.mpr (hyA i)),hyC i⟩,hyM i⟩
  have hxRow (i : Fin 3) : cutNbrs G (m i)∩P={x i} := by
    ext u
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨h,hu⟩
      rw [hN,mem_union] at h
      rcases h with hm'|hxy'
      · exact ((mem_sdiff.mp hu).2 (mem_erase.mp hm').2).elim
      · rcases mem_insert.mp hxy' with he|hm'
        · exact he
        · exact ((Finset.disjoint_left.mp hPQ) hu (mem_singleton.mp hm' ▸ hyQ' i)).elim
    · rintro rfl
      exact ⟨mem_cutNbrs.mpr (hxA i),hxP' i⟩
  have hyRow (i : Fin 3) : cutNbrs G (m i)∩Q={y i} := by
    ext u
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨h,hu⟩
      rw [hN,mem_union] at h
      rcases h with hm'|hxy'
      · exact ((mem_sdiff.mp hu).2 (mem_erase.mp hm').2).elim
      · rcases mem_insert.mp hxy' with he|hm'
        · exact ((Finset.disjoint_left.mp hPQ) (he ▸ hxP' i) hu).elim
        · exact mem_singleton.mp hm'
    · rintro rfl
      exact ⟨mem_cutNbrs.mpr (hyA i),hyQ' i⟩
  obtain ⟨dA,hAR,hAS⟩ := hSingles (m r) (hMi r)
  obtain ⟨dB,hBR,hBS⟩ := oddD4State_all_triangle_pairs G C b hTwo hLevels hM3
    (m t) (hMi t) (m r) (hMi r) htR
  have hAS' : oddD4State G C dA (!b) = {m p,m t} := by
    rw [oddD4State_compl,hAS]
    change M \ {m r} = _
    rw [hME]
    ext u
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · tauto
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,hpR⟩
      · exact ⟨Or.inr (Or.inl rfl),htR⟩
  have hBS' : oddD4State G C dB (!b) = {m p} := by
    rw [oddD4State_compl,hBS]
    change M \ {m t,m r} = _
    rw [hME]
    ext u
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · tauto
    · rintro rfl
      exact ⟨Or.inl rfl,by simp [hpT,hpR]⟩
  have hPC : P.card=13 :=
    oddD4_fixed_color_card_thirteen G C dA dB b hF hh ht hAR hBR
      (by rw [hAS,card_singleton]) (by rw [hBS,card_pair htR])
  have hQC : Q.card=13 :=
    oddD4_fixed_color_card_thirteen G C dB dA (!b) hF hh ht hBR hAR
      (by rw [hBS',card_singleton]) (by rw [hAS',card_pair hpT])
  have hA : highSide G dA.1 (!b) = Q ∪ {m p,m t} := by
    rw [oddD4_highSide_fixed_union G C dA (!b) hAR,hAS']
  have hB : highSide G dB.1 b = P ∪ {m t,m r} := by
    rw [oddD4_highSide_fixed_union G C dB b hBR,hBS]
  have hLevels' (e : OddMaxColoring G) (he : (oddD4FlipGraph G).Reachable C e) :
      (oddD4State G C e (!b)).card=1 ∨ (oddD4State G C e (!b)).card=2 := by
    have h := oddD4State_card_sum G C e b
    rw [hM3] at h
    rcases hLevels e he with h1|h2 <;> omega
  have hAT : oddD4Ties G dA.1 = {m p,m t} :=
    (oddD4State_pair_ties_eq G C dA (!b) hAR hTwo hLevels' (by rw [hAS',card_pair hpT])).trans hAS'
  have hBT : oddD4Ties G dB.1 = {m t,m r} :=
    (oddD4State_pair_ties_eq G C dB b hBR hTwo hLevels (by rw [hBS,card_pair htR])).trans hBS
  have hFrag (d : OddMaxColoring G) (q : Bool) (hL : (highSide G d.1 q).card=15) :
      oddEffectiveFragile G d.1 q = oddD4Ties G d.1 := by
    rw [odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF d.1 d.2 q hL]
    ext u
    rw [mem_filter]
    refine ⟨fun hu => ⟨hu,?_⟩,And.left⟩
    have hCap := odd_fragile_degree_at_most_four G d.1 d.2 q hu
    have hHi := (highSide_mem.mp (mem_filter.mp hu).1).1
    have hLo := mem_highVertices.mp hHi
    have hND := hNoD3 u hHi
    omega
  have hAC : (highSide G dA.1 (!b)).card=15 := by
    rw [oddD4_highSide_fixed_union G C dA (!b) hAR,card_union_of_disjoint,
      hQC,hAS',card_pair hpT]
    exact hMQ.symm.mono Subset.rfl (oddD4State_sub G C dA (!b))
  have hBC : (highSide G dB.1 b).card=15 := by
    rw [oddD4_highSide_fixed_union G C dB b hBR,card_union_of_disjoint,
      hPC,hBS,card_pair htR]
    exact hMP.symm.mono Subset.rfl (oddD4State_sub G C dB b)
  have htP : cutNbrs G (m t) ∩ P = {x p} := (hxRow t).trans (by rw [hxP])
  have htQ : cutNbrs G (m t) ∩ Q = {y r} := (hyRow t).trans (by rw [hyT])
  exact odd_mobile_terminal_of_maximum_cuts G hc hShape hn ht hh hF
    P Q (m p) (m t) (m r) (x p) (y p) (x r) (y r)
    hPC hQC hPQ (hME ▸ hMP) (hME ▸ hMQ) hpT hpR htR
    (hxP' p) (hxP' r) (fun he => hxR (he.symm.trans hxP))
    (hyQ' p) (hyQ' r) (fun he => hyP (he.trans hyT.symm))
    (hxRow p) htP (hxRow r) (hyRow p) htQ (hyRow r)
    dA.1 dB.1 (!b) b dA.2 dB.2 hA hB
    ((hFrag dA (!b) hAC).trans hAT) ((hFrag dB b hBC).trans hBT) (hME ▸ hH) (hME ▸ hMobV)

/-- Any actual canonical failing (33,31,29) graph admits a max cut,
reachable by degree-four tie flips from any initial maximum coloring,
with exactly one effective degree-four fragile on its larger high side. -/
theorem odd_t31_h29_reachable_one_degree_four_fragile
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G) (C : OddMaxColoring G) :
    ∃ D : OddMaxColoring G, (oddD4FlipGraph G).Reachable C D ∧
      ∃ q, (highSide G D.1 q).card=15 ∧
        ((oddEffectiveFragile G D.1 q).filter (fun v => (cutNbrs G v).card=4)).card=1 := by
  classical
  have hEx : ∃ D, (oddD4FlipGraph G).Reachable C D ∧ (oddD4Ties G D.1).card=1 := by
    by_contra hNo
    apply odd_t31_h29_pure_two_ties_impossible G hc hShape hn hh ht hF C
    intro D hR
    obtain ⟨q,hL⟩ : ∃ q, (highSide G D.1 q).card=15 := by
      rcases odd_maxcut_15_14 G hF hh ht D.1 D.2 true with ⟨a,_⟩|⟨_,a⟩
      · exact ⟨true,a⟩
      · exact ⟨false,a⟩
    have hEq := odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF D.1 D.2 q hL
    have hNe : (oddD4Ties G D.1).card ≠ 1 := fun h1 => hNo ⟨D,hR,h1⟩
    obtain ⟨v,hv,hD⟩ := odd_order33_t31_h29_maxcut_large_has_degree_four_fragile
      G hc hShape hn hh ht hF D.1 D.2 q hL
    have hPos : 0 < (oddD4Ties G D.1).card := by
      rw [hEq]
      exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hD⟩⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h2⟩ :=
      odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF D.1 D.2 q hL
    rw [←hEq] at h2
    omega
  obtain ⟨D,hR,hOne⟩ := hEx
  obtain ⟨q,hL⟩ : ∃ q, (highSide G D.1 q).card=15 := by
    rcases odd_maxcut_15_14 G hF hh ht D.1 D.2 true with ⟨a,_⟩|⟨_,a⟩
    · exact ⟨true,a⟩
    · exact ⟨false,a⟩
  exact ⟨D,hR,q,hL, (congrArg Finset.card
    (odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF D.1 D.2 q hL)).symm.trans hOne⟩

#print axioms odd_t31_h29_pure_two_ties_impossible
#print axioms odd_t31_h29_reachable_one_degree_four_fragile

end Wowii384b.Kernel
