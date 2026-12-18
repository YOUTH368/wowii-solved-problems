import OddAOnlySingleTieAllLarge

namespace Wowii384b.Kernel.OddAOnlyFrame
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem single_degree_four_all_small_impossible {v : V}
    (hv : v∈f.fragile f.large) (hD : (cutNbrs G v).card=4)
    (hUnique : ∀ w∈f.allFragile, (cutNbrs G w).card=4 → w=v)
    (hx : (f.fragile f.large).card=1) (hy : (f.fragile (!f.large)).card=2) : False := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let E := EA∪EB
  let F := f.allFragile.erase v
  let K := EA.erase v
  let I := (A\EA).filter (fun w => (cutNbrs G w∩A).card=0)
  let L := (A\EA).filter (fun w => (cutNbrs G w∩A).Nonempty)
  have hvF : v∈f.allFragile := mem_union_left _ hv
  have hFC : f.allFragile.card=3 := by rw [f.fragile_card f.large,hx,hy]
  have hF : F.card=2 := by rw [show F=f.allFragile.erase v from rfl,card_erase_of_mem hvF,hFC]
  have hOrd (w : V) (hw : w∈F) : triangleCount G w=2 ∨ triangleCount G w=3 :=
    f.ordinary_triangleCount (mem_erase.mp hw).2
      (fun hh => (mem_erase.mp hw).1 (hUnique w (mem_erase.mp hw).2 hh))
  have hvT := f.mark_degree_four_triangle_le_four hv hD
  have hMark := f.degree_four_in_mark_pair hvF hD
  have hvE : v∈EA := by
    unfold EA
    rw [exceptional,if_pos rfl]
    exact mem_union_left _ (by rw [mem_insert,mem_singleton]; exact hMark)
  have hEA : EA.card≤6 := by
    have h := f.exceptional_card f.large
    rw [if_pos rfl,hy] at h
    exact h
  have hEB : EB.card≤1 := by
    have h := f.one_mark_fragile_exception_bound hv hMark
    rw [hx] at h
    exact h
  have hEB0 : EB.card.choose 2=0 :=
    Nat.eq_zero_of_le_zero ((Nat.choose_le_choose 2 hEB).trans_eq (by decide))
  have hEK : K.card≤5 := by rw [show K=EA.erase v from rfl,card_erase_of_mem hvE]; omega
  have hCh := (Nat.choose_le_choose 2 hEK).trans_eq (by decide : (5:ℕ).choose 2=10)
  have hE : E.card≤7 := (card_union_le _ _).trans (by omega)
  have hNum5 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+21 → r.val≤5 := by decide +kernel
  have hNum3 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+6 → r.val≤3 := by decide +kernel
  have hR5 (w : V) (hw : w∈A) : (f.linked (!f.large) w).card≤5 :=
    f.linked_cap_counting F (erase_subset _ _) hOrd f.large hw 21 5 hNum5 (by
      change 9+3*EA.card≤21+3*F.card; omega)
  have hR3 (w : V) (hw : w∈B) : (f.linked f.large w).card≤3 := by
    simpa only [Bool.not_not] using f.linked_cap_counting F (erase_subset _ _) hOrd
      (!f.large) hw 6 3 hNum3 (by change 9+3*EB.card≤6+3*F.card; omega)
  have hK (w : V) (hw : w∈B) (hReg : w∉EB) :
      (cutNbrs G w∩f.side (!(!f.large)))∩f.exceptional (!(!f.large))⊆K := by
    rw [Bool.not_not]
    intro a ha
    obtain ⟨hN,hE⟩ := mem_inter.mp ha
    have hNo := f.no_opposite_fragile_neighbor hw hReg (by simpa only [Bool.not_not] using hv)
    exact mem_erase.mpr ⟨fun he => hNo (he ▸ (mem_cutNbrs.mp (mem_inter.mp hN).1).symm),hE⟩
  have hIsoCap (r : ℕ) (hRadius : ∀ w∈A,(f.linked (!f.large) w).card≤r)
      (w : V) (hw : w∈I) : triangleCount G w≤r+1 := by
    obtain ⟨hwS,hwR⟩ := mem_sdiff.mp (mem_filter.mp hw).1
    have hZero (a : V) (ha : a∈A) (hadj : G.Adj w a) : False := by
      have hempty : cutNbrs G w∩A=∅ := card_eq_zero.mp (mem_filter.mp hw).2
      have hh : a∈cutNbrs G w∩A := mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,ha⟩
      rw [hempty] at hh
      exact (notMem_empty _ hh).elim
    have ht := f.regular_triangle_linked_cap f.large hwS hwR 0 (fun a ha hadj => (hZero a ha hadj).elim)
    change triangleCount G w≤(f.linked (!f.large) w).card+EB.card.choose 2+0+1 at ht
    rw [hEB0] at ht
    have hW := hRadius w hwS
    omega
  have hIC (k : ℕ) (hk : 4≤k) (hCap : ∀ w∈I, triangleCount G w≤k) : I.card+3≤k-1 := by
    have hF1 : f.fragile f.large={v} := by
      symm
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simp [hx])
    have hDis : Disjoint I f.allFragile := by
      apply Finset.disjoint_left.mpr
      intro w hw hF'
      obtain ⟨hA,hReg⟩ := mem_sdiff.mp (mem_filter.mp hw).1
      rcases mem_union.mp hF' with h|h
      · rw [hF1,mem_singleton] at h
        exact hReg (h.symm ▸ hvE)
      · exact Finset.disjoint_left.mp (f.side_disjoint f.large) hA (mem_filter.mp h).1
    have hSub : I∪f.allFragile ⊆ (highVertices G).filter (fun w=>triangleCount G w≤k) := by
      intro w hw
      rcases mem_union.mp hw with hw|hw
      · exact mem_filter.mpr ⟨f.side_high (mem_sdiff.mp (mem_filter.mp hw).1).1,hCap w hw⟩
      · have hh : w∈highVertices G := (mem_union.mp hw).elim
          (fun h=>f.side_high (mem_filter.mp h).1) (fun h=>f.side_high (mem_filter.mp h).1)
        refine mem_filter.mpr ⟨hh,?_⟩
        by_cases he : w=v
        · subst w
          exact hvT.trans hk
        · have h := hOrd w (mem_erase.mpr ⟨he,hw⟩)
          omega
    have hH := f.h
    have hN := f.n
    have hT := f.t
    have h := (card_le_card hSub).trans (odd_canonical_high_cutoff_light_card G f.shape
      (by omega) (by omega) k)
    rwa [card_union_of_disjoint hDis,hFC] at h
  have hAcover : A⊆ EA∪I∪L := by
    intro w hw
    by_cases hE : w∈EA
    · exact mem_union_left _ (mem_union_left _ hE)
    · have hh : w∈A\EA := mem_sdiff.mpr ⟨hw,hE⟩
      by_cases hInt : (cutNbrs G w∩A).Nonempty
      · exact mem_union_right _ (mem_filter.mpr ⟨hh,hInt⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨hh,card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hInt)⟩))
  have hLC : 15≤EA.card+I.card+L.card := by
    have hC := (card_le_card hAcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rwa [show A.card=15 from f.sizeA] at hC
  have hCommonB (w a : V) (hw : w∈B) (hReg : w∉EB) :
      ((cutNbrs G w∩cutNbrs G a)∩A).card+L.card≤14+(f.linked f.large w).card := by
    have hNo := f.no_opposite_fragile_neighbor hw hReg (by simpa only [Bool.not_not] using hv)
    have hDis : Disjoint ((cutNbrs G w∩cutNbrs G a)∩A) (L\cutNbrs G w) :=
      Finset.disjoint_left.mpr (fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp (mem_inter.mp h1).1).1)
    have hSub : ((cutNbrs G w∩cutNbrs G a)∩A)∪(L\cutNbrs G w)⊆A.erase v := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact mem_erase.mpr ⟨fun e => hNo (e ▸ (mem_cutNbrs.mp (mem_inter.mp (mem_inter.mp h).1).1).symm),
          (mem_inter.mp h).2⟩
      · have hh := mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h).1).1
        exact mem_erase.mpr ⟨fun e=>hh.2 (e.symm ▸ hvE),hh.1⟩
    have h := card_le_card hSub
    rw [card_union_of_disjoint hDis,card_erase_of_mem (show v∈A from (mem_filter.mp hv).1),
      show A.card=15 from f.sizeA] at h
    have hEq : L∩cutNbrs G w=f.linked f.large w := by
      ext z
      simp only [L,linked,mem_inter,mem_filter,mem_sdiff,A,EA]
      tauto
    have hC := card_sdiff_add_card_inter L (cutNbrs G w)
    rw [hEq] at hC
    omega
  have hRegCap (m k : ℕ) (hA : 18≤k) (hB : 14+m≤k) (hPool : 17≤m+L.card) :
      ∀ w∈highVertices G, w∉E → triangleCount G w≤k := by
    intro w hw hNot
    rw [← f.side_union f.large] at hw
    rcases mem_union.mp hw with ha|hb
    · have hr : w∉EA := fun he => hNot (mem_union_left _ he)
      have ht := f.regular_triangle_linked_cap f.large ha hr 12 (fun a _ _ => by
        have h := f.common_bound_misses_fragile f.large ha hr a
        rw [f.sideB_card,hy] at h
        exact h)
      change triangleCount G w≤(f.linked (!f.large) w).card+EB.card.choose 2+12+1 at ht
      have hR := hR5 w ha
      rw [hEB0] at ht
      omega
    · have hr : w∉EB := fun he => hNot (mem_union_right _ he)
      have hL := f.regular_low_cost (!f.large) hb hr
      have ht := f.regular_triangle_linked_cost_K (!f.large) hb hr m 1 K hL (hK w hb hr)
        (fun a _ _ => by
          have h := hCommonB w a hb hr
          have hR := hR3 w hb
          rw [Bool.not_not]
          change ((cutNbrs G w∩cutNbrs G a)∩A).card≤m
          omega)
      rw [Bool.not_not] at ht
      have hR := hR3 w hb
      omega
  have hI2 := hIC 6 (by decide) (hIsoCap 5 hR5)
  have h24 := hRegCap 10 24 (by decide) (by decide) (by omega)
  have hLight := f.lightException_total_bound (k:=24) (by decide) h24 f.large
  change 30+(f.lightException f.large).card≤24+E.card at hLight
  have hR3' (w : V) (hw : w∈A) : (f.linked (!f.large) w).card≤3 :=
    f.linked_cap_light_counting F (erase_subset _ _) hOrd f.large hw 6 3 hNum3 (by omega)
  have hI0 := hIC 4 (by decide) (hIsoCap 3 hR3')
  have h22 := hRegCap 8 22 (by decide) (by decide) (by omega)
  have h := f.high_cap_outside_exception E 22 (by decide) h22
  omega



theorem ordinary_fragile_card_le_two (S : Finset V) (hSub : S⊆f.allFragile)
    (hOrd : ∀ w∈S, triangleCount G w=2 ∨ triangleCount G w=3) : S.card≤2 := by
  have hN := f.n
  have hH := f.h
  have hT := f.t
  have h : S⊆(highVertices G).filter (fun w => triangleCount G w≤3) := by
    intro w hw
    have h' := hOrd w hw
    rcases mem_union.mp (hSub hw) with hv|hv
    · exact mem_filter.mpr ⟨f.side_high (mem_filter.mp hv).1,by omega⟩
    · exact mem_filter.mpr ⟨f.side_high (mem_filter.mp hv).1,by omega⟩
  exact (card_le_card h).trans (odd_canonical_high_cutoff_light_card G f.shape
    (by omega) (by omega) 3)

theorem no_degree_four_fragile {v : V} (hv : v∈f.allFragile) :
    (cutNbrs G v).card≠4 := by
  intro hD
  have hAs : (highSide G f.color f.large).card+1=((countSet G).card+1)/2 := by
    rw [f.sizeA,f.t]
  have hLarge (w : V) (hw : w∈f.allFragile) (hd : (cutNbrs G w).card=4) :
      w∈f.fragile f.large := by
    rcases mem_union.mp hw with h|h
    · exact h
    · have hh := odd_small_fragile_degree_three G f.color f.maximum f.large hAs f.fail h
      omega
  have hvL := hLarge v hv hD
  have hMark := f.degree_four_in_mark_pair hv hD
  have hUnique (w : V) (hw : w∈f.allFragile) (hd : (cutNbrs G w).card=4) : w=v := by
    have hwL := hLarge w hw hd
    have hwMark := f.degree_four_in_mark_pair hw hd
    rcases hMark with he|he <;> rcases hwMark with hf|hf
    · exact hf.trans he.symm
    · exact (f.two_degree_four_marks_impossible (he ▸ hvL) (hf ▸ hwL)
        (he ▸ hD) (hf ▸ hd)).elim
    · exact (f.two_degree_four_marks_impossible (hf ▸ hwL) (he ▸ hvL)
        (hf ▸ hd) (he ▸ hD)).elim
    · exact hf.trans he.symm
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  have hx : 1≤x := card_pos.mpr ⟨v,hvL⟩
  have hFew := f.ordinary_fragile_card_le_two (f.allFragile.erase v) (erase_subset _ _)
    (fun w hw => f.ordinary_triangleCount (mem_erase.mp hw).2
      (fun hh => (mem_erase.mp hw).1 (hUnique w (mem_erase.mp hw).2 hh)))
  rw [card_erase_of_mem hv,f.fragile_card f.large] at hFew
  change x+y-1≤2 at hFew
  by_cases hx3 : x=3
  · exact f.single_degree_four_all_large_impossible hvL hD hUnique hx3 (by omega)
  by_cases hy2 : y=2
  · exact f.single_degree_four_all_small_impossible hvL hD hUnique (by omega) hy2
  exact f.single_degree_four_small_counts_impossible hvL hD hUnique (by omega) (by omega)

/-- A canonical one-A-only support frame can only survive with two ordinary
fragiles on the smaller side and six exceptional vertices on the larger side. -/
theorem reduces_to_six_exception_terminal :
    (f.fragile f.large).card=0 ∧ (f.fragile (!f.large)).card=2 ∧
      (f.exceptional f.large).card=6 := by
  have hOrd (w : V) (hw : w∈f.allFragile) : triangleCount G w=2 ∨ triangleCount G w=3 :=
    f.ordinary_triangleCount hw (f.no_degree_four_fragile hw)
  have hFew := f.ordinary_fragile_card_le_two f.allFragile (Subset.refl _) hOrd
  have hTwo : f.allFragile.card=2 := by
    by_contra hh
    exact f.at_most_one_impossible (by omega)
  have hx0 : (f.fragile f.large).card=0 := by
    by_contra hh
    exact f.two_ordinary_large_present_impossible hTwo (by omega) hOrd
  have hy2 := hTwo
  rw [f.fragile_card f.large,hx0,zero_add] at hy2
  have hEA := f.exceptional_card f.large
  rw [if_pos rfl,hy2] at hEA
  have hE : (f.exceptional f.large).card=6 := by
    by_contra hh
    exact f.two_small_fragiles_small_exception_impossible hx0 hy2 (by omega)
  exact ⟨hx0,hy2,hE⟩

#print axioms single_degree_four_all_small_impossible
#print axioms no_degree_four_fragile
#print axioms reduces_to_six_exception_terminal
end Wowii384b.Kernel.OddAOnlyFrame

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct the exact A-only proof frame from the two-split alternative of
the support trichotomy. -/
theorem odd_Aonly_frame_of_two_split_indices
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V=33) (hH : (highVertices G).card=29) (hCount : (countSet G).card=31)
    (hF : Fails G) (c : V → Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hA : (highSide G c q).card=15)
    (x y l : Fin 3 → V) (hl : Function.Injective l)
    (hLow : ∀ i, l i∈lowTwo G) (hx : ∀ i, x i∈highSide G c q)
    (hy : ∀ i, y i∈highVertices G) (hxy : ∀ i, G.Adj (x i) (y i))
    (hL : ∀ i, cutNbrs G (l i)={x i,y i})
    (hSplit : let T := univ.filter (fun i => y i∈highSide G c (!q))
      Set.InjOn x (T : Set (Fin 3)) ∧ T.card=2 ∧ (T.image y).card=2) :
    Nonempty (OddAOnlyFrame G) := by
  classical
  let T := univ.filter (fun i => y i∈highSide G c (!q))
  have hS : Set.InjOn x (↑T : Set (Fin 3)) ∧ T.card=2 ∧ (T.image y).card=2 := hSplit
  obtain ⟨hInj,hTC,hYC⟩ := hS
  obtain ⟨i,j,hij,hijT⟩ := card_eq_two.mp hTC
  have hiT : i∈T := hijT.symm ▸ mem_insert_self _ _
  have hjT : j∈T := hijT.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hComp : (univ\T : Finset (Fin 3)).card=1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hTC]
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0<(univ\T : Finset (Fin 3)).card)
  have hkT := (mem_sdiff.mp hk).2
  have hki : k≠i := fun e=>hkT (e.symm ▸ hiT)
  have hkj : k≠j := fun e=>hkT (e.symm ▸ hjT)
  have hyij : y i≠y j := by
    intro he
    simp [hijT,he] at hYC
  have hYk : y k∈highSide G c q := by
    have hUnion := highSides_union G c q
    have hh := mem_union.mp (hUnion.symm ▸ hy k)
    exact hh.resolve_right (fun h => hkT (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact ⟨{
    conn := hc
    shape := hShape
    n := hN
    h := hH
    t := hCount
    fail := hF
    color := c
    maximum := hMax
    large := q
    sizeA := hA
    p := l k
    q := l i
    l := l j
    hs := x k
    ht := y k
    x := x i
    y := y i
    x' := x j
    y' := y j
    lowP := hLow k
    lowQ := hLow i
    lowL := hLow j
    pq := fun he=>hki (hl he)
    lp := fun he=>hkj (hl he).symm
    lq := fun he=>hij (hl he).symm
    supportA := hx k
    supportA' := hYk
    supportNe := (hxy k).ne
    splitA := hx i
    splitB := (mem_filter.mp hiT).2
    splitA' := hx j
    splitB' := (mem_filter.mp hjT).2
    splitANe := fun he => hij (hInj hiT hjT he)
    splitBNe := hyij
    nbrP := hL k
    nbrQ := hL i
    nbrL := hL j
  }⟩

#print axioms odd_Aonly_frame_of_two_split_indices
end Wowii384b.Kernel
