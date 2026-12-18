import OddAOnlyFrame

namespace Wowii384b.Kernel.OddAOnlyFrame
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : OddAOnlyFrame G)

noncomputable def lightException (j : Bool) : Finset V :=
  (f.exceptional j).filter (fun w => triangleCount G w≤15)

theorem row_three_light (j : Bool) {w : V} (hw : w∈f.side j)
    (h3 : ((cutNbrs G w)\f.side j).card=3) : triangleCount G w≤15 := by
  have hSub : crossNbrs G f.color w ⊆ (cutNbrs G w)\f.side j := by
    intro a ha
    obtain ⟨had,hOpp⟩ := mem_crossNbrs.mp ha
    exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,fun h =>
      hOpp ((highSide_mem.mp hw).2.trans (highSide_mem.mp h).2.symm)⟩
  have hCross := (card_le_card hSub).trans_eq h3
  have hD := maximal_cut_stable G f.color f.maximum w
  have hSix : (cutNbrs G w).card≤6 := by omega
  exact (triangleCount_le_choose_cutNbrs G w).trans
    ((Nat.choose_le_choose 2 hSix).trans_eq (by decide : Nat.choose 6 2=15))

theorem linked_double_budget_light_counting (F : Finset V) (hF : F⊆f.allFragile)
    (hOrd : ∀ w∈F, triangleCount G w=2 ∨ triangleCount G w=3)
    (j : Bool) {v : V} (hv : v∈f.side j) :
    2*(f.linked (!j) v).card.choose 2+3*F.card ≤
      2*((f.linked (!j) v).card/2)+9+3*(f.lightException j).card := by
  classical
  let A := f.baseline j
  let R := f.linked (!j) v
  let E := f.lightException j
  have hx : v∈A := by unfold A baseline; split <;> simp [hv]
  have hAR : Disjoint A R :=
    (f.opposite_disjoint_baseline j).mono_right (fun _ hr => (f.linked_spec hr).2.1)
  have hPar (r : V) (hr : r∈R) : ∃ p, p∉A ∧ G.Adj r p := by
    obtain ⟨w,hw⟩ := (f.linked_spec hr).2.2.2
    exact ⟨w,fun h=>Finset.disjoint_left.mp (f.opposite_disjoint_baseline j) h (mem_inter.mp hw).2,
      mem_cutNbrs.mp (mem_inter.mp hw).1⟩
  have hNoF (w : V) (hw : w∈A) (h2 : ((cutNbrs G w)\A).card=2)
      (r : V) (hr : r∈R) : ¬G.Adj w r := by
    by_cases hwS : w∈f.side j
    · rw [f.row_equality j hwS] at h2
      exact f.no_opposite_fragile_neighbor (f.linked_spec hr).2.1 (f.linked_spec hr).2.2.1
        (by
          change w∈oddEffectiveFragile G f.color (!(!j))
          rw [Bool.not_not]
          exact mem_filter.mpr ⟨hwS,h2⟩)
    · obtain ⟨_,rfl⟩ := f.extra_is_p hw hwS
      exact fun h => f.no_p_neighbor_of_regular (f.linked_spec hr).2.1 (f.linked_spec hr).2.2.1 h.symm
  have hRowSide (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) : w∈f.side j := by
    by_contra hn
    obtain ⟨hj,he⟩ := f.extra_is_p hw hn
    subst w
    have he' := f.extra_has_row_two hj
    change ((cutNbrs G f.p)\f.baseline j).card=3 at h3
    omega
  have hRowH (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) : w∈highVertices G :=
    f.side_high (hRowSide w hw h3)
  have hRowF (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) : w∉F := by
    intro hh
    have hSide := hRowSide w hw h3
    rw [f.row_equality j hSide] at h3
    have hEq : f.allFragile=f.fragile j∪f.fragile (!j) := by
      by_cases he : j=f.large
      · rw [he]; rfl
      · rw [Bool.eq_not_of_ne he,Bool.not_not,union_comm]; rfl
    have hh' := hF hh
    rw [hEq] at hh'
    rcases mem_union.mp hh' with h|h
    · have ht := (mem_filter.mp h).2
      change ((cutNbrs G w)\f.side j).card=2 at ht
      omega
    · exact Finset.disjoint_left.mp (f.side_disjoint j) hSide (mem_filter.mp h).1
  have hRowD (w : V) (hw : w∈A) (h3 : ((cutNbrs G w)\A).card=3) (hE : w∉E) :
      (cutNbrs G w).card≤4 := by
    have hSide := hRowSide w hw h3
    rw [f.row_equality j hSide] at h3
    have hD := f.regular_internal_le_one hSide (fun he => hE (mem_filter.mpr
      ⟨he,f.row_three_light j hSide h3⟩))
    have hB := card_sdiff_add_card_inter (cutNbrs G w) (f.side j)
    omega
  have hFH : F⊆highVertices G := fun _ hw =>
    (mem_union.mp (hF hw)).elim (fun h=>f.side_high (mem_filter.mp h).1) (fun h=>f.side_high (mem_filter.mp h).1)
  have hFT (w : V) (hw : w∈F) : triangleCount G w=2 ∨ triangleCount G w=3 := hOrd w hw
  have hMatch (w : V) (hw : w∈R) : (cutNbrs G w∩R).card≤1 := by
    have h := f.regular_internal_le_one (f.linked_spec hw).2.1 (f.linked_spec hw).2.2.1
    exact (card_le_card (fun _ he=>mem_inter.mpr ⟨(mem_inter.mp he).1,(f.linked_spec (mem_inter.mp he).2).2.1⟩)).trans h
  have hN := f.n
  have hH := f.h
  have hT := f.t
  exact odd_linked_double_with_canonical_weight G f.shape (by omega) (by omega) A R E F
    (f.baseline_omit j) (by rw [f.baseline_card j,f.t]) f.fail v hx hAR hPar
    (fun _ hr => (f.linked_spec hr).1) hNoF hRowH hRowF hRowD hFH hFT hMatch

theorem linked_cap_light_counting (F : Finset V) (hF : F⊆f.allFragile)
    (hOrd : ∀ w∈F, triangleCount G w=2 ∨ triangleCount G w=3)
    (j : Bool) {v : V} (hv : v∈f.side j)
    (n lim : ℕ) (hNum : ∀ r : Fin 16, 2*r.val.choose 2 ≤ 2*(r.val/2)+n → r.val≤lim)
    (hBud : 9+3*(f.lightException j).card≤n+3*F.card) :
    (f.linked (!j) v).card≤lim := by
  classical
  have hR := (card_le_card (show f.linked (!j) v⊆f.side (!j) from fun _ r => (f.linked_spec r).2.1)).trans
    (f.side_card_le_fifteen (!j))
  have hW := f.linked_double_budget_light_counting F hF hOrd j hv
  apply hNum ⟨(f.linked (!j) v).card,by omega⟩
  change 2*(f.linked (!j) v).card.choose 2≤2*((f.linked (!j) v).card/2)+n
  omega


theorem common_bound_misses_fragile (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (a : V) :
    ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card ≤
      (f.side (!j)).card-(f.fragile (!j)).card := by
  have hSub : ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)) ⊆ f.side (!j) \ f.fragile (!j) := by
    intro w hw
    obtain ⟨hN,hS⟩ := mem_inter.mp hw
    exact mem_sdiff.mpr ⟨hS,fun hh => f.no_opposite_fragile_neighbor hv hReg hh
      (mem_cutNbrs.mp (mem_inter.mp hN).1).symm⟩
  exact (card_le_card hSub).trans_eq (card_sdiff_of_subset (filter_subset _ _))

theorem lightException_total_bound {k : ℕ} (hk : 15≤k)
    (hCap : ∀ v∈highVertices G,
      v∉(f.exceptional f.large ∪ f.exceptional (!f.large)) → triangleCount G v≤k)
    (j : Bool) :
    30+(f.lightException j).card ≤
      k+(f.exceptional f.large ∪ f.exceptional (!f.large)).card := by
  let E := f.exceptional f.large ∪ f.exceptional (!f.large)
  let L := f.lightException j
  have hLE : L⊆E := by
    intro v hv
    have h := (mem_filter.mp hv).1
    by_cases hj : j=f.large
    · exact mem_union_left _ (hj ▸ h)
    · have he := Bool.eq_not_of_ne hj
      exact mem_union_right _ (he ▸ h)
  have hP := f.high_cap_outside_exception (E\L) k (by omega) (by
    intro v hv hn
    by_cases h : v∈E
    · have hel : v∈L := by
        by_contra hu
        exact hn (mem_sdiff.mpr ⟨h,hu⟩)
      exact ((mem_filter.mp hel).2).trans hk
    · exact hCap v hv h)
  rw [card_sdiff_of_subset hLE] at hP
  have hS := card_le_card hLE
  change 30+L.card≤k+E.card
  omega

private theorem aonly_pair_caps_numeric :
    ∀ x y : Fin 3, x.val+y.val=2 → 0<x.val →
      (2*x.val).choose 2+(14-y.val)+1≤21 ∧
      (2+2*y.val).choose 2+(15-x.val)+1≤21 := by
  decide +kernel

/-- In an A-only frame with two ordinary effective fragile vertices,
there cannot be an ordinary fragile on the larger side. -/
theorem two_ordinary_large_present_impossible
    (hTwo : f.allFragile.card=2) (hLarge : 0<(f.fragile f.large).card)
    (hOrd : ∀ w∈f.allFragile, triangleCount G w=2 ∨ triangleCount G w=3) : False := by
  classical
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let A := f.side f.large
  let B := f.side (!f.large)
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let E := EA∪EB
  have hXY := hTwo
  rw [f.fragile_card f.large] at hXY
  change x+y=2 at hXY
  change 0<x at hLarge
  have hNe : (!f.large)≠f.large := by cases f.large <;> decide
  have hEA := f.exceptional_card f.large
  rw [if_pos rfl] at hEA
  have hEB := f.exceptional_card (!f.large)
  rw [if_neg hNe,Bool.not_not,zero_add] at hEB
  change EA.card≤2+2*y at hEA
  change EB.card≤2*x at hEB
  have hE : E.card≤6 := (card_union_le _ _).trans (by omega)
  have hCommonA {v : V} (hv : v∈A) (hReg : v∉EA) (a : V) :
      ((cutNbrs G v∩cutNbrs G a)∩f.side (!f.large)).card≤14-y := by
    have h := f.common_bound_misses_fragile f.large hv hReg a
    rw [f.sideB_card] at h
    exact h
  have hCommonB {v : V} (hv : v∈B) (hReg : v∉EB) (a : V) :
      ((cutNbrs G v∩cutNbrs G a)∩f.side (!(!f.large))).card≤15-x := by
    have h := f.common_bound_misses_fragile (!f.large) hv hReg a
    rw [Bool.not_not,show (f.side f.large).card=15 from f.sizeA] at h
    simpa only [Bool.not_not] using h
  have hGeometry (r : ℕ)
      (hR1 : ∀ v∈A, (f.linked (!f.large) v).card≤r)
      (hR2 : ∀ v∈B, (f.linked f.large v).card≤r) :
      ∀ v∈highVertices G, v∉E → triangleCount G v≤r+21 := by
    intro v hv hNot
    rw [← f.side_union f.large] at hv
    rcases mem_union.mp hv with ha|hb
    · have hr : v∉EA := fun h => hNot (mem_union_left _ h)
      have hT := f.regular_triangle_linked_cap f.large ha hr (14-y)
        (fun a _ _ => hCommonA ha hr a)
      have hR := hR1 v ha
      have hCE := Nat.choose_le_choose 2 hEB
      have hN : (2*x).choose 2+(14-y)+1≤21 :=
        (aonly_pair_caps_numeric ⟨x,by omega⟩ ⟨y,by omega⟩ hXY hLarge).1
      change triangleCount G v≤(f.linked (!f.large) v).card+EB.card.choose 2+(14-y)+1 at hT
      omega
    · have hr : v∉EB := fun h => hNot (mem_union_right _ h)
      have hT := f.regular_triangle_linked_cap (!f.large) hb hr (15-x)
        (fun a _ _ => hCommonB hb hr a)
      rw [Bool.not_not] at hT
      have hR := hR2 v hb
      have hCE := Nat.choose_le_choose 2 hEA
      have hN : (2+2*y).choose 2+(15-x)+1≤21 :=
        (aonly_pair_caps_numeric ⟨x,by omega⟩ ⟨y,by omega⟩ hXY hLarge).2
      change triangleCount G v≤(f.linked f.large v).card+EA.card.choose 2+(15-x)+1 at hT
      omega
  have hNum4 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+15 → r.val≤4 := by
    decide +kernel
  have hNum3 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+6 → r.val≤3 := by
    decide +kernel
  have hNum2 : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+3 → r.val≤2 := by
    decide +kernel
  have hCA : ∀ v∈A, (f.linked (!f.large) v).card≤4 := by
    intro v hv
    exact f.linked_cap hOrd f.large hv 15 4 hNum4 (by change 9+3*EA.card≤15+3*f.allFragile.card; omega)
  have hCB : ∀ v∈B, (f.linked f.large v).card≤4 := by
    intro v hv
    simpa only [Bool.not_not] using f.linked_cap hOrd (!f.large) hv 15 4 hNum4 (by change 9+3*EB.card≤15+3*f.allFragile.card; omega)
  have hGeo25 := hGeometry 4 hCA hCB
  have hLight (k : ℕ) (hk : 15≤k) (hCap : ∀ v∈highVertices G, v∉E → triangleCount G v≤k)
      (j : Bool) : 30+(f.lightException j).card≤k+6 :=
    (f.lightException_total_bound (k:=k) hk hCap j).trans (Nat.add_le_add_left hE k)
  have hRadius (j : Bool) (r n : ℕ)
      (hNum : ∀ z : Fin 16, 2*z.val.choose 2≤2*(z.val/2)+n → z.val≤r)
      (hBound : 9+3*(f.lightException j).card≤n+6)
      (v : V) (hv : v∈f.side j) : (f.linked (!j) v).card≤r := by
    apply f.linked_cap_light_counting f.allFragile (Subset.refl _) hOrd j hv n r hNum
    simpa only [hTwo] using hBound
  have hLA₁ := hLight 25 (by decide) hGeo25 f.large
  have hLB₁ := hLight 25 (by decide) hGeo25 (!f.large)
  have hGeo24 := hGeometry 3
    (fun v hv => hRadius f.large 3 6 hNum3 (by omega) v hv)
    (fun v hv => by
      simpa only [Bool.not_not] using hRadius (!f.large) 3 6 hNum3 (by omega) v hv)
  have hLA₀ := hLight 24 (by decide) hGeo24 f.large
  have hLB₀ := hLight 24 (by decide) hGeo24 (!f.large)
  have hGeo23 := hGeometry 2
    (fun v hv => hRadius f.large 2 3 hNum2 (by omega) v hv)
    (fun v hv => by
      simpa only [Bool.not_not] using hRadius (!f.large) 2 3 hNum2 (by omega) v hv)
  have hPacking := f.high_cap_outside_exception E 23 (by decide) hGeo23
  omega

#print axioms row_three_light
#print axioms linked_double_budget_light_counting
#print axioms two_ordinary_large_present_impossible

theorem two_small_fragiles_small_exception_impossible (hx0 : (f.fragile f.large).card=0)
    (hy2 : (f.fragile (!f.large)).card=2) (hEA5 : (f.exceptional f.large).card≤5) : False := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let FB := f.fragile (!f.large)
  let I := (A\EA).filter (fun v => (cutNbrs G v∩A).card=0)
  let L := (A\EA).filter (fun v => (cutNbrs G v∩A).Nonempty)
  have hEA : EA.card≤5 := hEA5
  have hEB : EB=∅ := by
    have h := f.exceptional_card (!f.large)
    have hNe : (!f.large)≠f.large := by cases f.large <;> decide
    rw [if_neg hNe,Bool.not_not,hx0] at h
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hAll : f.allFragile.card=2 := by rw [f.fragile_card f.large,hx0,hy2,zero_add]
  have hOrdB (w : V) (hw : w∈f.fragile (!f.large)) : triangleCount G w=2 ∨ triangleCount G w=3 := by
    have hAs : (highSide G f.color f.large).card+1=((countSet G).card+1)/2 := by
      rw [f.sizeA,f.t]
    have hDeg := odd_small_fragile_degree_three G f.color f.maximum f.large hAs f.fail hw
    exact f.ordinary_triangleCount (mem_union_right _ hw) (by omega)
  have hOrd (w : V) (hw : w∈f.allFragile) : triangleCount G w=2 ∨ triangleCount G w=3 := by
    rcases mem_union.mp hw with hw|hw
    · rw [card_eq_zero.mp hx0] at hw
      exact (notMem_empty _ hw).elim
    · exact hOrdB w hw
  have hBc (v : V) (hv : v∈B) : (f.linked f.large v).card≤2 := by
    have hh : (f.exceptional (!f.large)).card=0 := by simp [show f.exceptional (!f.large)=∅ from hEB]
    have hNum : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+3 → r.val≤2 := by decide +kernel
    simpa only [Bool.not_not] using
      f.linked_cap hOrd (!f.large) hv 3 2 hNum (by rw [hh,hAll])
  have hAc (v : V) (hv : v∈A) : (f.linked (!f.large) v).card≤5 := by
    have hNum : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+18 → r.val≤5 := by decide +kernel
    exact f.linked_cap hOrd f.large hv 18 5 hNum (by omega)
  have hFB2 : FB.card = 2 := hy2
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<FB.card)
  have hzB : z∈B := (mem_filter.mp hz).1
  have hRegB (v : V) (hv : v∈B) : (cutNbrs G v∩B).card≤1 :=
    f.regular_internal_le_one hv (by rw [show f.exceptional (!f.large)=∅ from hEB]; exact notMem_empty _)
  have hILight (v : V) (hv : v∈I) : triangleCount G v≤7 := by
    let Y := cutNbrs G v∩B
    obtain ⟨hvA,hvE⟩ := mem_sdiff.mp (mem_filter.mp hv).1
    have hNoZ := f.no_opposite_fragile_neighbor hvA hvE hz
    have hY : Y ⊆ B.erase z := by
      intro w hw
      obtain ⟨hN,hwB⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨fun e=>hNoZ (e ▸ (mem_cutNbrs.mp hN).symm),hwB⟩
    have hYC := card_le_card hY
    rw [card_erase_of_mem hzB,f.sideB_card] at hYC
    have hMatch (w : V) (hw : w∈Y) : (cutNbrs G w∩Y).card≤1 :=
      (card_le_card (show cutNbrs G w∩Y⊆cutNbrs G w∩B from
        fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (mem_inter.mp h).2).2⟩)).trans
        (hRegB w (mem_inter.mp hw).2)
    have hE := adjacent_pairs_card_le_half G Y hMatch
    have hInt : cutNbrs G v∩A=∅ := card_eq_zero.mp (mem_filter.mp hv).2
    have hT := f.regular_triangle_cap f.large hvA hvE 0 (by
      intro a ha hadj
      have h : a∈cutNbrs G v∩A := mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,ha⟩
      rw [hInt] at h
      exact (notMem_empty _ h).elim)
    change triangleCount G v≤(adjacentPairFamily G Y).card+0+1 at hT
    omega
  have hIC : I.card≤4 := by
    have hDis : Disjoint I FB := (f.side_disjoint f.large).mono
      ((filter_subset _ _).trans sdiff_subset) (filter_subset _ _)
    have hSub : I∪FB ⊆ (highVertices G).filter (fun v=>triangleCount G v≤7) := by
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact mem_filter.mpr ⟨f.side_high (mem_sdiff.mp (mem_filter.mp h).1).1,hILight v h⟩
      · have ht := hOrdB v h
        exact mem_filter.mpr ⟨f.side_high (mem_filter.mp h).1,by omega⟩
    have hH := f.h
    have hN := f.n
    have hT := f.t
    have h := (card_le_card hSub).trans (odd_canonical_high_cutoff_light_card G f.shape
      (by omega) (by omega) 7)
    rw [card_union_of_disjoint hDis] at h
    change FB.card=2 at hy2
    omega
  have hAcover : A⊆ EA ∪ I ∪ L := by
    intro v hv
    by_cases hE : v∈EA
    · exact mem_union_left _ (mem_union_left _ hE)
    · have h : v∈A\EA := mem_sdiff.mpr ⟨hv,hE⟩
      by_cases hInt : (cutNbrs G v∩A).Nonempty
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hInt⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,by rw [card_eq_zero]; exact not_nonempty_iff_eq_empty.mp hInt⟩))
  have hCL : 6≤L.card := by
    have hC := (card_le_card hAcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have hA := f.sizeA
    change A.card=15 at hA
    omega
  have hMixed (v a : V) : ((cutNbrs G v∩cutNbrs G a)∩A).card+(L\cutNbrs G v).card≤15 := by
    have hDis : Disjoint ((cutNbrs G v∩cutNbrs G a)∩A) (L\cutNbrs G v) :=
      Finset.disjoint_left.mpr (fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp (mem_inter.mp h1).1).1)
    have hSub : ((cutNbrs G v∩cutNbrs G a)∩A)∪(L\cutNbrs G v)⊆A := by
      intro w hw
      rcases mem_union.mp hw with h|h
      · exact (mem_inter.mp h).2
      · exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
    have h := card_le_card hSub
    rw [card_union_of_disjoint hDis] at h
    exact h.trans_eq f.sizeA
  have hMixedBound (v : V) (hv : v∈B) (a : V) :
      ((cutNbrs G v∩cutNbrs G a)∩A).card≤11 := by
    have hEq : L∩cutNbrs G v=f.linked f.large v := by
      ext w
      simp only [L,linked,mem_inter,mem_filter,mem_sdiff,A,EA]
      tauto
    have hC := card_sdiff_add_card_inter L (cutNbrs G v)
    rw [hEq] at hC
    have h := hMixed v a
    have hBW := hBc v hv
    omega
  have hPcap := f.high_cap_outside_exception (EA∪EB) 24 (by decide) (by
    intro v hv hE
    rw [←f.side_union f.large] at hv
    rcases mem_union.mp hv with hv|hv
    · have h := f.regular_triangle_linked_cap f.large hv (fun h=>hE (mem_union_left _ h)) 14
        (fun a _ _=>by rw [←f.sideB_card]; exact f.high_common_le_other_side_size f.large v a)
      change triangleCount G v≤(f.linked (!f.large) v).card+EB.card.choose 2+14+1 at h
      rw [hEB,card_empty] at h
      have h0 : (0:ℕ).choose 2=0 := by decide
      rw [h0] at h
      have hn := hAc v hv
      omega
    · have h := f.regular_triangle_linked_cap (!f.large) hv (fun h=>hE (mem_union_right _ h)) 11
        (fun a _ _=>by simpa only [Bool.not_not] using hMixedBound v hv a)
      rw [Bool.not_not] at h
      change triangleCount G v≤(f.linked f.large v).card+EA.card.choose 2+11+1 at h
      have hn := hBc v hv
      have h10 := (Nat.choose_le_choose 2 hEA).trans_eq (by decide : (5:ℕ).choose 2=10)
      omega)
  rw [hEB,union_empty] at hPcap
  omega



#print axioms two_small_fragiles_small_exception_impossible
end Wowii384b.Kernel.OddAOnlyFrame
