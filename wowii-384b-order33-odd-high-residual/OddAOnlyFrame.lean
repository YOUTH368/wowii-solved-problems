import OddOrder33PairedExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

structure OddAOnlyFrame (G : SimpleGraph V) where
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
  l : V
  hs : V
  ht : V
  x : V
  y : V
  x' : V
  y' : V
  lowP : p∈lowTwo G
  lowQ : q∈lowTwo G
  lowL : l∈lowTwo G
  pq : p≠q
  lp : l≠p
  lq : l≠q
  supportA : hs∈highSide G color large
  supportA' : ht∈highSide G color large
  supportNe : hs≠ht
  splitA : x∈highSide G color large
  splitB : y∈highSide G color (!large)
  splitA' : x'∈highSide G color large
  splitB' : y'∈highSide G color (!large)
  splitANe : x≠x'
  splitBNe : y≠y'
  nbrP : cutNbrs G p={hs,ht}
  nbrQ : cutNbrs G q={x,y}
  nbrL : cutNbrs G l={x',y'}


namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

noncomputable def side (j : Bool) : Finset V := highSide G f.color j
noncomputable def baseline (j : Bool) : Finset V := if j=f.large then f.side j else insert f.p (f.side j)
noncomputable def fragile (j : Bool) : Finset V := oddEffectiveFragile G f.color j
noncomputable def exceptional (j : Bool) : Finset V :=
  (if j=f.large then ({f.hs,f.ht}:Finset V) else ∅) ∪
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
  intro h
  have h1 := mem_lowTwo.mp hv
  have h2 := mem_highVertices.mp h
  omega

theorem p_not_side (j : Bool) : f.p∉f.side j := fun h =>
  low_not_high f.lowP (f.side_high h)

theorem row_equality (j : Bool) {v : V} (hv : v∈f.side j) :
    (cutNbrs G v)\f.baseline j = (cutNbrs G v)\f.side j := by
  by_cases hj : j=f.large
  · simp [baseline,hj]
  · have hj' := Bool.eq_not_of_ne hj
    have hNo : ¬G.Adj v f.p := by
      intro h
      have he := mem_cutNbrs.mpr h.symm
      rw [f.nbrP,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA (hj' ▸ hv)
      · exact Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA' (hj' ▸ hv)
    rw [baseline,if_neg hj]
    ext z
    simp only [mem_sdiff,mem_insert,not_or]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,
      fun h=>⟨h.1,fun he=>hNo (he ▸ mem_cutNbrs.mp h.1),h.2⟩⟩

theorem baseline_card (j : Bool) : (f.baseline j).card=15 := by
  by_cases hj : j=f.large
  · subst j
    simpa [baseline,side] using f.sizeA
  · have he := Bool.eq_not_of_ne hj
    rw [baseline,if_neg hj,card_insert_of_notMem (f.p_not_side j),he,f.sideB_card]

theorem baseline_omit (j : Bool) : CanOmit G (f.baseline j) := by
  by_cases hj : j=f.large
  · simpa [baseline,hj,side] using highSide_omit G f.color f.maximum j
  · have he := Bool.eq_not_of_ne hj
    rw [baseline,if_neg hj,he]
    have hBase := highSide_omit G f.color f.maximum (!f.large)
    have hs : f.hs ∉ f.side (!f.large) := fun hs => Finset.disjoint_left.mp
      (f.side_disjoint f.large) f.supportA hs
    have ht : f.ht ∉ f.side (!f.large) := fun ht => Finset.disjoint_left.mp
      (f.side_disjoint f.large) f.supportA' ht
    have hsp : f.hs ≠ f.p := fun e => low_not_high f.lowP (e ▸ f.side_high f.supportA)
    have htp : f.ht ≠ f.p := fun e => low_not_high f.lowP (e ▸ f.side_high f.supportA')
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨f.hs,f.ht,by simp [hsp,hs],by simp [htp,ht],f.supportNe,
        mem_cutNbrs.mp (by simp [f.nbrP]),mem_cutNbrs.mp (by simp [f.nbrP])⟩
    · obtain ⟨a,b,ha,hb,hab,hva,hvb⟩ := hBase v hv
      have hnp : ¬G.Adj v f.p := by
        intro hh
        have h := mem_cutNbrs.mpr hh.symm
        rw [f.nbrP,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact hs hv
        · exact ht hv
      exact ⟨a,b,by simp [side,ha,show a≠f.p from fun e => hnp (e ▸ hva)],
        by simp [side,hb,show b≠f.p from fun e => hnp (e ▸ hvb)],hab,hva,hvb⟩

theorem extra_is_p {j : Bool} {v : V} (hv : v∈f.baseline j) (hNot : v∉f.side j) :
    j≠f.large ∧ v=f.p := by
  by_cases hj : j=f.large
  · exact (hNot (by simpa [baseline,hj] using hv)).elim
  · have h : v=f.p ∨ v∈f.side j := by simpa [baseline,hj] using hv
    exact ⟨hj,h.resolve_right hNot⟩

theorem extra_has_row_two {j : Bool} (hj : j≠f.large) :
    ((cutNbrs G f.p)\f.baseline j).card=2 := by
  have hj' := Bool.eq_not_of_ne hj
  have hsp : f.hs≠f.p := fun e=>low_not_high f.lowP (e ▸ f.side_high f.supportA)
  have htp : f.ht≠f.p := fun e=>low_not_high f.lowP (e ▸ f.side_high f.supportA')
  have hsB : f.hs∉f.side j :=
    fun h=>Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA (hj' ▸ h)
  have htB : f.ht∉f.side j :=
    fun h=>Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA' (hj' ▸ h)
  have hEq : (cutNbrs G f.p)\f.baseline j = {f.hs,f.ht} := by
    rw [f.nbrP,baseline,if_neg hj]
    ext v
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or]
    constructor
    · exact And.left
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,hsp,hsB⟩
      · exact ⟨Or.inr rfl,htp,htB⟩
  rw [hEq]
  simp [f.supportNe]

theorem exceptional_sub (j : Bool) : f.exceptional j⊆f.side j := by
  apply union_subset
  · by_cases hj : j=f.large
    · rw [if_pos hj,hj]
      exact insert_subset f.supportA (singleton_subset_iff.mpr f.supportA')
    · rw [if_neg hj]
      exact empty_subset _
  · exact biUnion_subset.mpr (fun _ _ => inter_subset_right)


theorem no_opposite_fragile_neighbor {j : Bool} {v : V}
    (hv : v∈f.side j) (hReg : v∉f.exceptional j)
    {w : V} (hw : w∈f.fragile (!j)) : ¬G.Adj w v := by
  intro had
  exact hReg (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hv⟩⟩))

theorem baseline_high_mem {j : Bool} {v : V} (hv : v∈f.side j) : v∈f.baseline j := by
  unfold baseline
  split <;> simp [hv]

theorem opposite_disjoint_baseline (j : Bool) : Disjoint (f.baseline j) (f.side (!j)) := by
  by_cases hj : j=f.large
  · rw [baseline,if_pos hj]; exact f.side_disjoint j
  · rw [baseline,if_neg hj]
    apply Finset.disjoint_left.mpr
    intro v h hv
    rcases mem_insert.mp h with rfl|h
    · exact f.p_not_side (!j) hv
    · exact Finset.disjoint_left.mp (f.side_disjoint j) h hv

theorem no_p_neighbor_of_regular {j : Bool} {v : V}
    (hv : v∈f.side j) (hReg : v∉f.exceptional j) : ¬G.Adj v f.p := by
  intro had
  have he := mem_cutNbrs.mpr had.symm
  rw [f.nbrP,mem_insert,mem_singleton] at he
  by_cases hj : j=f.large
  · apply hReg
    exact mem_union_left _ (by simp [hj,he])
  · have hj' := Bool.eq_not_of_ne hj
    rcases he with rfl|rfl
    · exact Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA (hj' ▸ hv)
    · exact Finset.disjoint_left.mp (f.side_disjoint f.large) f.supportA' (hj' ▸ hv)

theorem row_three_of_regular_adjacent {j : Bool} {v w : V}
    (hv : v∈f.side (!j)) (hReg : v∉f.exceptional (!j))
    (hw : w∈f.baseline j) (hwv : G.Adj w v) :
    3 ≤ ((cutNbrs G w)\f.baseline j).card := by
  obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := f.baseline_omit j w hw
  have h₂ : 1<((cutNbrs G w)\f.baseline j).card :=
    one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
      b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩,hab⟩
  by_contra hh
  have hTwo : ((cutNbrs G w)\f.baseline j).card=2 := by omega
  by_cases hwS : w∈f.side j
  · rw [f.row_equality j hwS] at hTwo
    have hef : w ∈ f.fragile (!(!j)) := by
      rw [Bool.not_not]
      exact mem_filter.mpr ⟨hwS,hTwo⟩
    exact f.no_opposite_fragile_neighbor hv hReg hef hwv
  · obtain ⟨_,rfl⟩ := f.extra_is_p hw hwS
    exact f.no_p_neighbor_of_regular hv hReg hwv.symm

theorem regular_internal_le_one {j : Bool} {v : V}
    (hv : v∈f.side j) (hReg : v∉f.exceptional j) :
    (cutNbrs G v∩f.side j).card≤1 := by
  by_contra hh
  have hTwo : 1<(cutNbrs G v∩f.side j).card := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hTwo
  have hd := f.opposite_disjoint_baseline (!j)
  rw [Bool.not_not] at hd
  have hOut (w : V) (hw : w∈f.side j) : w∉f.baseline (!j) :=
    fun he => Finset.disjoint_left.mp hd he hw
  have ha' := mem_cutNbrs.mp (mem_inter.mp ha).1
  have hb' := mem_cutNbrs.mp (mem_inter.mp hb).1
  apply odd_regular_add_one_failure G (f.baseline (!j)) (f.baseline_omit (!j)) f.fail
    (by rw [f.baseline_card (!j),f.t]) (hOut v hv)
    (hOut a (mem_inter.mp ha).2) (hOut b (mem_inter.mp hb).2)
    ha'.ne.symm hb'.ne.symm hab ha' hb'
  intro w hw had
  exact f.row_three_of_regular_adjacent (j:=!j) (by simpa only [Bool.not_not] using hv)
    (by simpa only [Bool.not_not] using hReg) hw had


theorem linked_spec {j : Bool} {v w : V} (hw : w∈f.linked j v) :
    G.Adj v w ∧ w∈f.side j ∧ w∉f.exceptional j ∧ (cutNbrs G w∩f.side j).Nonempty := by
  obtain ⟨hN,hReg,hMate⟩ := mem_filter.mp hw
  exact ⟨mem_cutNbrs.mp (mem_inter.mp hN).1,(mem_inter.mp hN).2,hReg,hMate⟩


theorem linked_double_budget_counting (F : Finset V) (hF : F⊆f.allFragile)
    (hOrd : ∀ w∈F, triangleCount G w=2 ∨ triangleCount G w=3)
    (j : Bool) {v : V} (hv : v∈f.side j) :
    2*(f.linked (!j) v).card.choose 2+3*F.card ≤
      2*((f.linked (!j) v).card/2)+9+3*(f.exceptional j).card := by
  classical
  let A := f.baseline j
  let R := f.linked (!j) v
  let E := f.exceptional j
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
    have hD := f.regular_internal_le_one hSide hE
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

theorem linked_cap_counting (F : Finset V) (hF : F⊆f.allFragile)
    (hOrd : ∀ w∈F, triangleCount G w=2 ∨ triangleCount G w=3)
    (j : Bool) {v : V} (hv : v∈f.side j)
    (n lim : ℕ) (hNum : ∀ r : Fin 16, 2*r.val.choose 2 ≤ 2*(r.val/2)+n → r.val≤lim)
    (hBud : 9+3*(f.exceptional j).card≤n+3*F.card) :
    (f.linked (!j) v).card≤lim := by
  classical
  have hR := (card_le_card (show f.linked (!j) v⊆f.side (!j) from fun _ r => (f.linked_spec r).2.1)).trans
    (f.side_card_le_fifteen (!j))
  have hW := f.linked_double_budget_counting F hF hOrd j hv
  apply hNum ⟨(f.linked (!j) v).card,by omega⟩
  change 2*(f.linked (!j) v).card.choose 2≤2*((f.linked (!j) v).card/2)+n
  omega

theorem linked_double_budget (hOrd : ∀ w∈f.allFragile, triangleCount G w=2 ∨ triangleCount G w=3)
    (j : Bool) {v : V} (hv : v∈f.side j) :
    2*(f.linked (!j) v).card.choose 2+3*f.allFragile.card ≤
      2*((f.linked (!j) v).card/2)+9+3*(f.exceptional j).card :=
  f.linked_double_budget_counting f.allFragile (Subset.refl _) hOrd j hv

theorem linked_cap (hOrd : ∀ w∈f.allFragile, triangleCount G w=2 ∨ triangleCount G w=3)
    (j : Bool) {v : V} (hv : v∈f.side j)
    (n lim : ℕ) (hNum : ∀ r : Fin 16, 2*r.val.choose 2 ≤ 2*(r.val/2)+n → r.val≤lim)
    (hBud : 9+3*(f.exceptional j).card≤n+3*f.allFragile.card) :
    (f.linked (!j) v).card≤lim :=
  f.linked_cap_counting f.allFragile (Subset.refl _) hOrd j hv n lim hNum hBud

end OddAOnlyFrame

private theorem odd_aonly_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem odd_aonly_restricted_common (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  rw [inter_right_comm,odd_aonly_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,odd_aonly_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem odd_aonly_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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

private theorem odd_aonly_triangleFamily_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1


namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem split_neighbors_not_both {v : V}
    (hQ : G.Adj v f.q) (hL : G.Adj v f.l) : False := by
  have hq := mem_cutNbrs.mpr hQ.symm
  have hl := mem_cutNbrs.mpr hL.symm
  rw [f.nbrQ,mem_insert,mem_singleton] at hq
  rw [f.nbrL,mem_insert,mem_singleton] at hl
  rcases hq with he|he <;> rcases hl with he'|he'
  · exact f.splitANe (he.symm.trans he')
  · exact Finset.disjoint_left.mp (f.side_disjoint f.large)
      f.splitA ((he.symm.trans he').symm ▸ f.splitB')
  · exact Finset.disjoint_left.mp (f.side_disjoint f.large)
      f.splitA' ((he.symm.trans he') ▸ f.splitB)
  · exact f.splitBNe (he.symm.trans he')

theorem regular_low_cost (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) :
    (∑ z∈cutNbrs G v\highVertices G, ((cutNbrs G z).card-1))≤1 := by
  classical
  have hN := f.n
  have hH := f.h
  have hT := f.t
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hCard,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G = ({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq,f.lp.symm,f.lq.symm]; omega)
  have hNoP := f.no_p_neighbor_of_regular hv hReg
  let N := cutNbrs G v\highVertices G
  let P := N.filter (fun w => 0<(cutNbrs G w).card-1)
  have hP (u : V) (hu : u∈P) : u=f.q ∨ u=f.l := by
    obtain ⟨huN,hp⟩ := mem_filter.mp hu
    obtain ⟨huAdj,huHigh⟩ := mem_sdiff.mp huN
    rcases hCover u with h|h|h
    · exact (huHigh h).elim
    · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
      exact h.resolve_left (fun e => hNoP (e ▸ mem_cutNbrs.mp huAdj))
    · rw [h,hZ,card_singleton] at hp
      omega
  have hPA (u : V) (hu : u∈P) : G.Adj v u :=
    mem_cutNbrs.mp (mem_sdiff.mp (mem_filter.mp hu).1).1
  have hPC : P.card≤1 := by
    by_cases hq : f.q∈P
    · have hSub : P⊆{f.q} := by
        intro u hu
        apply mem_singleton.mpr
        exact (hP u hu).resolve_right (fun e => f.split_neighbors_not_both
          (hPA _ hq) (e ▸ hPA _ hu))
      simpa only [card_singleton] using card_le_card hSub
    · have hSub : P⊆{f.l} := fun u hu => mem_singleton.mpr ((hP u hu).resolve_left
        (fun e => hq (e ▸ hu)))
      simpa only [card_singleton] using card_le_card hSub
  have hPE : (∑ u∈P,((cutNbrs G u).card-1)) ≤ P.card := by
    calc
      _ ≤ ∑ _u∈P,1 := sum_le_sum (fun u hu => by
        rcases hP u hu with rfl|rfl
        · rw [mem_lowTwo.mp f.lowQ]
        · rw [mem_lowTwo.mp f.lowL])
      _ = _ := by rw [sum_const_nat (m:=1) (fun _ _ => rfl),mul_one]
  have hEq : (∑ u∈N,((cutNbrs G u).card-1)) = ∑ u∈P,((cutNbrs G u).card-1) := by
    rw [show P=N.filter (fun u=>0<(cutNbrs G u).card-1) from rfl,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : 0<(cutNbrs G u).card-1
    · rw [if_pos h]
    · rw [if_neg h]; omega
  change (∑ u∈N,((cutNbrs G u).card-1))≤1
  rw [hEq]
  exact hPE.trans hPC

theorem regular_triangle_cap (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (k : ℕ)
    (hCommon : ∀ a∈f.side j,G.Adj v a → ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤k) :
    triangleCount G v ≤ (adjacentPairFamily G (cutNbrs G v∩f.side (!j))).card+k+1 := by
  classical
  let H := highVertices G
  let J := highRestrictionGraph G H
  let A := f.side j
  let B := f.side (!j)
  have hAH : A⊆H := fun _ h=>f.side_high h
  have hBH : B⊆H := fun _ h=>f.side_high h
  have hvH := hAH hv
  have hLow := f.regular_low_cost j hv hReg
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hA := f.regular_internal_le_one hv hReg
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT=>by
      change T∈triangleFamily (highRestrictionGraph G H) v at hT
      rw [f.side_union j]
      exact (erase_subset _ _).trans (odd_aonly_triangleFamily_subset G H hT))
    (by rw [odd_aonly_restricted_cut_inter G H A v hvH hAH]; exact hA)
    (fun a ha had=>by
      rw [odd_aonly_restricted_common G H B v a hvH (hAH ha) hBH]
      exact hCommon a ha had.1)
  change triangleCount J v≤(adjacentPairFamily J (cutNbrs J v∩B)).card+k at hGeom
  rw [odd_aonly_restricted_cut_inter G H B v hvH hBH,
    odd_aonly_adjacentPairs_restricted G H _ (fun _ hh=>hBH (mem_inter.mp hh).2)] at hGeom
  change triangleCount G v≤triangleCount J v+_ at hLoss
  exact hLoss.trans (Nat.add_le_add hGeom hLow)

theorem regular_triangle_linked_cap (j : Bool) {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) (k : ℕ)
    (hCommon : ∀ a∈f.side j,G.Adj v a → ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤k) :
    triangleCount G v≤(f.linked (!j) v).card+(f.exceptional (!j)).card.choose 2+k+1 := by
  classical
  let S := cutNbrs G v∩f.side (!j)
  let K := f.exceptional (!j)
  let R := f.linked (!j) v
  have h := f.regular_triangle_cap j hv hReg k hCommon
  have hCharge : (adjacentPairFamily G S).card≤R.card+K.card.choose 2 := by
    apply adjacentPairFamily_card_le_charge G S K R
    · intro r hr hR
      have hDeg := f.regular_internal_le_one (mem_inter.mp hr).2 hR
      exact (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp hu).1,
        (mem_inter.mp (mem_inter.mp hu).2).2⟩)).trans hDeg
    · intro r hr hR hN
      obtain ⟨u,hu⟩ := hN
      exact mem_filter.mpr ⟨hr,hR,⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,
        (mem_inter.mp (mem_inter.mp hu).2).2⟩⟩⟩
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right hCharge _) _)

include f in
theorem high_cap_outside_exception (E : Finset V) (k : ℕ) (hk : 1≤k)
    (hCap : ∀ v∈highVertices G, v∉E → triangleCount G v≤k) : 30≤k+E.card := by
  classical
  let R := (highVertices G).filter (fun v => triangleCount G v≤k)
  have hR : R.card≤k-1 := odd_canonical_high_cutoff_light_card G f.shape
    (by have hN:=f.n; have hH:=f.h; omega) (by have hH:=f.h; have hT:=f.t; omega) k
  have hSub : highVertices G⊆R∪E := by
    intro v hv
    by_cases he : v∈E
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,hCap v hv he⟩)
  have h2 := (card_le_card hSub).trans (card_union_le _ _)
  have hH:=f.h
  omega



theorem exceptional_card (j : Bool) :
    (f.exceptional j).card≤(if j=f.large then 2 else 0)+2*(f.fragile (!j)).card := by
  have hFirst : (if j=f.large then ({f.hs,f.ht}:Finset V) else ∅).card=(if j=f.large then 2 else 0) := by
    split <;> simp [f.supportNe]
  have hSecond : ((f.fragile (!j)).biUnion (fun w=>cutNbrs G w∩f.side j)).card ≤ 2*(f.fragile (!j)).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _w ∈ f.fragile (!j), (2:ℕ) := by
        apply sum_le_sum
        intro w hw
        have hsub : cutNbrs G w∩f.side j ⊆ cutNbrs G w \ f.side (!j) := by
          intro a ha
          exact mem_sdiff.mpr ⟨(mem_inter.mp ha).1,fun hb =>
            Finset.disjoint_left.mp (f.side_disjoint j) (mem_inter.mp ha).2 hb⟩
        exact (card_le_card hsub).trans_eq (mem_filter.mp hw).2
      _ = _ := by rw [sum_const_nat (m:=2) (fun _ _ =>rfl),Nat.mul_comm]
  have h := card_union_le (if j=f.large then ({f.hs,f.ht}:Finset V) else ∅)
    ((f.fragile (!j)).biUnion (fun w=>cutNbrs G w∩f.side j))
  change (f.exceptional j).card≤_ at h
  omega

theorem fragile_card (j : Bool) : f.allFragile.card=(f.fragile j).card+(f.fragile (!j)).card := by
  have hDis : Disjoint (f.fragile f.large) (f.fragile (!f.large)) :=
    (f.side_disjoint f.large).mono (filter_subset _ _) (filter_subset _ _)
  change (f.fragile f.large ∪ f.fragile (!f.large)).card=_
  rw [card_union_of_disjoint hDis]
  by_cases hj : j=f.large
  · rw [hj]
  · rw [Bool.eq_not_of_ne hj,Bool.not_not,Nat.add_comm]

private theorem aonly_easy_numeric :
    ∀ x y : Fin 3, x.val+y.val≤1 →
      max (OddPairedBranchFrame.pairedRadius (15+3*y.val)+(2*x.val).choose 2+15)
        (OddPairedBranchFrame.pairedRadius (9+6*x.val-3*y.val)+(2+2*y.val).choose 2+16) +
        (2+2*y.val+2*x.val) < 30 := by
  decide +kernel

theorem high_common_le_other_side_size (j : Bool) (v a : V) :
    ((cutNbrs G v∩cutNbrs G a)∩f.side (!j)).card≤(f.side (!j)).card :=
  card_le_card inter_subset_right

/-- The A-only case is impossible when at most one effective fragile is present
given that any small-side fragile has an ordinary triangle count. -/
theorem at_most_one_impossible_of_small_ordinary
    (hFew : f.allFragile.card≤1)
    (hOrd : ∀ w∈f.fragile (!f.large), triangleCount G w=2 ∨ triangleCount G w=3) : False := by
  classical
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let nA := 15+3*y
  let nB := 9+6*x-3*y
  let E := f.exceptional f.large ∪ f.exceptional (!f.large)
  let capA := OddPairedBranchFrame.pairedRadius nA+(2*x).choose 2+15
  let capB := OddPairedBranchFrame.pairedRadius nB+(2+2*y).choose 2+16
  let k := max capA capB
  have hFB := hFew
  rw [f.fragile_card f.large] at hFB
  change x+y≤1 at hFB
  have hNe : (!f.large)≠f.large := by cases f.large <;> decide
  have hEA := f.exceptional_card f.large
  rw [if_pos rfl] at hEA
  have hEB := f.exceptional_card (!f.large)
  rw [if_neg hNe,Bool.not_not,zero_add] at hEB
  change (f.exceptional f.large).card≤2+2*y at hEA
  change (f.exceptional (!f.large)).card≤2*x at hEB
  have hE : E.card≤2+2*y+2*x := (card_union_le _ _).trans (by omega)
  have hSmallSub : f.fragile (!f.large)⊆f.allFragile := subset_union_right
  have hBRadius (v : V) (hv : v∈f.side f.large) :
      (f.linked (!f.large) v).card≤OddPairedBranchFrame.pairedRadius nA := by
    apply f.linked_cap_counting (f.fragile (!f.large)) hSmallSub hOrd f.large hv nA (OddPairedBranchFrame.pairedRadius nA)
    · intro r hr
      exact OddPairedBranchFrame.pairedRadius_valid ⟨nA,by dsimp [nA]; omega⟩ r hr
    · change 9+3*(f.exceptional f.large).card≤nA+3*y
      dsimp [nA]
      omega
  have hARadius (v : V) (hv : v∈f.side (!f.large)) :
      (f.linked f.large v).card≤OddPairedBranchFrame.pairedRadius nB := by
    have h := f.linked_cap_counting (f.fragile (!f.large)) hSmallSub hOrd (!f.large) hv nB (OddPairedBranchFrame.pairedRadius nB)
      (fun r hr => OddPairedBranchFrame.pairedRadius_valid ⟨nB,by dsimp [nB]; omega⟩ r hr) (by
        change 9+3*(f.exceptional (!f.large)).card≤nB+3*y
        dsimp [nB]
        omega)
    simpa only [Bool.not_not] using h
  have hR1 (v : V) (hv : v∈f.side f.large) (hReg : v∉f.exceptional f.large) :
      triangleCount G v≤capA := by
    have h := f.regular_triangle_linked_cap f.large hv hReg 14 (fun a _ _=>by
      rw [←f.sideB_card]; exact f.high_common_le_other_side_size f.large v a)
    have hR := hBRadius v hv
    have hCE := Nat.choose_le_choose 2 hEB
    dsimp [capA]
    omega
  have hR2 (v : V) (hv : v∈f.side (!f.large)) (hReg : v∉f.exceptional (!f.large)) :
      triangleCount G v≤capB := by
    have h := f.regular_triangle_linked_cap (!f.large) hv hReg 15 (fun a _ _=>by
      have hC := f.high_common_le_other_side_size (!f.large) v a
      rw [Bool.not_not] at hC ⊢
      exact hC.trans_eq f.sizeA)
    rw [Bool.not_not] at h
    have hR := hARadius v hv
    have hCE := Nat.choose_le_choose 2 hEA
    dsimp [capB]
    omega
  have hk : 1≤k := (show 1≤capA by dsimp [capA]; omega).trans (le_max_left _ _)
  have hPacking := f.high_cap_outside_exception E k hk (by
    intro v hv hNot
    rw [←f.side_union f.large] at hv
    rcases mem_union.mp hv with h|h
    · exact (hR1 v h (fun he=>hNot (mem_union_left _ he))).trans (le_max_left _ _)
    · exact (hR2 v h (fun he=>hNot (mem_union_right _ he))).trans (le_max_right _ _))
  have hNum := aonly_easy_numeric ⟨x,by omega⟩ ⟨y,by omega⟩ hFB
  change k+(2+2*y+2*x)<30 at hNum
  exact (Nat.not_lt_of_ge (hPacking.trans (Nat.add_le_add_left hE k))) hNum

theorem ordinary_triangleCount {w : V} (hw : w∈f.allFragile)
    (hNotFour : (cutNbrs G w).card≠4) :
    triangleCount G w=2 ∨ triangleCount G w=3 := by
  have hwData : ∃ j, w∈f.fragile j := by
    rcases mem_union.mp hw with h|h
    · exact ⟨f.large,h⟩
    · exact ⟨!f.large,h⟩
  obtain ⟨j,hj⟩ := hwData
  have hHigh := f.side_high (mem_filter.mp hj).1
  have hDlo := mem_highVertices.mp hHigh
  have hDhi := odd_fragile_degree_at_most_four G f.color f.maximum j hj
  have hD : (cutNbrs G w).card=3 := by omega
  have hThi := triangleCount_le_choose_cutNbrs G w
  rw [hD] at hThi
  have hN := f.n
  have hH := f.h
  have hT := f.t
  obtain ⟨_,hTlo,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  specialize hTlo w hHigh
  change triangleCount G w ≤ 3 at hThi
  omega

/-- Canonical A-only support frame: at least two effective fragile vertices are
required. This does not rule out the remaining higher-fragility cases. -/
theorem at_most_one_impossible (hFew : f.allFragile.card≤1) : False := by
  apply f.at_most_one_impossible_of_small_ordinary hFew
  intro w hw
  have hAs : (highSide G f.color f.large).card+1=((countSet G).card+1)/2 := by
    rw [f.sizeA,f.t]
  have hDeg := odd_small_fragile_degree_three G f.color f.maximum f.large hAs f.fail hw
  exact f.ordinary_triangleCount (mem_union_right _ hw) (by omega)

#print axioms baseline_omit
#print axioms regular_internal_le_one
#print axioms linked_double_budget
#print axioms regular_triangle_linked_cap
#print axioms at_most_one_impossible

end OddAOnlyFrame
end Wowii384b.Kernel
