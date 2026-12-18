import OddAOnlyOrdinaryCases

namespace Wowii384b.Kernel.OddAOnlyFrame
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem degree_four_in_mark_pair {v : V} (hv : v∈f.allFragile)
    (hDegree : (cutNbrs G v).card=4) : v=f.hs ∨ v=f.ht := by
  have hAs : (highSide G f.color f.large).card+1=((countSet G).card+1)/2 := by
    rw [f.sizeA,f.t]
  have hBs : (highSide G f.color (!f.large)).card+2=((countSet G).card+1)/2 := by
    rw [show (highSide G f.color (!f.large)).card=14 from f.sideB_card,f.t]
  rcases mem_union.mp hv with h|h
  · have hTie := (odd_degree_four_fragile_avoids_pendant_and_split_lows G f.color f.maximum f.large h hDegree).1
    exact odd_Aonly_low_restricts_large_tie G f.color f.maximum f.large hBs f.fail
      (mem_filter.mp h).1 f.lowP f.supportA f.supportA' f.supportNe f.nbrP hTie
  · have h3 := odd_small_fragile_degree_three G f.color f.maximum f.large hAs f.fail h
    omega

theorem mark_degree_four_triangle_le_four {v : V} (hFrag : v∈f.fragile f.large)
    (hDegree : (cutNbrs G v).card=4) : triangleCount G v≤4 := by
  classical
  have hvA := (mem_filter.mp hFrag).1
  have hvHigh := f.side_high hvA
  have hvP := f.degree_four_in_mark_pair (mem_union_left _ hFrag) hDegree
  have hvp : G.Adj v f.p := by
    apply SimpleGraph.Adj.symm
    apply mem_cutNbrs.mp
    rw [f.nbrP,mem_insert,mem_singleton]
    exact hvP
  have hnP := f.p_not_side f.large
  have H := odd_degree_four_fragile_avoids_pendant_and_split_lows G f.color f.maximum f.large hFrag hDegree
  have hN := f.n
  have hH := f.h
  have hT := f.t
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hCard,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G = ({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq,f.lp.symm,f.lq.symm]; omega)
  have hNotQ : ¬ G.Adj v f.q := H.2.2 f.q f.lowQ f.x f.y f.nbrQ (by
    have ha := (highSide_mem.mp f.splitA).2
    have hb := (highSide_mem.mp f.splitB).2
    rw [ha,hb]
    cases f.large <;> decide)
  have hNotL : ¬ G.Adj v f.l := H.2.2 f.l f.lowL f.x' f.y' f.nbrL (by
    have ha := (highSide_mem.mp f.splitA').2
    have hb := (highSide_mem.mp f.splitB').2
    rw [ha,hb]
    cases f.large <;> decide)
  have hOnly : cutNbrs G v \ highVertices G = {f.p} := by
    ext a
    constructor
    · intro ha
      obtain ⟨had,haH⟩ := mem_sdiff.mp ha
      rcases hCover a with h|h|he
      · exact (haH h).elim
      · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact mem_singleton_self _
        · exact (hNotQ (mem_cutNbrs.mp had)).elim
        · exact (hNotL (mem_cutNbrs.mp had)).elim
      · rw [he] at had
        have h := had
        have hh := mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm
        rw [hZ,mem_singleton] at hh
        exact (H.2.1 ⟨z,hh ▸ hZ⟩).elim
    · intro ha
      have he := mem_singleton.mp ha
      subst a
      refine mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvp,?_⟩
      intro h
      have h1 := mem_lowTwo.mp f.lowP
      have h2 := mem_highVertices.mp h
      omega
  have hLoss := triangleCount_le_restricted_add G (highVertices G) v hvHigh
  rw [hOnly,sum_singleton,mem_lowTwo.mp f.lowP] at hLoss
  have hD : (cutNbrs (highRestrictionGraph G (highVertices G)) v).card≤3 := by
    have hsub : cutNbrs (highRestrictionGraph G (highVertices G)) v ⊆
        (cutNbrs G v).erase f.p := by
      intro a ha
      have hh : G.Adj v a ∧ v∈highVertices G ∧ a∈highVertices G := mem_cutNbrs.mp ha
      have hpH : f.p∉highVertices G := by
        intro h
        have h1 := mem_lowTwo.mp f.lowP
        have h2 := mem_highVertices.mp h
        omega
      exact mem_erase.mpr ⟨fun e => hpH (e ▸ hh.2.2),mem_cutNbrs.mpr hh.1⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_cutNbrs.mpr hvp),hDegree] at hc
    exact hc
  have hTri := (triangleCount_le_choose_cutNbrs _ v).trans (Nat.choose_le_choose 2 hD)
  change triangleCount (highRestrictionGraph G (highVertices G)) v≤3 at hTri
  omega

theorem marked_fragile_large_cross_le_one {v : V} (hv : v∈f.fragile f.large)
    (hMark : v=f.hs ∨ v=f.ht) :
    (cutNbrs G v∩f.side (!f.large)).card≤1 := by
  have hvp : G.Adj v f.p := by
    apply SimpleGraph.Adj.symm
    apply mem_cutNbrs.mp
    rw [f.nbrP,mem_insert,mem_singleton]
    exact hMark
  have hd := f.side_disjoint f.large
  have hSub : insert f.p (cutNbrs G v∩f.side (!f.large)) ⊆ cutNbrs G v \ f.side f.large := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvp,f.p_not_side _⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1,fun he =>
        Finset.disjoint_left.mp hd he (mem_inter.mp hw).2⟩
  have H := card_le_card hSub
  have hD := (mem_filter.mp hv).2
  change ((cutNbrs G v)\f.side f.large).card=2 at hD
  rw [card_insert_of_notMem (fun h => f.p_not_side _ (mem_inter.mp h).2),hD] at H
  omega

theorem two_mark_fragile_exception_bound (hs : f.hs∈f.fragile f.large)
    (ht : f.ht∈f.fragile f.large) :
    (f.exceptional (!f.large)).card≤2*(f.fragile f.large).card-2 := by
  classical
  let F := f.fragile f.large
  let P : Finset V := {f.hs,f.ht}
  let g (v : V) := (cutNbrs G v∩f.side (!f.large)).card
  have hP : P⊆F := insert_subset hs (singleton_subset_iff.mpr ht)
  have hPC : P.card=2 := by simp [P,f.supportNe]
  have hF : F=(F\P)∪P := by
    ext v
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => by by_cases hP' : v∈P <;> simp [h,hP'],
      fun h => h.elim And.left (fun hw=>hP hw)⟩
  have hSum : (∑ v∈F,g v) ≤ 2*(F.card-2)+2 := by
    conv_lhs => rw [hF]
    rw [sum_union sdiff_disjoint]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _v ∈ F\P, (2:ℕ) := by
          apply sum_le_sum
          intro v hv
          have h2 := (mem_filter.mp (mem_sdiff.mp hv).1).2
          have hSub : cutNbrs G v∩f.side (!f.large)⊆cutNbrs G v\f.side f.large :=
            fun a ha => mem_sdiff.mpr ⟨(mem_inter.mp ha).1,fun he =>
              Finset.disjoint_left.mp (f.side_disjoint f.large) he (mem_inter.mp ha).2⟩
          exact (card_le_card hSub).trans_eq h2
        _ = _ := by rw [sum_const_nat (m:=2) (fun _ _=>rfl),card_sdiff_of_subset hP,hPC,Nat.mul_comm]
    · calc
        _ ≤ ∑ _v∈P,(1:ℕ) := by
          apply sum_le_sum
          intro v hv
          apply f.marked_fragile_large_cross_le_one (hP hv)
          simpa only [P,mem_insert,mem_singleton] using hv
        _ = _ := by rw [sum_const_nat (m:=1) (fun _ _=>rfl),hPC,mul_one]
  have hNe : (!f.large)≠f.large := by cases f.large <;> decide
  have hE : (f.exceptional (!f.large)).card≤∑ v∈F,g v := by
    rw [exceptional,if_neg hNe,empty_union,Bool.not_not]
    exact card_biUnion_le
  have hFcard := card_le_card hP
  rw [hPC] at hFcard
  change (f.exceptional (!f.large)).card≤2*F.card-2
  omega

private theorem aonly_tied_radius_A :
    ∀ y : Fin 2, ∀ r : Fin 16,
      2*r.val.choose 2≤2*(r.val/2)+(15+6*y.val) → r.val≤y.val+4 := by
  decide +kernel

private theorem aonly_tied_radius_B :
    ∀ x : Fin 4, 2≤x.val → ∀ r : Fin 16,
      2*r.val.choose 2≤2*(r.val/2)+(9+3*(2*x.val-2)) → r.val≤x.val+2 := by
  decide +kernel

private theorem aonly_tied_triangle_caps :
    ∀ x : Fin 4, ∀ y : Fin 2, 2≤x.val → x.val+y.val≤3 →
      (y.val+4)+(2*x.val-2).choose 2+(14-y.val)+1≤25 ∧
      (x.val+2)+(2+2*y.val).choose 2+(15-x.val)+1≤25 := by
  decide +kernel

/-- In an A-only frame the two marked support vertices cannot both be
degree-four effective fragiles. Includes a possible additional ordinary fragile. -/
theorem two_degree_four_marks_impossible (hs : f.hs∈f.fragile f.large)
    (ht : f.ht∈f.fragile f.large) (hsd : (cutNbrs G f.hs).card=4)
    (htd : (cutNbrs G f.ht).card=4) : False := by
  classical
  let x := (f.fragile f.large).card
  let y := (f.fragile (!f.large)).card
  let A := f.side f.large
  let B := f.side (!f.large)
  let EA := f.exceptional f.large
  let EB := f.exceptional (!f.large)
  let E := EA∪EB
  have hMarks : ({f.hs,f.ht} : Finset V)⊆f.fragile f.large :=
    insert_subset hs (singleton_subset_iff.mpr ht)
  have hX : 2≤x := by
    have h := card_le_card hMarks
    simpa [f.supportNe] using h
  have hAs : (highSide G f.color f.large).card+1=((countSet G).card+1)/2 := by
    rw [f.sizeA,f.t]
  have hFragCap (w : V) (hw : w∈f.allFragile) : ∃ j, w∈f.side j ∧ triangleCount G w≤4 := by
    rcases mem_union.mp hw with hwA|hwB
    · refine ⟨f.large,(mem_filter.mp hwA).1,?_⟩
      by_cases hD : (cutNbrs G w).card=4
      · exact f.mark_degree_four_triangle_le_four hwA hD
      · have hh := f.ordinary_triangleCount hw hD
        omega
    · have hD := odd_small_fragile_degree_three G f.color f.maximum f.large hAs f.fail hwB
      have hh := f.ordinary_triangleCount hw (by omega)
      exact ⟨!f.large,(mem_filter.mp hwB).1,by omega⟩
  have hSub : f.allFragile⊆(highVertices G).filter (fun w => triangleCount G w≤4) := by
    intro w hw
    obtain ⟨j,hS,hT⟩ := hFragCap w hw
    exact mem_filter.mpr ⟨f.side_high hS,hT⟩
  have hXY : x+y≤3 := by
    have hN := f.n
    have hH := f.h
    have hT := f.t
    have h := (card_le_card hSub).trans (odd_canonical_high_cutoff_light_card G f.shape
      (by omega) (by omega) 4)
    rw [f.fragile_card f.large] at h
    exact h
  have hY : y≤1 := by omega
  have hEA := f.exceptional_card f.large
  rw [if_pos rfl] at hEA
  change EA.card≤2+2*y at hEA
  have hEB : EB.card≤2*x-2 := f.two_mark_fragile_exception_bound hs ht
  have hE : E.card≤6 := (card_union_le _ _).trans (by omega)
  have hLeft (v : V) (hv : v∈A) : (f.linked (!f.large) v).card≤y+4 := by
    exact f.linked_cap_counting ∅ (empty_subset _) (by simp) f.large hv (15+6*y) (y+4)
      (fun r hr => aonly_tied_radius_A ⟨y,by omega⟩ r hr)
      (by change 9+3*EA.card≤15+6*y+3*(∅ : Finset V).card; rw [card_empty]; omega)
  have hRight (v : V) (hv : v∈B) : (f.linked f.large v).card≤x+2 := by
    have h := f.linked_cap_counting ∅ (empty_subset _) (by simp) (!f.large) hv
      (9+3*(2*x-2)) (x+2)
      (fun r hr => aonly_tied_radius_B ⟨x,by omega⟩ hX r hr)
      (by change 9+3*EB.card≤9+3*(2*x-2)+3*(∅ : Finset V).card; rw [card_empty]; omega)
    simpa only [Bool.not_not] using h
  have hCaps := aonly_tied_triangle_caps ⟨x,by omega⟩ ⟨y,by omega⟩ hX hXY
  have hCap : ∀ v∈highVertices G, v∉E → triangleCount G v≤25 := by
    intro v hv hNot
    rw [← f.side_union f.large] at hv
    rcases mem_union.mp hv with ha|hb
    · have hr : v∉EA := fun h => hNot (mem_union_left _ h)
      have h := f.regular_triangle_linked_cap f.large ha hr (14-y) (fun a _ _ => by
        have hh := f.common_bound_misses_fragile f.large ha hr a
        rw [f.sideB_card] at hh
        exact hh)
      change triangleCount G v≤(f.linked (!f.large) v).card+EB.card.choose 2+(14-y)+1 at h
      have hR := hLeft v ha
      have hE := Nat.choose_le_choose 2 hEB
      have hT : (y+4)+(2*x-2).choose 2+(14-y)+1≤25 := hCaps.1
      omega
    · have hr : v∉EB := fun h => hNot (mem_union_right _ h)
      have h := f.regular_triangle_linked_cap (!f.large) hb hr (15-x) (fun a _ _ => by
        have hh := f.common_bound_misses_fragile (!f.large) hb hr a
        rw [Bool.not_not,show A.card=15 from f.sizeA] at hh
        simpa only [Bool.not_not] using hh)
      rw [Bool.not_not] at h
      change triangleCount G v≤(f.linked f.large v).card+EA.card.choose 2+(15-x)+1 at h
      have hR := hRight v hb
      have hE := Nat.choose_le_choose 2 hEA
      have hT : (x+2)+(2+2*y).choose 2+(15-x)+1≤25 := hCaps.2
      omega
  have hMarkLight : ({f.hs,f.ht}:Finset V)⊆f.lightException f.large := by
    intro v hv
    have hE : v∈f.exceptional f.large := by
      rw [exceptional,if_pos rfl]
      exact mem_union_left _ hv
    refine mem_filter.mpr ⟨hE,?_⟩
    rw [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact (f.mark_degree_four_triangle_le_four hs hsd).trans (by decide)
    · exact (f.mark_degree_four_triangle_le_four ht htd).trans (by decide)
  have hLight : 2≤(f.lightException f.large).card := by
    have h := card_le_card hMarkLight
    simpa [f.supportNe] using h
  have hP := f.lightException_total_bound (k:=25) (by decide) hCap f.large
  change 30+(f.lightException f.large).card≤25+E.card at hP
  omega

#print axioms degree_four_in_mark_pair
#print axioms mark_degree_four_triangle_le_four
#print axioms two_degree_four_marks_impossible

end Wowii384b.Kernel.OddAOnlyFrame
