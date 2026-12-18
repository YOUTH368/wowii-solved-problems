namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem oddAOnly_incidence_swap (G : SimpleGraph V) (R S : Finset V) :
    (∑ a∈R,(cutNbrs G a∩S).card) = ∑ b∈S,(cutNbrs G b∩R).card := by
  classical
  have h (a : V) (T : Finset V) : (cutNbrs G a∩T).card=∑ b∈T, if G.Adj a b then 1 else 0 := by
    have he : cutNbrs G a∩T=T.filter (G.Adj a) := by ext b; simp [mem_cutNbrs, and_comm]
    rw [he,card_filter]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl (fun b _=>sum_congr rfl (fun a _=>?_))
  simp only [G.adj_comm (u:=a) (v:=b)]

namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem terminal_incidence_lower (hx0 : (f.fragile f.large).card=0)
    (hSix : (f.exceptional f.large).card=6) :
    24≤∑ a∈f.side f.large\f.exceptional f.large,(cutNbrs G a∩f.side (!f.large)).card := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let K := f.exceptional f.large
  let Q := A\K
  let H := highVertices G
  let S := (univ:Finset V)\H
  have hQC : Q.card=9 := by
    change (A\K).card=9
    have hA : (f.side f.large).card=15 := f.sizeA
    rw [card_sdiff_of_subset (f.exceptional_sub f.large),hA,hSix]
  have hN := f.n
  have hH := f.h
  have hT := f.t
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hCard,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G = ({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq,f.lp.symm,f.lq.symm]; omega)
  have hP : (cutNbrs G f.p∩Q).card=0 := by
    apply card_eq_zero.mpr
    ext a
    simp only [mem_inter,notMem_empty,iff_false]
    intro he
    obtain ⟨ha,hn⟩ := mem_sdiff.mp he.2
    exact f.no_p_neighbor_of_regular ha hn (mem_cutNbrs.mp he.1).symm
  have hQ (j a b : V) (hn : cutNbrs G j={a,b}) (hb : b∈B) : (cutNbrs G j∩Q).card≤1 := by
    have hSub : cutNbrs G j∩Q⊆{a} := by
      intro u hu
      obtain ⟨hu1,hu2⟩ := mem_inter.mp hu
      rw [hn,mem_insert,mem_singleton] at hu1
      exact mem_singleton.mpr (hu1.resolve_right (fun e=>Finset.disjoint_left.mp
        (f.side_disjoint f.large) (mem_sdiff.mp hu2).1 (e.symm ▸ hb)))
    simpa only [card_singleton] using card_le_card hSub
  have hL : (∑ j∈S,(cutNbrs G j∩Q).card)≤3 := by
    have hSub : S.erase f.p⊆{f.q,f.l,z} := by
      intro u hu
      obtain ⟨huNe,huS⟩ := mem_erase.mp hu
      rcases hCover u with h|h|h
      · exact ((mem_sdiff.mp huS).2 h).elim
      · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
        exact (h.resolve_left huNe).elim (fun e=>e.symm ▸ mem_insert_self _ _)
          (fun e=>e.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
      · exact h.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hCap (u : V) (hu : u∈S.erase f.p) : (cutNbrs G u∩Q).card≤1 := by
      have he := hSub hu
      rw [mem_insert,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact hQ _ _ _ f.nbrQ f.splitB
      · exact hQ _ _ _ f.nbrL f.splitB'
      · exact (card_le_card (inter_subset_left : cutNbrs G u∩Q⊆cutNbrs G u)).trans_eq (by rw [hZ,card_singleton])
    have hCard : (S.erase f.p).card≤3 := (card_le_card hSub).trans
      ((card_insert_le _ _).trans (by have hp := card_insert_le f.l ({z}:Finset V); rw [card_singleton] at hp; omega))
    have hs := sum_le_sum (s:=S.erase f.p) (fun u hu=>hCap u hu)
    rw [sum_const_nat (m:=1) (fun _ _=>rfl),mul_one] at hs
    by_cases hp : f.p∈S
    · have hE := sum_erase_add (s:=S) (f:=fun j=>(cutNbrs G j∩Q).card) hp
      omega
    · rw [erase_eq_of_notMem hp] at hs hCard
      exact hs.trans hCard
  have hLowS := (oddAOnly_incidence_swap G S Q).symm.trans_le hL
  have hRow (a : V) (ha : a∈Q) : 3≤(cutNbrs G a\A).card := by
    have haA := (mem_sdiff.mp ha).1
    have haB : a∈f.baseline f.large := f.baseline_high_mem haA
    obtain ⟨u,v,hu,hv,hne,huN,hvN⟩ := f.baseline_omit f.large a haB
    have he : f.baseline f.large=A := by simp [baseline,A]
    rw [he] at hu hv
    have hTwo : 1<(cutNbrs G a\A).card := one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr huN,hu⟩,
      v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvN,hv⟩,hne⟩
    by_contra hh
    have hf : a∈f.fragile f.large := mem_filter.mpr ⟨haA,by change (cutNbrs G a\A).card=2; omega⟩
    rw [card_eq_zero.mp hx0] at hf
    exact notMem_empty _ hf
  have hDecomp (a : V) : (cutNbrs G a\A).card=(cutNbrs G a∩B).card+(cutNbrs G a∩S).card := by
    have hD : Disjoint (cutNbrs G a∩B) (cutNbrs G a∩S) := by
      apply Finset.disjoint_left.mpr
      intro u hb hs
      exact (mem_sdiff.mp (mem_inter.mp hs).2).2 (f.side_high (mem_inter.mp hb).2)
    have he : cutNbrs G a\A=(cutNbrs G a∩B)∪(cutNbrs G a∩S) := by
      ext u
      have hEq : A∪B=H := f.side_union f.large
      have hSep : u∈A → u∈B → False := fun h1 h2=>Finset.disjoint_left.mp (f.side_disjoint f.large) h1 h2
      rw [mem_sdiff,mem_union,mem_inter,mem_inter]
      have hE : u∈S ↔ u∉H := by simp [S]
      rw [hE,←hEq,mem_union]
      tauto
    rw [he,card_union_of_disjoint hD]
  have hSum := sum_le_sum (s:=Q) (fun a ha=>hRow a ha)
  simp only [hDecomp,sum_add_distrib,sum_const_nat (m:=3) (fun _ _=>rfl),hQC] at hSum
  change 24≤∑ a∈Q,(cutNbrs G a∩B).card
  omega

end OddAOnlyFrame
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem six_small_fragile_A_only_impossible (hx0 : (f.fragile f.large).card=0)
    (hy2 : (f.fragile (!f.large)).card=2) (hEA6 : (f.exceptional f.large).card=6) : False := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let K := f.exceptional f.large
  let FB := f.fragile (!f.large)
  let Q := A\K
  let I := Q.filter (fun v=>(cutNbrs G v∩A).card=0)
  let L := Q.filter (fun v=>(cutNbrs G v∩A).Nonempty)
  let k := (adjacentPairFamily G K).card
  have hK : K.card=6 := hEA6
  have hB : B.card=14 := f.sideB_card
  have hA : A.card=15 := f.sizeA
  have hQC : Q.card=9 := by
    change (A\K).card=9
    rw [card_sdiff_of_subset (f.exceptional_sub f.large),hA,hK]
  have hFB : FB.card=2 := hy2
  have hFBSub : FB⊆B := filter_subset _ _
  have hEB : f.exceptional (!f.large)=∅ := by
    have h := f.exceptional_card (!f.large)
    have hNe : (!f.large)≠f.large := by cases f.large <;> decide
    rw [if_neg hNe,Bool.not_not,hx0] at h
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hEBc : (f.exceptional (!f.large)).card=0 := by rw [hEB,card_empty]
  obtain ⟨r,s,hrs,hF⟩ := card_eq_two.mp hy2
  obtain ⟨hGC,hSub,hGD,hRet⟩ := f.terminal_groups_layout hrs hF hEA6
  have hGDis : Disjoint (cutNbrs G r∩A) (cutNbrs G s∩A) := hGD 1 2 (by decide)
  obtain ⟨hCDis,hCC,hCLight⟩ := f.terminal_rows_small hEB hy2
  have hAll : f.allFragile.card=2 := by rw [f.fragile_card f.large,hx0,hy2,zero_add]
  have hOrd (w : V) (hw : w∈f.allFragile) : triangleCount G w=2 ∨ triangleCount G w=3 := by
    rcases mem_union.mp hw with hw|hw
    · rw [card_eq_zero.mp hx0] at hw
      exact (notMem_empty _ hw).elim
    · exact (f.terminal_small_fragile_spec hw).2.2
  have hBc (v : V) (hv : v∈B) : (f.linked f.large v).card≤2 := by
    have hNum : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+3 → r.val≤2 := by decide +kernel
    simpa only [Bool.not_not] using
      f.linked_cap hOrd (!f.large) hv 3 2 hNum (by rw [hEBc,hAll])
  have hAc (v : V) (hv : v∈A) : (f.linked (!f.large) v).card≤5 := by
    have hNum : ∀ r : Fin 16, 2*r.val.choose 2≤2*(r.val/2)+21 → r.val≤5 := by decide +kernel
    exact f.linked_cap hOrd f.large hv 21 5 hNum (by rw [hEA6,hAll])
  have hIL : Disjoint I L := by
    apply Finset.disjoint_left.mpr
    intro v hi hl
    exact (card_pos.mpr (mem_filter.mp hl).2).ne' (mem_filter.mp hi).2
  have hQL : I∪L=Q := by
    ext v
    simp only [I,L,mem_union,mem_filter,←card_pos]
    by_cases he : (cutNbrs G v∩A).card=0
    · simp [he]
    · have hp : 0<(cutNbrs G v∩A).card := Nat.pos_of_ne_zero he
      simp [hp]
      tauto
  have hILc : I.card+L.card=9 := by rw [←card_union_of_disjoint hIL,hQL,hQC]
  have hLight (D : Finset V) (hD : D⊆f.terminalRows) : I.card+2+D.card≤5 := by
    have hSideD : D⊆B := hD.trans (filter_subset _ _)
    have hID : Disjoint I (FB∪D) := (f.side_disjoint f.large).mono
      ((filter_subset _ _).trans sdiff_subset) (union_subset hFBSub hSideD)
    have hCD : Disjoint FB D := hCDis.symm.mono_right hD
    have hLightSub : I∪(FB∪D)⊆(highVertices G).filter (fun v=>triangleCount G v≤6) := by
      intro v hv
      rcases mem_union.mp hv with hv|hv
      · obtain ⟨ha,he⟩ := mem_sdiff.mp (mem_filter.mp hv).1
        exact mem_filter.mpr ⟨f.side_high ha,f.terminal_isolate_light hrs hF hEB hGDis ha he (mem_filter.mp hv).2⟩
      · rcases mem_union.mp hv with hv|hv
        · have ht := (f.terminal_small_fragile_spec hv).2.2
          exact mem_filter.mpr ⟨f.side_high (hFBSub hv),by omega⟩
        · exact mem_filter.mpr ⟨f.side_high (hSideD hv),hCLight v (hD hv)⟩
    have hC := (card_le_card hLightSub).trans (odd_canonical_high_cutoff_light_card G f.shape
      (by have hn:=f.n; have hh:=f.h; omega) (by have ht:=f.t; have hh:=f.h; omega) 6)
    rw [card_union_of_disjoint hID,card_union_of_disjoint hCD,hFB] at hC
    omega
  have hLinked (v : V) : L∩cutNbrs G v=f.linked f.large v := by
    ext w
    simp only [L,Q,A,K,linked,mem_inter,mem_filter,mem_sdiff]
    tauto
  have hCommon (v : V) (hv : v∈B) (a : V) :
      ((cutNbrs G v∩cutNbrs G a)∩A).card+(L\cutNbrs G v).card≤15 := by
    have hDis : Disjoint ((cutNbrs G v∩cutNbrs G a)∩A) (L\cutNbrs G v) :=
      Finset.disjoint_left.mpr (fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp (mem_inter.mp h1).1).1)
    have hSub' : ((cutNbrs G v∩cutNbrs G a)∩A)∪(L\cutNbrs G v)⊆A := by
      intro w hw
      rcases mem_union.mp hw with h|h
      · exact (mem_inter.mp h).2
      · exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
    have h := card_le_card hSub'
    rw [card_union_of_disjoint hDis] at h
    exact h.trans_eq hA
  have hMiss (v : V) : (L\cutNbrs G v).card+(f.linked f.large v).card=L.card := by
    rw [←hLinked]
    exact card_sdiff_add_card_inter _ _
  have hHigh (m n : ℕ) (hm : m≤L.card)
      (hCharge : ∀ v∈B,(adjacentPairFamily G (cutNbrs G v∩A)).card≤k+n) :
      24≤ k+n+(17-m)+1 := by
    by_contra hh
    have hCap := f.high_cap_outside_exception K 23 (by decide) (by
      intro v hv hReg
      rw [←f.side_union f.large] at hv
      rcases mem_union.mp hv with hv|hv
      · have h := f.regular_triangle_linked_cap f.large hv hReg 14
          (fun a _ _=>by rw [←f.sideB_card]; exact f.high_common_le_other_side_size f.large v a)
        have hn := hAc v hv
        rw [hEBc] at h
        simp only [Nat.choose_zero_succ,add_zero] at h
        omega
      · have hc := f.regular_triangle_cap (!f.large) hv (by rw [hEB]; exact notMem_empty _) (17-m)
          (fun a _ _=>by
            have ha := hCommon v hv a
            have hb := hMiss v
            have hc := hBc v hv
            rw [Bool.not_not]
            change ((cutNbrs G v∩cutNbrs G a)∩A).card≤17-m
            omega)
        rw [Bool.not_not] at hc
        have he := hCharge v hv
        change triangleCount G v≤(adjacentPairFamily G (cutNbrs G v∩A)).card+(17-m)+1 at hc
        omega)
    omega
  have hInitial := hLight ∅ (empty_subset _)
  rw [card_empty] at hInitial
  have hL6 : 6≤L.card := by omega
  have hk10 : 10≤k := by
    have h := hHigh 6 2 hL6 (fun v hv=>f.terminal_linked_edge_charge (hBc v hv))
    omega
  have hMissing := oddAOnly_missing_add_edges G K hK
  change (oddAOnlyMissing G K).card+k=15 at hMissing
  let Ready := fun i : Fin 3 => ∀ v∈f.terminalGroup r s i,
    ∃ w∈K\f.terminalGroup r s i,G.Adj v w
  let J := (univ:Finset (Fin 3)).filter Ready
  have hJ : 2≤J.card := by
    have hBad : ((univ:Finset (Fin 3))\J).card≤1 := by
      by_contra hn
      obtain ⟨u,hu,w,hw,hne⟩ := one_lt_card.mp (by omega : 1<((univ:Finset (Fin 3))\J).card)
      have hNu : ¬Ready u := fun hh=>(mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
      have hNw : ¬Ready w := fun hh=>(mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
      have h := oddAOnly_two_distinct_pair_groups_not_both_unready G K (f.terminalGroup r s u)
        (f.terminalGroup r s w) hK (hGC u) (hGC w) (hSub u) (hSub w) (hGD u w hne) (by omega)
      exact h.elim hNu hNw
    have hc := card_sdiff_add_card_eq_card (show J⊆univ from subset_univ _)
    have h3 : (univ:Finset (Fin 3)).card=3 := by decide
    omega
  obtain ⟨D,hD,hDC,hDR⟩ := f.terminal_reserved_blockers hF hGC hSub hGD hRet J
    (fun _ hi=>(mem_filter.mp hi).2)
  have hD2 : 2≤D.card := by omega
  have hAfter := hLight D hD
  have hL8 : 8≤L.card := by omega
  have hk13 : 13≤k := by
    have h := hHigh 8 1 hL8 (fun v hv=>f.terminal_linked_clique_edge_charge (hBc v hv)
      (f.terminal_linked_clique hD hD2 hCC hDR hv))
    omega
  obtain ⟨D3,hD3,hD3C,hD3R⟩ := f.terminal_reserved_blockers hF hGC hSub hGD hRet univ
    (fun i _=>oddAOnly_pair_ready_of_few_missing G K (f.terminalGroup r s i)
      hK (hGC i) (hSub i) (by omega))
  have h3 : D3.card=3 := hD3C.trans (by decide)
  have hI := hLight D3 hD3
  have hIQ : I=∅ := card_eq_zero.mp (by omega)
  have hLQ : L=Q := by rw [hIQ,empty_union] at hQL; exact hQL
  have hDL : D3⊆B := hD3.trans (filter_subset _ _)
  have hDF : Disjoint D3 FB := hCDis.mono_left hD3
  let F := D3∪FB
  have hFS : F⊆B := union_subset hDL hFBSub
  have hRest : (B\F).card=9 := by
    rw [card_sdiff_of_subset hFS,hB,show F.card=5 by rw [card_union_of_disjoint hDF,h3,hFB]]
  let d := fun v => (cutNbrs G v∩Q).card
  have hFZ (v : V) (hv : v∈FB) : d v=0 := by
    apply card_eq_zero.mpr
    ext w
    simp only [mem_inter,notMem_empty,iff_false]
    intro hw
    obtain ⟨ha,he⟩ := mem_sdiff.mp hw.2
    exact f.no_opposite_fragile_neighbor ha he hv (mem_cutNbrs.mp hw.1)
  have hBoundD : (∑ v∈D3,d v)≤3 := by
    have he := sum_le_sum (s:=D3) (fun v hv=>f.terminal_reserved_regular_neighbor_cap (hD3 hv) (hD3R v hv))
    change (∑ v∈D3,d v)≤∑ _v∈D3,1 at he
    simpa only [Finset.sum_const_nat (m:=1) (fun _ _=>rfl),mul_one,h3] using he
  have hBoundRest : (∑ v∈B\F,d v)≤18 := by
    have hd (v : V) (hv : v∈B\F) : d v≤2 := by
      have hEq := hLinked v
      rw [hLQ,inter_comm] at hEq
      change (cutNbrs G v∩Q).card≤2
      rw [hEq]
      exact hBc v (mem_sdiff.mp hv).1
    have he := sum_le_sum (s:=B\F) (fun v hv=>hd v hv)
    simpa only [Finset.sum_const_nat (m:=2) (fun _ _=>rfl),hRest] using he
  have hZero : (∑ v∈FB,d v)=0 := sum_eq_zero (fun v hv=>hFZ v hv)
  have hAdd := sum_sdiff (f:=d) hFS
  change (∑ v∈B\F,d v)+(∑ v∈D3∪FB,d v)=_ at hAdd
  rw [sum_union hDF,hZero] at hAdd
  have hCross := oddAOnly_incidence_swap G Q B
  have hLower := f.terminal_incidence_lower hx0 hEA6
  change 24≤∑ a∈Q,(cutNbrs G a∩B).card at hLower
  rw [hCross] at hLower
  change 24≤∑ v∈B,d v at hLower
  omega

#print axioms six_small_fragile_A_only_impossible
end OddAOnlyFrame
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_order33_t31_h29_Aonly_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hN : Fintype.card V=33) (hH : (highVertices G).card=29)
    (hCount : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (x y l : Fin 3→V) (hl : Function.Injective l) (hLow : ∀ i,l i∈lowTwo G)
    (hx : ∀ i,x i∈highSide G c q) (hy : ∀ i,y i∈highVertices G)
    (hxy : ∀ i,G.Adj (x i) (y i)) (hL : ∀ i,cutNbrs G (l i)={x i,y i})
    (hSplit : let T := univ.filter (fun i=>y i∈highSide G c (!q))
              Set.InjOn x ↑T ∧ T.card=2 ∧ (T.image y).card=2) : False := by
  obtain ⟨f⟩ := odd_Aonly_frame_of_two_split_indices G hc hShape hN hH hCount hF c hMax q hA x y l hl hLow hx hy hxy hL hSplit
  obtain ⟨hx0,hy2,hEA6⟩ := f.reduces_to_six_exception_terminal
  exact f.six_small_fragile_A_only_impossible hx0 hy2 hEA6

#print axioms odd_order33_t31_h29_Aonly_impossible
end Wowii384b.Kernel
