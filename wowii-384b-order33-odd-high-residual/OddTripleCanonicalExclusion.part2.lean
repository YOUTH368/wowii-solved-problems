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



theorem odd_order33_t31_h29_split_neighborhood_cover
    (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=31) (hh : (highVertices G).card=29)
    (c : V → Bool) (q : Bool) (x y l : Fin 3 → V)
    (hx : Function.Injective x) (hy : Function.Injective y) (hl : Function.Injective l)
    (hxSide : ∀ i, x i ∈ highSide G c q) (hySide : ∀ i, y i ∈ highSide G c (!q))
    (hL : ∀ i, cutNbrs G (l i) = {x i,y i}) :
    (∃ z w : V, cutNbrs G z = {w} ∧
      (∀ v, v ∈ highVertices G ∨ (∃ i, v=l i) ∨ v=z)) ∧
    (∀ v ∈ highVertices G, ∑ l ∈ (cutNbrs G v \ highVertices G),
      ((cutNbrs G l).card-1) ≤ 1) := by
  classical
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hCard,hCover⟩ := odd_triple_zero_partition G hShape hZero
  have hDF : (lowTwo G).card=3 := by omega
  have hDis : Disjoint (highSide G c q) (highSide G c (!q)) := highSides_disjoint G c q
  have hXY (i j : Fin 3) : x i ≠ y j := fun he =>
    Finset.disjoint_left.mp hDis (he ▸ hxSide i) (hySide j)
  have hLow (i : Fin 3) : l i∈lowTwo G := by rw [mem_lowTwo,hL i]; simp [hXY i i]
  have hAll : univ.image l = lowTwo G := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hLow i
    · rw [card_image_of_injective _ hl,card_univ,hDF]
      decide
  have hCov (v : V) : v∈highVertices G ∨ (∃ i, v=l i) ∨ v=z := by
    rcases hCover v with h|h|h
    · exact Or.inl h
    · rw [←hAll] at h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact Or.inr (Or.inl ⟨i,rfl⟩)
    · exact Or.inr (Or.inr h)
  refine ⟨⟨z,w,hZ,hCov⟩,?_⟩
  intro v hv
  let N := cutNbrs G v \ highVertices G
  let P := N.filter (fun u => 0 < (cutNbrs G u).card-1)
  have hP (u : V) (hu : u∈P) : ∃ i, u=l i := by
    obtain ⟨hN,hP⟩ := mem_filter.mp hu
    rcases hCov u with h|h|h
    · exact ((mem_sdiff.mp hN).2 h).elim
    · exact h
    · rw [h,hZ,card_singleton] at hP
      omega
  have hCardP : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu t htP
    obtain ⟨i,rfl⟩ := hP u hu
    obtain ⟨j,rfl⟩ := hP t htP
    have hi := mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_sdiff.mp (mem_filter.mp hu).1).1).symm
    have hj := mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_sdiff.mp (mem_filter.mp htP).1).1).symm
    rw [hL i,mem_insert,mem_singleton] at hi
    rw [hL j,mem_insert,mem_singleton] at hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact congrArg l (hx (hi.symm.trans hj))
    · exact (hXY i j (hi.symm.trans hj)).elim
    · exact (hXY j i (hj.symm.trans hi)).elim
    · exact congrArg l (hy (hi.symm.trans hj))
  have hMass : ∑ u∈P, ((cutNbrs G u).card-1) ≤ P.card := by
    calc
      _ ≤ ∑ _u∈P, 1 := sum_le_sum (fun u hu => by
        obtain ⟨i,rfl⟩ := hP u hu
        rw [mem_lowTwo.mp (hLow i)])
      _ = P.card := by rw [sum_const_nat (m:=1) (fun _ _ => rfl),mul_one]
  have hSum : (∑ u∈N, ((cutNbrs G u).card-1)) =
      ∑ u∈P, ((cutNbrs G u).card-1) := by
    rw [show P=N.filter (fun u => 0<(cutNbrs G u).card-1) from rfl,Finset.sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : 0<(cutNbrs G u).card-1
    · rw [if_pos h]
    · rw [if_neg h]
      omega
  change ∑ u∈N, ((cutNbrs G u).card-1) ≤ 1
  rw [hSum]
  exact hMass.trans hCardP

#print axioms odd_order33_t31_h29_split_neighborhood_cover
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_omit_row_card_at_least_two (G : SimpleGraph V) (A : Finset V)
    (hA : CanOmit G A) {v : V} (hv : v∈A) : 2 ≤ ((cutNbrs G v)\A).card := by
  obtain ⟨u,w,hu,hw,huv,hvu,hvw⟩ := hA v hv
  exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvu,hu⟩,
    w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvw,hw⟩,huv⟩

theorem odd_triple_tied_only_fragile_and_R_matching
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool)
    (hAs : (highSide G c q).card+1 = ((countSet G).card+1)/2) (hF : Fails G)
    (hCount : ∀ v∈highVertices G, 2≤triangleCount G v)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (p t r : V)
    (hT : ({p,t,r} : Finset V) = (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4))
    (hpT : triangleCount G p=2) (hrT : triangleCount G r=3)
    (K : Finset V)
    (hK : ∀ v∈({p,t,r} : Finset V), cutNbrs G v ∩ highSide G c (!q) ⊆ K) :
    oddEffectiveFragile G c q = {p,t,r} ∧ oddEffectiveFragile G c (!q)=∅ ∧
      (∀ v ∈ (highSide G c (!q))\K, (cutNbrs G v ∩ highSide G c (!q)).card≤1) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let T : Finset V := {p,t,r}
  have hT' : T = (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4) := hT
  have hMem (v : V) (hv : v∈T) : v ∈ oddEffectiveFragile G c q ∧ (cutNbrs G v).card=4 := by
    rw [hT'] at hv
    exact mem_filter.mp hv
  have hP4 : (cutNbrs G p).card=4 := (hMem p (by simp [T])).2
  have hR4 : (cutNbrs G r).card=4 := (hMem r (by simp [T])).2
  have hTsub (v : V) (hv : v∈T) : v ∈ A := (mem_filter.mp (hMem v hv).1).1
  have hP : p∈highVertices G := (highSide_mem.mp (hTsub p (by simp [T]))).1
  have hR : r∈highVertices G := (highSide_mem.mp (hTsub r (by simp [T]))).1
  have hNo3 (v : V) (hv : v∈highVertices G) (hDeg : (cutNbrs G v).card=3) : False := by
    have hLo := hCount v hv
    have hHi := triangleCount_le_choose_cutNbrs G v
    rw [hDeg] at hHi
    have hThree : (3 : ℕ).choose 2=3 := by decide
    rw [hThree] at hHi
    have hVal : triangleCount G v=2 ∨ triangleCount G v=3 := by omega
    rcases hVal with h|h
    · have he := hInj hv hP (h.trans hpT.symm)
      rw [he,hP4] at hDeg
      omega
    · have he := hInj hv hR (h.trans hrT.symm)
      rw [he,hR4] at hDeg
      omega
  have hAF : oddEffectiveFragile G c q = T := by
    ext v
    constructor
    · intro hv
      have hHigh := (highSide_mem.mp (mem_filter.mp hv).1).1
      have hUp := odd_fragile_degree_at_most_four G c hMax q hv
      have hLo := mem_highVertices.mp hHigh
      have hDeg : (cutNbrs G v).card=4 := by
        by_contra h
        exact hNo3 v hHigh (by omega)
      rw [hT']
      exact mem_filter.mpr ⟨hv,hDeg⟩
    · intro hv
      exact (hMem v hv).1
  have hBF : oddEffectiveFragile G c (!q)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hNo3 v (highSide_mem.mp (mem_filter.mp hv).1).1
      (odd_small_fragile_degree_three G c hMax q hAs hF hv)
  refine ⟨hAF,hBF,?_⟩
  intro b hb
  have hDis := highSides_disjoint G c q
  have hA : CanOmit G A := highSide_omit G c hMax q
  have hbB := (mem_sdiff.mp hb).1
  have hbA : b∉A := fun h => Finset.disjoint_left.mp hDis h hbB
  by_contra hn
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (Nat.lt_of_not_ge hn)
  obtain ⟨huN,huB⟩ := mem_inter.mp hu
  obtain ⟨hvN,hvB⟩ := mem_inter.mp hv
  have huA : u∉A := fun h => Finset.disjoint_left.mp hDis h huB
  have hvA : v∉A := fun h => Finset.disjoint_left.mp hDis h hvB
  refine odd_regular_add_one_failure G A hA hF hAs hbA huA hvA
    (mem_cutNbrs.mp huN).ne.symm (mem_cutNbrs.mp hvN).ne.symm huv
    (mem_cutNbrs.mp huN) (mem_cutNbrs.mp hvN) ?_
  intro w hw had
  have hRow := odd_omit_row_card_at_least_two G A hA hw
  have hne : ((cutNbrs G w)\A).card≠2 := by
    intro he
    have hFw : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hw,he⟩
    rw [hAF] at hFw
    exact (mem_sdiff.mp hb).2 (hK w hFw (mem_inter.mpr ⟨mem_cutNbrs.mpr had,hbB⟩))
  omega

#print axioms odd_triple_tied_only_fragile_and_R_matching
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_tied_pair_swap_slot
    (G : SimpleGraph V) (B U : Finset V) (hBU : Disjoint B U)
    (hF : Fails G) (hBSize : B.card+2 = ((countSet G).card+1)/2)
    (hBRow : ∀ v ∈ B, 3 ≤ ((cutNbrs G v)\B).card)
    {p t r a b d w : V}
    (hpB : p∉B) (htB : t∉B) (hrB : r∉B)
    (hpU : p∉U) (htU : t∉U) (hrU : r∉U) (hwU : w∈U)
    (hbB : b∈B) (hpt : p ≠ t) (hpr : p ≠ r) (htr : t ≠ r) (had : a≠d)
    (hPb : G.Adj p b) (hPr : G.Adj p r) (hTb : G.Adj t b) (hTr : G.Adj t r)
    (hPN : cutNbrs G p ∩ B = {b,a}) (hTN : cutNbrs G t ∩ B = {b,d})
    (hW : 2≤(cutNbrs G w∩U).card ∨ (0<(cutNbrs G w∩U).card ∧ G.Adj w b)) :
    ∃ s ∈ ({a,d} : Finset V), ((cutNbrs G s)\B).card=3 ∧ G.Adj s w := by
  have hwB : w∉B := fun h => Finset.disjoint_left.mp hBU h hwU
  have hpw : p≠w := fun he => hpU (he ▸ hwU)
  have htw : t≠w := fun he => htU (he ▸ hwU)
  have hrw : r≠w := fun he => hrU (he ▸ hwU)
  apply odd_pair_swap_forces_actual_blocker G B hF hBSize hbB hpB htB hwB hpt hpw htw
    (fun v hv => hBRow v (mem_erase.mp hv).2) hPN hTN had
  intro v hv
  have hRb : b∉B.erase b ∪ ({p,t,w} : Finset V) := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_erase.mp h).1 rfl
    · rcases (by simpa only [mem_insert,mem_singleton] using h : b=p ∨ b=t ∨ b=w) with h|h|h
      · exact hpB (h ▸ hbB)
      · exact htB (h ▸ hbB)
      · exact hwB (h ▸ hbB)
  have hRr : r∉B.erase b ∪ ({p,t,w} : Finset V) := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hrB (mem_erase.mp h).2
    · have hN : r ∉ ({p,t,w}:Finset V) := by simp [hpr.symm,htr.symm,hrw]
      exact hN h
  have hRet (u : V) (hu : u ∈ cutNbrs G w ∩ U) :
      u∉B.erase b ∪ ({p,t,w} : Finset V) ∧ G.Adj w u := by
    obtain ⟨huN,huU⟩ := mem_inter.mp hu
    have hadj := mem_cutNbrs.mp huN
    refine ⟨?_,hadj⟩
    intro h
    rcases mem_union.mp h with h|h
    · exact Finset.disjoint_left.mp hBU (mem_erase.mp h).2 huU
    · rcases (by simpa only [mem_insert,mem_singleton] using h : u=p ∨ u=t ∨ u=w) with h|h|h
      · exact hpU (h ▸ huU)
      · exact htU (h ▸ huU)
      · exact hadj.ne h.symm
  have hbr : b ≠ r := fun e => hrB (e ▸ hbB)
  rcases (by simpa only [mem_insert,mem_singleton] using hv : v=p ∨ v=t ∨ v=w) with rfl|rfl|rfl
  · exact ⟨b,r,hRb,hRr,hbr,hPb,hPr⟩
  · exact ⟨b,r,hRb,hRr,hbr,hTb,hTr⟩
  · rcases hW with h|⟨h,hwb⟩
    · obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp h
      exact ⟨u,v,(hRet u hu).1,(hRet v hv).1,huv,(hRet u hu).2,(hRet v hv).2⟩
    · obtain ⟨u,hu⟩ := card_pos.mp h
      exact ⟨b,u,hRb,(hRet u hu).1,fun e => Finset.disjoint_left.mp hBU hbB (e.symm ▸ (mem_inter.mp hu).2),
        hwb,(hRet u hu).2⟩

theorem odd_row_three_U_capacity
    (G : SimpleGraph V) (B U T : Finset V) (hBU : Disjoint B U) (hBT : Disjoint B T)
    (hUT : Disjoint U T) {v : V} (hR : ((cutNbrs G v)\B).card=3) :
    (cutNbrs G v∩U).card+(cutNbrs G v∩T).card ≤ 3 := by
  let X := cutNbrs G v∩U
  let Y := cutNbrs G v∩T
  have hD : Disjoint X Y := hUT.mono inter_subset_right inter_subset_right
  have hSub : X ∪ Y ⊆ (cutNbrs G v)\B := by
    intro w hw
    rcases mem_union.mp hw with hu|ht
    · exact mem_sdiff.mpr ⟨(mem_inter.mp hu).1,fun h => Finset.disjoint_left.mp hBU h (mem_inter.mp hu).2⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp ht).1,fun h => Finset.disjoint_left.mp hBT h (mem_inter.mp ht).2⟩
  rw [←card_union_of_disjoint hD,←hR]
  exact card_le_card hSub

#print axioms odd_tied_pair_swap_slot
#print axioms odd_row_three_U_capacity
end Wowii384b.Kernel



namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_row_three_effective_triangle_cap
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) {v : V} (hv : v∈highSide G c q)
    (hRow : ((cutNbrs G v)\highSide G c q).card=3) :
    triangleCount G v≤15 := by
  have hSub : crossNbrs G c v ⊆ cutNbrs G v\highSide G c q := by
    intro w hw
    obtain ⟨ha,hc⟩ := mem_crossNbrs.mp hw
    exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr ha,fun he =>
      hc ((highSide_mem.mp hv).2.trans (highSide_mem.mp he).2.symm)⟩
  have hC := (card_le_card hSub).trans_eq hRow
  have hD := maximal_cut_stable G c hMax v
  have hDeg : (cutNbrs G v).card≤6 := by omega
  exact (triangleCount_le_choose_cutNbrs G v).trans ((Nat.choose_le_choose 2 hDeg).trans (by decide))

theorem odd_regular_small_side_triangle_cap_le25
    (G : SimpleGraph V) (v : V) (X U H L : Finset V)
    (hXY : Disjoint X U) (hX : X.card≤1)
    (hCover : cutNbrs G v ⊆ (X∪U)∪L) (hH : H⊆U)
    (hUC : U.card=12) (hHC : H.card=3)
    (hDeg : ∀ u ∈ U\H, (cutNbrs G u ∩ U).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v ≤25 := by
  have hCap := odd_triangle_count_high_partition_cap G v X U L hXY hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hUA := odd_edgePairs_charge_low_degree G U H hH 1 hDeg
  rw [hHC,hUC] at hUA
  have hUA' := hUA.trans (by decide : (3:ℕ).choose 2+1*(12-3) ≤ 12)
  have hCross := odd_cross_pairs_le_size_product G X U
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hMul : X.card*U.card≤12 := (Nat.mul_le_mul hX hUC.le).trans_eq (by decide)
  omega

theorem odd_nonbranching_without_K_triangle_cap
    (G : SimpleGraph V) (v : V) (X R L : Finset V)
    (hXR : Disjoint X R) (hX : X.card≤1) (hRC : R.card=10)
    (hCover : cutNbrs G v ⊆ (X∪R)∪L)
    (hDeg : ∀ u∈R, (cutNbrs G u∩R).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) :
    triangleCount G v≤16 := by
  have hCap := odd_triangle_count_high_partition_cap G v X R L hXR hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hRA := odd_degree_one_edges_double_card_le G R hDeg
  have hCross := odd_cross_pairs_le_size_product G X R
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hMul : X.card*R.card≤10 := (Nat.mul_le_mul hX hRC.le).trans_eq (by decide)
  omega

theorem odd_no_internal_mate_triangle_cap (G : SimpleGraph V) (v : V) (B K L : Finset V)
    (hK : K⊆B) (hKC : K.card=4) (hBC : B.card=14)
    (hCover : cutNbrs G v ⊆ B∪L)
    (hDeg : ∀ u ∈ B\K, (cutNbrs G u∩B).card≤1)
    (hBudget : ∑ l ∈ L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v≤17 := by
  have hC := odd_triangle_count_high_partition_cap G v ∅ B L (by simp) (by simpa using hCover) hBudget
  have hE := odd_edgePairs_charge_low_degree G B K hK 1 hDeg
  rw [hKC,hBC] at hE
  have hE' := hE.trans (by decide : (4:ℕ).choose 2 + 1*(14-4) ≤16)
  have hEmpty : (oddEdgePairs G (∅ : Finset V)).card=0 := by
    apply Nat.eq_zero_of_le_zero
    exact (odd_edgePairs_card_le_choose G (∅ : Finset V)).trans (by simp)
  rw [hEmpty] at hC
  simp only [sum_empty,zero_add,add_zero] at hC
  omega

#print axioms odd_no_internal_mate_triangle_cap
#print axioms odd_row_three_effective_triangle_cap
#print axioms odd_regular_small_side_triangle_cap_le25
#print axioms odd_nonbranching_without_K_triangle_cap
end Wowii384b.Kernel


open Finset
open scoped BigOperators

namespace Wowii384b.Kernel

/-- Residual incidence capacity after the mandatory tied-triangle incidences. -/
def oddTripleSiteCap (j : Fin 4) : ℕ := if j = 0 ∨ j = 3 then 2 else 1

def oddTripleLeft : Finset (Fin 4) := {0, 2}
def oddTripleRight : Finset (Fin 4) := {1, 3}

private theorem oddTriple_pair_cap_left :
    ∀ J : Finset (Fin 4), (∑ j ∈ J ∩ oddTripleLeft, oddTripleSiteCap j) ≤ 3 := by
  decide +kernel

private theorem oddTriple_total_cap :
    ∀ J : Finset (Fin 4), J.card ≤ 4 ∧
      (∑ j ∈ J, oddTripleSiteCap j) ≤ J.card + 2 ∧
      ((∑ j ∈ J, oddTripleSiteCap j) = J.card + 2 →
       (0 : Fin 4) ∈ J ∧ (3 : Fin 4) ∈ J) := by
  decide +kernel

private theorem oddTriple_branch_two_sites :
    ∀ J : Finset (Fin 4), 0 < (J ∩ oddTripleLeft).card →
      0 < (J ∩ oddTripleRight).card → 2 ≤ J.card := by
  decide +kernel

private theorem oddTriple_h2_local :
    ∀ J S : Finset (Fin 4),
      2 + ((J ∩ oddTripleLeft) ∩ S).card ≤ (∑ j ∈ J ∩ oddTripleLeft, oddTripleSiteCap j) →
      2 + ((J ∩ oddTripleRight) ∩ S).card ≤ (∑ j ∈ J ∩ oddTripleRight, oddTripleSiteCap j) →
      S.card ≤ 2 := by
  decide +kernel

private theorem oddTriple_h3_local :
    ∀ J S : Finset (Fin 4),
      3 + ((J ∩ oddTripleLeft) ∩ S).card ≤ (∑ j ∈ J ∩ oddTripleLeft, oddTripleSiteCap j) →
      3 + ((J ∩ oddTripleRight) ∩ S).card ≤ (∑ j ∈ J ∩ oddTripleRight, oddTripleSiteCap j) →
      J = univ ∧ S = ∅ := by
  decide +kernel

private theorem oddTriple_h1_hit :
    ∀ J S : Finset (Fin 4), 2 ≤ J.card → 3 ≤ S.card → 1 ≤ (J ∩ S).card := by
  decide +kernel

private theorem oddTriple_h0_hit :
    ∀ J S : Finset (Fin 4), 3 ≤ S.card →
      ((1 : Fin 4) ∈ S → 0 < ((J ∩ oddTripleLeft) ∩ S).card) →
      ((2 : Fin 4) ∈ S → 0 < ((J ∩ oddTripleRight) ∩ S).card) →
      1 ≤ (J ∩ S).card := by
  decide +kernel

private theorem oddTriple_two_pool_hits (J S : Finset (Fin 4))
    (hLeft : 0 < ((J ∩ oddTripleLeft) ∩ S).card)
    (hRight : 0 < ((J ∩ oddTripleRight) ∩ S).card) : 2 ≤ (J ∩ S).card := by
  obtain ⟨a,ha⟩ := card_pos.mp hLeft
  obtain ⟨b,hb⟩ := card_pos.mp hRight
  have hne : a ≠ b := by
    intro he
    subst b
    have hl := (mem_inter.mp (mem_inter.mp ha).1).2
    have hr := (mem_inter.mp (mem_inter.mp hb).1).2
    have hd : Disjoint oddTripleLeft oddTripleRight := by decide
    exact disjoint_left.mp hd hl hr
  have hSub : ({a,b} : Finset (Fin 4)) ⊆ J ∩ S := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp ha).1).1,(mem_inter.mp ha).2⟩,
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hb).1).1,(mem_inter.mp hb).2⟩⟩
  simpa [hne] using card_le_card hSub

private theorem oddTriple_centers_of_at_most_one_hit :
    ∀ J S : Finset (Fin 4), ({0,3} : Finset (Fin 4)) ⊆ J → 3 ≤ S.card →
      (J ∩ S).card ≤ 1 → (1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S := by
  decide +kernel

private theorem oddTriple_h0_two_hits
    (J S : Finset (Fin 4)) (ha : (0 : Fin 4) ∈ J) (hd : (3 : Fin 4) ∈ J)
    (hS : 3 ≤ S.card)
    (hLeft : (1 : Fin 4) ∈ S → 0 < ((J ∩ oddTripleLeft) ∩ S).card)
    (hRight : (2 : Fin 4) ∈ S → 0 < ((J ∩ oddTripleRight) ∩ S).card) :
    2 ≤ (J ∩ S).card := by
  by_contra hh
  have hOD : ({0,3} : Finset (Fin 4)) ⊆ J := insert_subset ha (singleton_subset_iff.mpr hd)
  obtain ⟨hb,hc⟩ := oddTriple_centers_of_at_most_one_hit J S hOD hS (by omega)
  exact hh (oddTriple_two_pool_hits J S (hLeft hb) (hRight hc))

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The same number of incidences counted by sites and by vertices. -/
theorem oddTriple_incidence_comm (D : Finset V) (K : Finset (Fin 4))
    (S : V → Finset (Fin 4)) :
    (∑ v ∈ D, (K ∩ S v).card) = ∑ j ∈ K, (D.filter fun v => j ∈ S v).card := by
  classical
  have h (v : V) : K ∩ S v = K.filter (fun j => j ∈ S v) := by
    ext j
    simp
  simp only [h, card_filter]
  exact sum_comm

/-- Every branch uses an incidence in each blocker pool; an additional vertex
cannot spend those same incidences. -/
theorem oddTriple_pool_load_of_insert
    (H U : Finset V) (J P : Finset (Fin 4)) (S : V → Finset (Fin 4))
    (hHU : H ⊆ U) (hBranch : ∀ v ∈ H, 0 < ((J ∩ P) ∩ S v).card)
    (hCap : ∀ j ∈ J, (U.filter fun v => j ∈ S v).card ≤ oddTripleSiteCap j)
    {v : V} (hv : v ∈ U) (hvH : v ∉ H) :
    H.card + ((J ∩ P) ∩ S v).card ≤ ∑ j ∈ J ∩ P, oddTripleSiteCap j := by
  calc
    H.card + ((J ∩ P) ∩ S v).card ≤
        (∑ w ∈ H, ((J ∩ P) ∩ S w).card) + ((J ∩ P) ∩ S v).card := by
      apply Nat.add_le_add_right
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun w hw => hBranch w hw)
    _ = ∑ w ∈ insert v H, ((J ∩ P) ∩ S w).card := by rw [sum_insert hvH, Nat.add_comm]
    _ = ∑ j ∈ J ∩ P, ((insert v H).filter fun w => j ∈ S w).card :=
      oddTriple_incidence_comm _ _ _
    _ ≤ ∑ j ∈ J ∩ P, oddTripleSiteCap j := by
      apply sum_le_sum
      intro j hj
      have hF : (insert v H).filter (fun w => j ∈ S w) ⊆ U.filter (fun w => j ∈ S w) := by
        intro w hw
        obtain ⟨hm,hs⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨insert_subset hv hHU hm,hs⟩
      exact (card_le_card hF).trans (hCap j (mem_inter.mp hj).1)

omit [DecidableEq V] in
/-- Density of a blocker pool bounds the total number of branches. -/
theorem oddTriple_pool_load
    (H U : Finset V) (J P : Finset (Fin 4)) (S : V → Finset (Fin 4))
    (hHU : H ⊆ U) (hBranch : ∀ v ∈ H, 0 < ((J ∩ P) ∩ S v).card)
    (hCap : ∀ j ∈ J, (U.filter fun v => j ∈ S v).card ≤ oddTripleSiteCap j) :
    H.card ≤ ∑ j ∈ J ∩ P, oddTripleSiteCap j := by
  rw [card_eq_sum_ones]
  calc
    (∑ v ∈ H, (1 : ℕ)) ≤ ∑ v ∈ H, ((J ∩ P) ∩ S v).card :=
      sum_le_sum (fun v hv => hBranch v hv)
    _ = ∑ j ∈ J ∩ P, (H.filter fun v => j ∈ S v).card := oddTriple_incidence_comm _ _ _
    _ ≤ ∑ j ∈ J ∩ P, oddTripleSiteCap j := by
      apply sum_le_sum
      intro j hj
      exact (card_le_card (filter_subset_filter (p := fun v => j ∈ S v) hHU)).trans
        (hCap j (mem_inter.mp hj).1)

omit [DecidableEq V] in
/-- At most three vertices can need a blocker in each pool. -/
theorem oddTriple_branch_card_le_three
    (H U : Finset V) (J : Finset (Fin 4)) (S : V → Finset (Fin 4))
    (hHU : H ⊆ U) (hLeft : ∀ v ∈ H, 0 < ((J ∩ oddTripleLeft) ∩ S v).card)
    (hCap : ∀ j ∈ J, (U.filter fun v => j ∈ S v).card ≤ oddTripleSiteCap j) :
    H.card ≤ 3 :=
  (oddTriple_pool_load H U J _ S hHU hLeft hCap).trans (oddTriple_pair_cap_left J)

/-- Three branches force all four sites to be blockers, and exhaust their
capacity for every nonbranching vertex. -/
theorem oddTriple_three_branches_saturate
    (H U : Finset V) (J : Finset (Fin 4)) (S : V → Finset (Fin 4))
    (hHU : H ⊆ U) (hH : H.card = 3)
    (hLeft : ∀ v ∈ H, 0 < ((J ∩ oddTripleLeft) ∩ S v).card)
    (hRight : ∀ v ∈ H, 0 < ((J ∩ oddTripleRight) ∩ S v).card)
    (hCap : ∀ j ∈ J, (U.filter fun v => j ∈ S v).card ≤ oddTripleSiteCap j) :
    J = univ ∧ ∀ v ∈ U, v ∉ H → S v = ∅ := by
  have hJ : J = univ :=
    (oddTriple_h3_local J ∅
      (by simpa [hH] using oddTriple_pool_load H U J _ S hHU hLeft hCap)
      (by simpa [hH] using oddTriple_pool_load H U J _ S hHU hRight hCap)).1
  refine ⟨hJ, ?_⟩
  intro v hv hvH
  exact (oddTriple_h3_local J (S v)
    (by simpa only [hH] using oddTriple_pool_load_of_insert H U J _ S hHU hLeft hCap hv hvH)
    (by simpa only [hH] using oddTriple_pool_load_of_insert H U J _ S hHU hRight hCap hv hvH)).2

/-- Counting contradiction for the zero-, one- and two-branch cases.
`H` is the branching set, `W` the heavy nonbranching set, and `J` the row-three sites. -/
theorem oddTriple_at_most_two_branch_contradiction
    (H W U : Finset V) (J : Finset (Fin 4)) (S : V → Finset (Fin 4))
    (hHU : H ⊆ U) (hWU : W ⊆ U) (hHW : Disjoint H W)
    (hH : H.card ≤ 2) (hHeavy : 6 ≤ H.card + W.card + (4 - J.card))
    (hLeft : ∀ v ∈ H, 0 < ((J ∩ oddTripleLeft) ∩ S v).card)
    (hRight : ∀ v ∈ H, 0 < ((J ∩ oddTripleRight) ∩ S v).card)
    (hW : ∀ v ∈ W, 3 ≤ (S v).card)
    (hCenterLeft : H.card = 0 → ∀ v ∈ W, (1 : Fin 4) ∈ S v →
      0 < ((J ∩ oddTripleLeft) ∩ S v).card)
    (hCenterRight : H.card = 0 → ∀ v ∈ W, (2 : Fin 4) ∈ S v →
      0 < ((J ∩ oddTripleRight) ∩ S v).card)
    (hCap : ∀ j ∈ J, (U.filter fun v => j ∈ S v).card ≤ oddTripleSiteCap j) :
    False := by
  have hCt := oddTriple_total_cap J
  have hSum (D : Finset V) (hDU : D ⊆ U) :
      (∑ v ∈ D, (J ∩ S v).card) ≤ ∑ j ∈ J, oddTripleSiteCap j := by
    rw [oddTriple_incidence_comm]
    apply sum_le_sum
    intro j hj
    exact (card_le_card (filter_subset_filter (p := fun v => j ∈ S v) hDU)).trans (hCap j hj)
  have hEach (v : V) (hv : v ∈ H) : 2 ≤ (J ∩ S v).card :=
    oddTriple_two_pool_hits J (S v) (hLeft v hv) (hRight v hv)
  have hMany (hp : 0 < H.card) : 2 ≤ J.card := by
    obtain ⟨v,hv⟩ := card_pos.mp hp
    apply oddTriple_branch_two_sites J
    · exact lt_of_lt_of_le (hLeft v hv) (card_le_card inter_subset_left)
    · exact lt_of_lt_of_le (hRight v hv) (card_le_card inter_subset_left)
  rcases (show H.card = 0 ∨ H.card = 1 ∨ H.card = 2 by omega) with h0 | h1 | h2
  · have hOne : W.card ≤ ∑ v ∈ W, (J ∩ S v).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun v hv => oddTriple_h0_hit J (S v) (hW v hv)
        (hCenterLeft h0 v hv) (hCenterRight h0 v hv))
    have hBudget := hSum W hWU
    have hEq : (∑ j ∈ J, oddTripleSiteCap j) = J.card + 2 := by omega
    obtain ⟨ha,hd⟩ := hCt.2.2 hEq
    have hTwo : 2 * W.card ≤ ∑ v ∈ W, (J ∩ S v).card := by
      have hc (D : Finset V) : (∑ _ ∈ D, (2 : ℕ)) = 2 * D.card := by
        simp [Nat.mul_comm]
      rw [← hc]
      exact sum_le_sum (fun v hv => oddTriple_h0_two_hits J (S v) ha hd (hW v hv)
        (hCenterLeft h0 v hv) (hCenterRight h0 v hv))
    omega
  · have hm := hMany (by omega)
    have hOne : W.card ≤ ∑ v ∈ W, (J ∩ S v).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun v hv => oddTriple_h1_hit J (S v) hm (hW v hv))
    have hTwo : 2 * H.card ≤ ∑ v ∈ H, (J ∩ S v).card := by
      have hc (D : Finset V) : (∑ _ ∈ D, (2 : ℕ)) = 2 * D.card := by
        simp [Nat.mul_comm]
      rw [← hc]
      exact sum_le_sum hEach
    have hBudget := hSum (H ∪ W) (union_subset hHU hWU)
    rw [sum_union hHW] at hBudget
    omega
  · have hm := hMany (by omega)
    have hEmpty : W.card = 0 := by
      by_contra hn
      obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < W.card)
      have hvH : v ∉ H := fun hvH => disjoint_left.mp hHW hvH hv
      have hBad := oddTriple_h2_local J (S v)
        (by simpa only [h2] using oddTriple_pool_load_of_insert H U J _ S hHU hLeft hCap (hWU hv) hvH)
        (by simpa only [h2] using oddTriple_pool_load_of_insert H U J _ S hHU hRight hCap (hWU hv) hvH)
      have hV := hW v hv
      omega
    omega

#print axioms oddTriple_incidence_comm
#print axioms oddTriple_pool_load_of_insert
#print axioms oddTriple_branch_card_le_three
#print axioms oddTriple_three_branches_saturate
#print axioms oddTriple_at_most_two_branch_contradiction

end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem odd_path_external_pair_filter (B : Finset V) {x y a b : V}
    (hx : x∉B) (hy : y∉B) (ha : a∈B) (hb : b∈B) :
    ({x,y,a,b} : Finset V)∩B = {a,b} := by
  ext v
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨(rfl|rfl|rfl|rfl),h⟩
    · exact (hx h).elim
    · exact (hy h).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),ha⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)),hb⟩

set_option maxHeartbeats 3500000 in
theorem odd_order33_t31_h29_split_degree_four_fragiles_le_two
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 31)
    (hh : (highVertices G).card = 29)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hLarge : (highSide G c q).card = 15)
    (x y l : Fin 3 → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hl : Function.Injective l)
    (hxSide : ∀ i, x i ∈ highSide G c q) (hySide : ∀ i, y i ∈ highSide G c (!q))
    (hL : ∀ i, cutNbrs G (l i) = {x i,y i}) :
    ((oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)).card≤2 := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
  have hAB := highSides_disjoint G c q
  have hABu := highSides_union G c q
  have hA : A.card=15 := hLarge
  have hSum := highSide_card_add G c q
  have hB : B.card=14 := by
    change A.card+B.card=(highVertices G).card at hSum
    omega
  have hAs : A.card+1 = ((countSet G).card+1)/2 := by omega
  have hBs : B.card+2 = ((countSet G).card+1)/2 := by omega
  have hDcap := (odd_large_degree_four_fragiles_clique_and_cap G c hMax q hBs hF).2
  change D.card≤3 at hDcap
  by_contra hFail
  change ¬D.card≤2 at hFail
  have hDC : D.card=3 := by omega
  obtain ⟨_,hCount,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨⟨z,zz,hZ,hCov⟩,hLow⟩ := odd_order33_t31_h29_split_neighborhood_cover G hShape
    hn ht hh c q x y l hx hy hl hxSide hySide hL
  obtain ⟨p,t,r,a,b,d,e,hTe,hKsub,hab,had,hae,hbd,hbe,hde,hNP,hNT,hNR,hpT,htT,hrT,_,_,_⟩ :=
    odd_tied_triple_path_from_cover G c hMax q hBs hF x y l hxSide hySide hL z zz hZ hCov
      hCount hInj hDC
  let T : Finset V := {p,t,r}
  let site : Fin 4 → V := ![a,b,d,e]
  let K : Finset V := univ.image site
  let U := A\T
  let R := B\K
  let H := U.filter (fun v => 2≤(cutNbrs G v∩U).card)
  let W := (U\H).filter (fun v => 24<triangleCount G v)
  let J := univ.filter (fun j => ((cutNbrs G (site j))\B).card=3)
  let S (v : V) : Finset (Fin 4) := univ.filter (fun j => G.Adj v (site j))
  have hSite : Function.Injective site := by
    intro i j hej
    fin_cases i <;> fin_cases j <;> simp_all [site]
  have hKE : K = {a,b,d,e} := by
    ext v
    change v∈univ.image site ↔ _
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [site]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  have hK : K⊆B := hKE.symm ▸ hKsub
  have hKC : K.card=4 := by rw [show K=univ.image site from rfl,card_image_of_injective _ hSite,card_univ]; decide
  have hRC : R.card=10 := by
    change (B\K).card=10
    rw [card_sdiff_of_subset hK,hB,hKC]
  have hTe' : T=D := hTe
  have hTsub : T⊆A := by
    intro v hv
    have hvD : v∈D := hTe' ▸ hv
    exact (mem_filter.mp (mem_filter.mp hvD).1).1
  have hUC : U.card=12 := by
    change (A\T).card=12
    rw [card_sdiff_of_subset hTsub,hA,hTe',hDC]
  have hHU : H⊆U := filter_subset _ _
  have hWU : W⊆U := (filter_subset _ _).trans sdiff_subset
  have hHW : Disjoint H W := Finset.disjoint_left.mpr (fun _ hH hW => (mem_sdiff.mp (mem_filter.mp hW).1).2 hH)
  have hT_B : Disjoint B T := hAB.symm.mono_right hTsub
  have hU_B : Disjoint B U := hAB.symm.mono_right sdiff_subset
  have hpA : p∈A := hTsub (by simp [T])
  have htA : t∈A := hTsub (by simp [T])
  have hrA : r∈A := hTsub (by simp [T])
  have hpB : p∉B := fun he => Finset.disjoint_left.mp hAB hpA he
  have htB : t∉B := fun he => Finset.disjoint_left.mp hAB htA he
  have hrB : r∉B := fun he => Finset.disjoint_left.mp hAB hrA he
  have haB : a∈B := hK (hKE.symm ▸ (by simp : a∈({a,b,d,e}:Finset V)))
  have hbB : b∈B := hK (hKE.symm ▸ (by simp : b∈({a,b,d,e}:Finset V)))
  have hdB : d∈B := hK (hKE.symm ▸ (by simp : d∈({a,b,d,e}:Finset V)))
  have heB : e∈B := hK (hKE.symm ▸ (by simp : e∈({a,b,d,e}:Finset V)))
  have hpU : p∉U := fun he => (mem_sdiff.mp he).2 (by simp [T])
  have htU : t∉U := fun he => (mem_sdiff.mp he).2 (by simp [T])
  have hrU : r∉U := fun he => (mem_sdiff.mp he).2 (by simp [T])
  have hpt : p≠t := fun he => by subst t; omega
  have hpr : p≠r := fun he => by subst r; omega
  have htr : t≠r := fun he => by subst r; omega
  have hNpBK : cutNbrs G p∩B = {a,b} := by rw [hNP,odd_path_external_pair_filter B htB hrB haB hbB]
  have hNtBK : cutNbrs G t∩B = {b,d} := by rw [hNT,odd_path_external_pair_filter B hpB hrB hbB hdB]
  have hNrBK : cutNbrs G r∩B = {d,e} := by rw [hNR,odd_path_external_pair_filter B hpB htB hdB heB]
  have hTK (v : V) (hv : v∈T) : cutNbrs G v∩B ⊆ K := by
    rw [hKE]
    rcases (by simpa [T] using hv : v=p ∨ v=t ∨ v=r) with rfl|rfl|rfl
    · rw [hNpBK]
      exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
    · rw [hNtBK]
      exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
    · rw [hNrBK]
      exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
  obtain ⟨hAF,hBF,hRDeg⟩ := odd_triple_tied_only_fragile_and_R_matching G c hMax q hAs hF
    hCount hInj p t r hTe hpT hrT K hTK
  have hBRow (v : V) (hv : v∈B) : 3≤((cutNbrs G v)\B).card := by
    have hTwo := odd_omit_row_card_at_least_two G B (highSide_omit G c hMax (!q)) hv
    have hne : ((cutNbrs G v)\B).card≠2 := by
      intro he
      have he' : v∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hv,he⟩
      rw [hBF] at he'
      exact notMem_empty _ he'
    omega
  have hNoTU (v w : V) (hv : v∈T) (hw : w∈U) : ¬G.Adj v w := by
    intro hadj
    have hT' : cutNbrs G v⊆T∪K := by
      rcases (by simpa [T] using hv : v=p ∨ v=t ∨ v=r) with rfl|rfl|rfl
      · rw [hNP,hKE]; simp only [T,insert_subset_iff, singleton_subset_iff,mem_union,mem_insert,mem_singleton]; tauto
      · rw [hNT,hKE]; simp only [T,insert_subset_iff, singleton_subset_iff,mem_union,mem_insert,mem_singleton]; tauto
      · rw [hNR,hKE]; simp only [T,insert_subset_iff, singleton_subset_iff,mem_union,mem_insert,mem_singleton]; tauto
    rcases mem_union.mp (hT' (mem_cutNbrs.mpr hadj)) with he|he
    · exact (mem_sdiff.mp hw).2 he
    · exact Finset.disjoint_left.mp hAB (mem_sdiff.mp hw).1 (hK he)
  have hSMap (v : V) : (S v).image site = cutNbrs G v∩K := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_filter.mp hj).2,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
    · intro hw
      obtain ⟨hN,hK'⟩ := mem_inter.mp hw
      obtain ⟨j,_,rfl⟩ := mem_image.mp hK'
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,mem_cutNbrs.mp hN⟩,rfl⟩
  have hSCard (v : V) : (S v).card=(cutNbrs G v∩K).card := by
    rw [←hSMap,card_image_of_injective _ hSite]
  have hJRow (j : Fin 4) : j∈J ↔ ((cutNbrs G (site j))\B).card=3 := by simp [J]
  have hLeftSlot (v : V) (hv : v∈U)
      (h : 2≤(cutNbrs G v∩U).card ∨ (0<(cutNbrs G v∩U).card ∧ G.Adj v b)) :
       0<((J∩oddTripleLeft)∩S v).card := by
    have hpB' : G.Adj p b := mem_cutNbrs.mp (by rw [hNP]; simp)
    have hpR' : G.Adj p r := mem_cutNbrs.mp (by rw [hNP]; simp)
    have htB' : G.Adj t b := mem_cutNbrs.mp (by rw [hNT]; simp)
    have htR' : G.Adj t r := mem_cutNbrs.mp (by rw [hNT]; simp)
    obtain ⟨s,hs,h3,hsv⟩ := odd_tied_pair_swap_slot G B U hU_B hF hBs hBRow
      hpB htB hrB hpU htU hrU hv hbB hpt hpr htr had hpB' hpR' htB' htR'
      (by simpa only [pair_comm] using hNpBK) hNtBK h
    apply card_pos.mpr
    rcases (by simpa only [mem_insert,mem_singleton] using hs : s=a ∨ s=d) with rfl|rfl
    · refine ⟨0,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 0).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
    · refine ⟨2,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 2).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
  have hRightSlot (v : V) (hv : v∈U)
      (h : 2≤(cutNbrs G v∩U).card ∨ (0<(cutNbrs G v∩U).card ∧ G.Adj v d)) :
       0<((J∩oddTripleRight)∩S v).card := by
    have hrB' : G.Adj r d := mem_cutNbrs.mp (by rw [hNR]; simp)
    have hrP' : G.Adj r p := mem_cutNbrs.mp (by rw [hNR]; simp)
    have htB' : G.Adj t d := mem_cutNbrs.mp (by rw [hNT]; simp)
    have htP' : G.Adj t p := mem_cutNbrs.mp (by rw [hNT]; simp)
    obtain ⟨s,hs,h3,hsv⟩ := odd_tied_pair_swap_slot G B U hU_B hF hBs hBRow
      hrB htB hpB hrU htU hpU hv hdB htr.symm hpr.symm hpt.symm hbe.symm hrB' hrP' htB' htP'
      hNrBK (by simpa only [pair_comm] using hNtBK) h
    apply card_pos.mpr
    rcases (by simpa only [mem_insert,mem_singleton] using hs : s=e ∨ s=b) with rfl|rfl
    · refine ⟨3,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 3).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
    · refine ⟨1,mem_inter.mpr ⟨mem_inter.mpr ⟨(hJRow 1).mpr h3,by decide⟩,?_⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,hsv.symm⟩
  have hLeft (v : V) (hv : v∈H) : 0<((J∩oddTripleLeft)∩S v).card :=
    hLeftSlot v (mem_filter.mp hv).1 (Or.inl (mem_filter.mp hv).2)
  have hRight (v : V) (hv : v∈H) : 0<((J∩oddTripleRight)∩S v).card :=
    hRightSlot v (mem_filter.mp hv).1 (Or.inl (mem_filter.mp hv).2)
  have hCap (j : Fin 4) (hj : j∈J) : (U.filter (fun v => j∈S v)).card≤oddTripleSiteCap j := by
    have he : U.filter (fun v => j∈S v) = cutNbrs G (site j)∩U := by
      ext v
      simp only [mem_filter,S,mem_univ,true_and,mem_inter,mem_cutNbrs]
      exact ⟨fun ⟨hv,h⟩ => ⟨h.symm,hv⟩,fun ⟨h,hv⟩ => ⟨hv,h.symm⟩⟩
    rw [he]
    have hC := odd_row_three_U_capacity G B U T hU_B hT_B
      (Finset.disjoint_left.mpr (fun _ hu hv => (mem_sdiff.mp hu).2 hv)) ((hJRow j).mp hj)
    have hAP : p ∈ cutNbrs G a∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNP]; simp : a∈cutNbrs G p)).symm),by simp [T]⟩
    have hBP : p ∈ cutNbrs G b∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNP]; simp : b∈cutNbrs G p)).symm),by simp [T]⟩
    have hBT : t ∈ cutNbrs G b∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNT]; simp : b∈cutNbrs G t)).symm),by simp [T]⟩
    have hDT : t ∈ cutNbrs G d∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNT]; simp : d∈cutNbrs G t)).symm),by simp [T]⟩
    have hDR : r ∈ cutNbrs G d∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNR]; simp : d∈cutNbrs G r)).symm),by simp [T]⟩
    have hER : r ∈ cutNbrs G e∩T := mem_inter.mpr ⟨mem_cutNbrs.mpr
      ((mem_cutNbrs.mp (by rw [hNR]; simp : e∈cutNbrs G r)).symm),by simp [T]⟩
    have hAL := card_pos.mpr ⟨p,hAP⟩
    have hBL := one_lt_card.mpr ⟨p,hBP,t,hBT,hpt⟩
    have hDL := one_lt_card.mpr ⟨t,hDT,r,hDR,htr⟩
    have hEL := card_pos.mpr ⟨r,hER⟩
    fin_cases j <;> simp [site,oddTripleSiteCap] at hC ⊢ <;> omega

  have hHighPart : A∪B=highVertices G := hABu
  have hTlight (v : V) (hv : v∈T) : triangleCount G v≤24 := by
    rcases (by simpa [T] using hv : v=p ∨ v=t ∨ v=r) with rfl|rfl|rfl <;> omega
  have hUdeg (v : V) (hv : v∈U\H) : (cutNbrs G v∩U).card≤1 := by
    have hnot : ¬2≤(cutNbrs G v∩U).card := fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
    omega
  have hPartU (v : V) (hv : v∈U) : cutNbrs G v⊆
      ((cutNbrs G v∩U)∪(cutNbrs G v∩B))∪(cutNbrs G v\highVertices G) := by
    intro w hw
    by_cases hwH : w∈highVertices G
    · rw [←hHighPart,mem_union] at hwH
      apply mem_union_left
      rcases hwH with hwA|hwB
      · apply mem_union_left
        exact mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨hwA,fun hwT => hNoTU w v hwT hv (mem_cutNbrs.mp hw).symm⟩⟩
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,hwB⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hwH⟩)
  have hPartR (v : V) (hv : v∈R) : cutNbrs G v⊆
      ((cutNbrs G v∩B)∪U)∪(cutNbrs G v\highVertices G) := by
    intro w hw
    by_cases hwH : w∈highVertices G
    · rw [←hHighPart,mem_union] at hwH
      apply mem_union_left
      rcases hwH with hwA|hwB
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hwA,fun hwT =>
          (mem_sdiff.mp hv).2 (hTK w hwT (mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm,
            (mem_sdiff.mp hv).1⟩))⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hw,hwB⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hwH⟩)
  have hUH (v : V) (hv : v∈U) : v∈highVertices G :=
    (highSide_mem.mp (mem_sdiff.mp hv).1).1
  have hRH (v : V) (hv : v∈R) : v∈highVertices G :=
    (highSide_mem.mp (mem_sdiff.mp hv).1).1
  have hKRowLight (v : V) (hv : v∈K) (hv3 : ((cutNbrs G v)\B).card=3) :
      triangleCount G v≤15 := odd_row_three_effective_triangle_cap G c hMax (!q) (hK hv) hv3
  have hRU (v : V) (hv : v∈R) : (cutNbrs G v∩R).card≤1 :=
    (card_le_card (show cutNbrs G v∩R ⊆ cutNbrs G v∩B from
      fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,(mem_sdiff.mp (mem_inter.mp hw).2).1⟩)).trans (hRDeg v hv)
  have hRUD (v : V) : Disjoint (cutNbrs G v∩B) U := hU_B.mono_left inter_subset_right
  have hURD (v : V) : Disjoint (cutNbrs G v∩U) R :=
    hU_B.symm.mono inter_subset_right sdiff_subset


  have hPacking (k : ℕ) (M : Finset V)
      (hM : ∀ v∈highVertices G, k<triangleCount G v → v∈M) :
      29-(k-1)≤M.card :=
    (odd_order33_t31_h29_heavy_card G hShape hn ht hh k).trans
      (card_le_card (fun _ hv => hM _ (mem_filter.mp hv).1 (mem_filter.mp hv).2))
  have hH3 : H.card≤3 := oddTriple_branch_card_le_three H U J S hHU hLeft hCap
  have hH2 : H.card≤2 := by
    by_contra hh2
    have h3 : H.card=3 := by omega
    obtain ⟨hJall,hSzero⟩ := oddTriple_three_branches_saturate H U J S hHU h3 hLeft hRight hCap
    have hKL (v : V) (hv : v∈K) : triangleCount G v≤15 := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact hKRowLight _ hv ((hJRow j).mp (by rw [hJall]; exact mem_univ _))
    have hUL (v : V) (hv : v∈U\H) : triangleCount G v≤16 := by
      have hvU := (mem_sdiff.mp hv).1
      have hNo : cutNbrs G v∩K=∅ := by
        rw [←hSMap,hSzero v hvU (mem_sdiff.mp hv).2,image_empty]
      have hCover : cutNbrs G v⊆
          ((cutNbrs G v∩U)∪R)∪(cutNbrs G v\highVertices G) := by
        intro w hw
        rcases mem_union.mp (hPartU v hvU hw) with h|h
        · apply mem_union_left
          rcases mem_union.mp h with h|h
          · exact mem_union_left _ h
          · apply mem_union_right
            exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun hK' =>
              notMem_empty w (hNo ▸ mem_inter.mpr ⟨hw,hK'⟩)⟩
        · exact mem_union_right _ h
      exact odd_nonbranching_without_K_triangle_cap G v (cutNbrs G v∩U) R
        (cutNbrs G v\highVertices G) (hURD v) (hUdeg v hv) hRC hCover hRU (hLow v (hUH v hvU))
    have hRL (v : V) (hv : v∈R) : triangleCount G v≤25 :=
      odd_regular_small_side_triangle_cap_le25 G v (cutNbrs G v∩B) U H
        (cutNbrs G v\highVertices G) (hRUD v) (hRDeg v hv) (hPartR v hv) hHU hUC h3 hUdeg
        (hLow v (hRH v hv))
    have hN := hPacking 25 H (by
      intro v hv hVal
      rw [←hHighPart,mem_union] at hv
      rcases hv with hvA|hvB
      · by_cases hT' : v∈T
        · have h := hTlight v hT'
          omega
        · by_contra hnot
          have h := hUL v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA,hT'⟩,hnot⟩)
          omega
      · by_cases hK' : v∈K
        · have h := hKL v hK'
          omega
        · have h := hRL v (mem_sdiff.mpr ⟨hvB,hK'⟩)
          omega)
    omega
  have hRL (v : V) (hv : v∈R) : triangleCount G v≤24 :=
    odd_regular_small_side_triangle_cap G v (cutNbrs G v∩B) U H
      (cutNbrs G v\highVertices G) (hRUD v) (hRDeg v hv) (hPartR v hv) hHU hUC hH2 hUdeg
      (hLow v (hRH v hv))
  have hW (v : V) (hv : v∈W) : 3≤(S v).card := by
    by_contra hnS
    obtain ⟨hvUH,hHeavy⟩ := mem_filter.mp hv
    have hvU := (mem_sdiff.mp hvUH).1
    let Y := cutNbrs G v∩B
    let K' := Y∩K
    have hK'N : K'=cutNbrs G v∩K := by
      ext w
      simp only [K',Y,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hK h.2⟩,h.2⟩⟩
    have hKC' : K'.card≤2 := by rw [hK'N,←hSCard]; omega
    have hB' : Y\K'⊆R := by
      intro w hw
      obtain ⟨hwY,hwK'⟩ := mem_sdiff.mp hw
      exact mem_sdiff.mpr ⟨(mem_inter.mp hwY).2,fun h => hwK' (mem_inter.mpr ⟨hwY,h⟩)⟩
    have hRS := card_le_card hB'
    rw [card_sdiff_of_subset (show K'⊆Y from inter_subset_left),hRC] at hRS
    have hDE (u : V) (hu : u∈Y\K') : (cutNbrs G u∩Y).card≤1 :=
      (card_le_card (show cutNbrs G u∩Y ⊆ cutNbrs G u∩B from
        fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (mem_inter.mp h).2).2⟩)).trans
          (hRDeg u (hB' hu))
    have hDis : Disjoint (cutNbrs G v∩U) Y := hU_B.symm.mono inter_subset_right inter_subset_right
    have hCap' := odd_nonbranching_neighborhood_triangle_cap G v (cutNbrs G v∩U) Y K'
      (cutNbrs G v\highVertices G) hDis (hUdeg v hvUH) (hPartU v hvU)
      inter_subset_left hKC' hRS hDE (hLow v (hUH v hvU))
    omega
  have hWMate (v : V) (hv : v∈W) : 0<(cutNbrs G v∩U).card := by
    by_contra hnMate
    obtain ⟨hvUH,hHeavy⟩ := mem_filter.mp hv
    have hvU := (mem_sdiff.mp hvUH).1
    have hEmpty : cutNbrs G v∩U=∅ := card_eq_zero.mp (by omega)
    have hCover : cutNbrs G v ⊆ B∪(cutNbrs G v\highVertices G) := by
      have h' := hPartU v hvU
      rw [hEmpty,empty_union] at h'
      exact h'.trans (union_subset_union inter_subset_right (subset_refl _))
    have hCap' := odd_no_internal_mate_triangle_cap G v B K (cutNbrs G v\highVertices G) hK
      hKC hB hCover hRDeg (hLow v (hUH v hvU))
    omega
  have hJsub : J.image site ⊆ K := image_subset_image (filter_subset _ _)
  let M := (H∪W)∪(K\J.image site)
  have hM (v : V) (hv : v∈highVertices G) (hHeavy : 24<triangleCount G v) : v∈M := by
    rw [←hHighPart,mem_union] at hv
    rcases hv with hvA|hvB
    · have hvT : v∉T := fun h => (not_lt_of_ge (hTlight v h)) hHeavy
      have hvU : v∈U := mem_sdiff.mpr ⟨hvA,hvT⟩
      by_cases hvH : v∈H
      · exact mem_union_left _ (mem_union_left _ hvH)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvU,hvH⟩,hHeavy⟩))
    · have hvK : v∈K := by
        by_contra hnot
        have h := hRL v (mem_sdiff.mpr ⟨hvB,hnot⟩)
        omega
      have hvJ : v∉J.image site := by
        intro he
        obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        have h := hKRowLight _ hvK ((hJRow j).mp hj)
        omega
      exact mem_union_right _ (mem_sdiff.mpr ⟨hvK,hvJ⟩)
  have hPacking24 := hPacking 24 M hM
  have hHeavy : 6≤H.card+W.card+(4-J.card) := by
    have hC : M.card≤H.card+W.card+(K\J.image site).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    rw [card_sdiff_of_subset hJsub,hKC,card_image_of_injective _ hSite] at hC
    omega
  have hCenterLeft (_ : H.card=0) (v : V) (hv : v∈W) (hs : (1 : Fin 4)∈S v) :
       0<((J∩oddTripleLeft)∩S v).card :=
    hLeftSlot v (hWU hv) (Or.inr ⟨hWMate v hv,(mem_filter.mp hs).2⟩)
  have hCenterRight (_ : H.card=0) (v : V) (hv : v∈W) (hs : (2 : Fin 4)∈S v) :
       0<((J∩oddTripleRight)∩S v).card :=
    hRightSlot v (hWU hv) (Or.inr ⟨hWMate v hv,(mem_filter.mp hs).2⟩)
  exact oddTriple_at_most_two_branch_contradiction H W U J S hHU hWU hHW hH2 hHeavy
    hLeft hRight hW hCenterLeft hCenterRight hCap

#print axioms odd_order33_t31_h29_split_degree_four_fragiles_le_two
end Wowii384b.Kernel
