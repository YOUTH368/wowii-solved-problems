import OddOrder33PairedExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def oddActiveBlockers (G : SimpleGraph V) (A R : Finset V) : Finset V := by
  classical
  exact A.filter (fun w=>((cutNbrs G w)\A).card=3 ∧ ∃ r∈R,G.Adj w r)

theorem odd_linked_candidate_pair_active_double_budget
    (G : SimpleGraph V) (A R : Finset V) (hBase : CanOmit G A)
    (hSize : A.card+1=((countSet G).card+1)/2) (hF : Fails G)
    (x : V) (hx : x∈A) (hAR : Disjoint A R)
    (hParent : ∀ r∈R, ∃ p, p∉A ∧ G.Adj r p) (hX : ∀ r∈R,G.Adj x r)
    (hNoFragile : ∀ w∈A, ((cutNbrs G w)\A).card=2 →
      ∀ r∈R, ¬G.Adj w r) :
    2*R.card.choose 2 ≤ 2*(adjacentPairFamily G R).card+
      ∑ w ∈ oddActiveBlockers G A R,
        min 3 (capMissingPairs G w).card := by
  classical
  let E := adjacentPairFamily G R
  let P := (R.powersetCard 2)\E
  let C := oddActiveBlockers G A R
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
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hwA,hw3,⟨u,huR,hwu⟩⟩,mem_inter.mpr ⟨hS,?_⟩⟩
      exact mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,huA⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwv,hvA⟩)),by simp [huv]⟩
    exact hTwo.trans (card_le_card hSub')
  have hQ (w : V) (hw : w∈C) : (Q w).card≤min 3 (capMissingPairs G w).card := by
    apply le_min
    · have h := card_le_card (s:=Q w) inter_subset_right
      rw [card_powersetCard,(mem_filter.mp hw).2.1] at h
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

theorem odd_active_linked_double_with_canonical_weight
    (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V)
    (ht : (countSet G).card=(highVertices G).card+2)
    (A R E F : Finset V) (hBase : CanOmit G A)
    (hSize : A.card+1=((countSet G).card+1)/2) (hFail : Fails G)
    (x : V) (hx : x∈A) (hAR : Disjoint A R)
    (hParent : ∀ r∈R, ∃ p,p∉A ∧ G.Adj r p) (hX : ∀ r∈R, G.Adj x r)
    (hNoFragile : ∀ w∈A, ((cutNbrs G w)\A).card=2 → ∀ r∈R, ¬G.Adj w r)
    (hRowHigh : ∀ w∈A, ((cutNbrs G w)\A).card=3 → (∃ r∈R,G.Adj w r) → w∈highVertices G)
    (hRowNoF : ∀ w∈A, ((cutNbrs G w)\A).card=3 → (∃ r∈R,G.Adj w r) → w∉F)
    (hRowDeg : ∀ w∈A, ((cutNbrs G w)\A).card=3 → (∃ r∈R,G.Adj w r) → w∉E → (cutNbrs G w).card≤4)
    (hFH : F⊆highVertices G) (hFT : ∀ w∈F, triangleCount G w=2 ∨ triangleCount G w=3)
    (hRmatch : ∀ v∈R,(cutNbrs G v∩R).card≤1) :
    2*R.card.choose 2+3*F.card≤2*(R.card/2)+9+3*E.card := by
  classical
  let C := A.filter (fun w => ((cutNbrs G w)\A).card=3 ∧ ∃ r∈R,G.Adj w r)
  let M := C\E
  let E₀ := C∩E
  let weight (w : V) := min 3 (capMissingPairs G w).card
  have hB := odd_linked_candidate_pair_active_double_budget G A R hBase hSize hFail x hx hAR hParent hX hNoFragile
  change 2*R.card.choose 2≤2*(adjacentPairFamily G R).card+∑ w∈C,weight w at hB
  have hMH : M⊆highVertices G := fun w hw =>
    hRowHigh w (mem_filter.mp (mem_sdiff.mp hw).1).1 (mem_filter.mp (mem_sdiff.mp hw).1).2.1 (mem_filter.mp (mem_sdiff.mp hw).1).2.2
  have hMF : Disjoint M F := Finset.disjoint_left.mpr (fun w hw =>
    hRowNoF w (mem_filter.mp (mem_sdiff.mp hw).1).1 (mem_filter.mp (mem_sdiff.mp hw).1).2.1 (mem_filter.mp (mem_sdiff.mp hw).1).2.2)
  have hMD (w : V) (hw : w∈M) : (cutNbrs G w).card≤4 :=
    hRowDeg w (mem_filter.mp (mem_sdiff.mp hw).1).1 (mem_filter.mp (mem_sdiff.mp hw).1).2.1 (mem_filter.mp (mem_sdiff.mp hw).1).2.2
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


#print axioms odd_linked_candidate_pair_active_double_budget
#print axioms odd_active_linked_double_with_canonical_weight
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

structure OddRepeatBranchFrame (G : SimpleGraph V) where
  shape : CanonicalShape G
  n : Fintype.card V=33
  h : (highVertices G).card=29
  t : (countSet G).card=31
  fail : Fails G
  color : V → Bool
  maximum : ∀ d, cutScore G d≤cutScore G color
  large : Bool
  sizeA : (highSide G color large).card=15
  noATie : ∀ v∈highSide G color large,
    (cutNbrs G v).card≠2*(crossNbrs G color v).card
  p : V
  q : V
  l : V
  x : V
  u : V
  v : V
  y : V
  z : V
  lowP : p∈lowTwo G
  lowQ : q∈lowTwo G
  lowL : l∈lowTwo G
  pq : p≠q
  pl : p≠l
  ql : q≠l
  noPQ : ¬G.Adj p q
  xA : x∈highSide G color large
  uA : u∈highSide G color large
  vA : v∈highSide G color large
  xu : x≠u
  xv : x≠v
  uv : u≠v
  yB : y∈highSide G color (!large)
  zB : z∈highSide G color (!large)
  yz : y≠z
  nbrP : cutNbrs G p={x,y}
  nbrQ : cutNbrs G q={u,y}
  nbrL : cutNbrs G l={v,z}

namespace OddRepeatBranchFrame
variable {G : SimpleGraph V} (f : OddRepeatBranchFrame G)

noncomputable def side (j : Bool) : Finset V := highSide G f.color j
noncomputable def baseline (j : Bool) : Finset V :=
  if j=f.large then f.side j else ((f.side j).erase f.y)∪{f.p,f.q}
noncomputable def fragile (j : Bool) : Finset V := oddEffectiveFragile G f.color j
noncomputable def exceptional (j : Bool) : Finset V :=
  (if j=f.large then ({f.x,f.u}:Finset V) else ∅) ∪
    (f.fragile (!j)).biUnion (fun w=>cutNbrs G w∩f.side j)
noncomputable def linked (j : Bool) (v : V) : Finset V :=
  (cutNbrs G v∩f.side j).filter (fun w=>w∉f.exceptional j ∧ (cutNbrs G w∩f.side j).Nonempty)
noncomputable def allFragile : Finset V := f.fragile f.large ∪ f.fragile (!f.large)

theorem side_disjoint (j : Bool) : Disjoint (f.side j) (f.side (!j)) :=
  highSides_disjoint G f.color j
theorem side_union (j : Bool) : f.side j∪f.side (!j)=highVertices G :=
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
  · rw [Bool.eq_not_of_ne hj,f.sideB_card]
    decide
theorem A_target : (f.side f.large).card+1=((countSet G).card+1)/2 := by
  change (highSide G f.color f.large).card+1=_
  rw [f.sizeA,f.t]
theorem B_target : (f.side (!f.large)).card+2=((countSet G).card+1)/2 := by
  rw [f.sideB_card,f.t]

omit [DecidableEq V] in
private theorem low_not_high {v : V} (hv : v∈lowTwo G) : v∉highVertices G := by
  intro h
  have h1 := mem_lowTwo.mp hv
  have h2 := mem_highVertices.mp h
  omega

theorem p_not_side (j : Bool) : f.p∉f.side j := fun h=>low_not_high f.lowP (f.side_high h)
theorem q_not_side (j : Bool) : f.q∉f.side j := fun h=>low_not_high f.lowQ (f.side_high h)

theorem baseline_card (j : Bool) : (f.baseline j).card=15 := by
  by_cases hj : j=f.large
  · subst j
    simpa [baseline,side] using f.sizeA
  · have he := Bool.eq_not_of_ne hj
    rw [baseline,if_neg hj,he]
    have hD : Disjoint ((f.side (!f.large)).erase f.y) ({f.p,f.q}:Finset V) := Finset.disjoint_left.mpr (by
      intro v hv hp
      rcases (by simpa only [mem_insert,mem_singleton] using hp : v=f.p ∨ v=f.q) with rfl|rfl
      · exact f.p_not_side _ (mem_erase.mp hv).2
      · exact f.q_not_side _ (mem_erase.mp hv).2)
    rw [card_union_of_disjoint hD,card_erase_of_mem (show f.y∈f.side (!f.large) from f.yB),f.sideB_card]
    simp [f.pq]

theorem side_no_adj_pq {w : V} (hw : w∈f.side (!f.large)) (hne : w≠f.y) :
    ¬G.Adj w f.p ∧ ¬G.Adj w f.q := by
  have hD := f.side_disjoint f.large
  constructor
  · intro h
    have h' := mem_cutNbrs.mpr h.symm
    rw [f.nbrP,mem_insert,mem_singleton] at h'
    exact h'.elim (fun e=>Finset.disjoint_left.mp hD f.xA (e ▸ hw)) hne
  · intro h
    have h' := mem_cutNbrs.mpr h.symm
    rw [f.nbrQ,mem_insert,mem_singleton] at h'
    exact h'.elim (fun e=>Finset.disjoint_left.mp hD f.uA (e ▸ hw)) hne

theorem baseline_omit (j : Bool) : CanOmit G (f.baseline j) := by
  by_cases hj : j=f.large
  · simpa [baseline,hj,side] using highSide_omit G f.color f.maximum j
  · let B := f.side (!f.large)
    let L : Finset V := {f.p,f.q}
    let Y : Finset V := {f.y}
    have hBase : CanOmit G B := highSide_omit G f.color f.maximum (!f.large)
    have hMark (v : V) (hv : v∈B) (hAdj : ∃ l∈L,G.Adj v l) : v∈Y := by
      obtain ⟨w,hw,had⟩ := hAdj
      by_contra hn
      have hne : v≠f.y := fun e=>hn (mem_singleton.mpr e)
      have h := f.side_no_adj_pq hv hne
      rcases (by simpa [L] using hw : w=f.p ∨ w=f.q) with rfl|rfl
      · exact h.1 had
      · exact h.2 had
    have hInd (a : V) (ha : a∈L) (b : V) (hb : b∈L) : ¬G.Adj a b := by
      rcases (by simpa [L] using ha : a=f.p ∨ a=f.q) with rfl|rfl <;>
        rcases (by simpa [L] using hb : b=f.p ∨ b=f.q) with rfl|rfl
      · exact G.irrefl
      · exact f.noPQ
      · exact fun e=>f.noPQ e.symm
      · exact G.irrefl
    have hW (a : V) (ha : a∈L) : ∃ u v, u≠v ∧ G.Adj a u ∧ G.Adj a v := by
      have hL : a∈lowTwo G := by
        rcases (by simpa [L] using ha : a=f.p ∨ a=f.q) with rfl|rfl
        · exact f.lowP
        · exact f.lowQ
      obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp ((mem_lowTwo.mp hL).ge)
      exact ⟨u,v,hne,mem_cutNbrs.mp hu,mem_cutNbrs.mp hv⟩
    have h := odd_canOmit_replace_supports G B L Y hBase hMark hInd hW
    have he : B\Y=B.erase f.y := by ext v; simp [Y,and_comm]
    rw [he] at h
    rw [baseline,if_neg hj,Bool.eq_not_of_ne hj]
    exact h

theorem opposite_disjoint_baseline (j : Bool) : Disjoint (f.baseline j) (f.side (!j)) := by
  by_cases hj : j=f.large
  · rw [baseline,if_pos hj]; exact f.side_disjoint j
  · rw [baseline,if_neg hj]
    apply Finset.disjoint_left.mpr
    intro w hw hv
    rcases mem_union.mp hw with hw|hw
    · exact Finset.disjoint_left.mp (f.side_disjoint j) (mem_erase.mp hw).2 hv
    · rcases (by simpa only [mem_insert,mem_singleton] using hw : w=f.p ∨ w=f.q) with rfl|rfl
      · exact f.p_not_side (!j) hv
      · exact f.q_not_side (!j) hv

theorem baseline_extra {j : Bool} {w : V} (hw : w∈f.baseline j) (hN : w∉f.side j) :
    j≠f.large ∧ (w=f.p ∨ w=f.q) := by
  by_cases hj : j=f.large
  · exact (hN (by simpa [baseline,hj] using hw)).elim
  · rw [baseline,if_neg hj,mem_union] at hw
    exact ⟨hj,by simpa only [mem_insert,mem_singleton] using
      hw.resolve_left (fun h=>hN (mem_erase.mp h).2)⟩

theorem small_baseline_nbr_upper
    {j : Bool} {w : V} (hw : w∈f.baseline j) (hs : w∈f.side j) :
    cutNbrs G w\f.side j ⊆ cutNbrs G w\f.baseline j := by
  by_cases hj : j=f.large
  · simp [baseline,hj]
  · rw [baseline,if_neg hj, Bool.eq_not_of_ne hj] at hw ⊢
    have hwB : w∈f.side (!f.large) := Bool.eq_not_of_ne hj ▸ hs
    have hwN : w≠f.y := by
      rcases mem_union.mp hw with h|h
      · exact (mem_erase.mp h).1
      · rcases (by simpa only [mem_insert,mem_singleton] using h : w=f.p ∨ w=f.q) with rfl|rfl
        · exact (f.p_not_side _ hwB).elim
        · exact (f.q_not_side _ hwB).elim
    have hLow := f.side_no_adj_pq hwB hwN
    intro v hv
    obtain ⟨had,hvb⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨had,?_⟩
    intro h
    rcases mem_union.mp h with h|h
    · exact hvb (mem_erase.mp h).2
    · rcases (by simpa only [mem_insert,mem_singleton] using h : v=f.p ∨ v=f.q) with rfl|rfl
      · exact hLow.1 (mem_cutNbrs.mp had)
      · exact hLow.2 (mem_cutNbrs.mp had)

theorem extra_has_row_two {j : Bool} (hj : j≠f.large) {w : V}
    (hw : w=f.p ∨ w=f.q) : ((cutNbrs G w)\f.baseline j).card=2 := by
  let B := f.side (!f.large)
  let P := (B.erase f.y)∪({f.p,f.q}:Finset V)
  have hEq : f.baseline j=P := by rw [baseline,if_neg hj,Bool.eq_not_of_ne hj]
  have hD := f.opposite_disjoint_baseline j
  have hxOut : f.x∉P := fun h=>Finset.disjoint_left.mp hD (hEq.symm ▸ h)
    (by simpa [side,Bool.eq_not_of_ne hj] using f.xA)
  have huOut : f.u∉P := fun h=>Finset.disjoint_left.mp hD (hEq.symm ▸ h)
    (by simpa [side,Bool.eq_not_of_ne hj] using f.uA)
  have hyOut : f.y∉P := by
    have hP : f.y≠f.p := fun e=>f.p_not_side _ (e ▸ f.yB)
    have hQ : f.y≠f.q := fun e=>f.q_not_side _ (e ▸ f.yB)
    simp [P,hP,hQ]
  have fxy : f.x≠f.y := fun e=>Finset.disjoint_left.mp (f.side_disjoint f.large) f.xA (e.symm ▸ f.yB)
  have fuy : f.u≠f.y := fun e=>Finset.disjoint_left.mp (f.side_disjoint f.large) f.uA (e.symm ▸ f.yB)
  rw [hEq]
  rcases hw with rfl|rfl
  · rw [f.nbrP,Finset.sdiff_eq_self_iff_disjoint.mpr (by simp [hxOut,hyOut])]
    simp [fxy]
  · rw [f.nbrQ,Finset.sdiff_eq_self_iff_disjoint.mpr (by simp [huOut,hyOut])]
    simp [fuy]

end OddRepeatBranchFrame
end Wowii384b.Kernel


namespace Wowii384b.Kernel
namespace OddRepeatBranchFrame
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (f : OddRepeatBranchFrame G)

theorem strict_high {j : Bool} {v : V} (hv : v∈f.side j) :
    (cutNbrs G v).card<2*(crossNbrs G f.color v).card := by
  by_cases hj : j=f.large
  · subst j
    have hS := maximal_cut_stable G f.color f.maximum v
    have hN := f.noATie v hv
    omega
  · rw [Bool.eq_not_of_ne hj] at hv
    exact odd_small_side_strict_if_large_one_below G f.color f.maximum f.large f.A_target f.fail hv

theorem split_colors {a b : V} (ha : a∈f.side f.large) (hb : b∈f.side (!f.large)) :
    f.color a≠f.color b := by
  rw [(highSide_mem.mp ha).2,(highSide_mem.mp hb).2]
  cases f.large <;> decide

theorem fragile_spec {j : Bool} {v : V} (hv : v∈f.fragile j) :
    (cutNbrs G v).card=3 ∧ (triangleCount G v=2 ∨ triangleCount G v=3) ∧ cutNbrs G v⊆highVertices G := by
  classical
  obtain ⟨hvS,hvR⟩ := mem_filter.mp hv
  change ((cutNbrs G v)\f.side j).card=2 at hvR
  have hVH := f.side_high hvS
  have hCross : crossNbrs G f.color v⊆cutNbrs G v\f.side j := by
    intro w hw
    obtain ⟨h,he⟩ := mem_crossNbrs.mp hw
    exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr h,fun hW =>
      he ((highSide_mem.mp hvS).2.trans (highSide_mem.mp hW).2.symm)⟩
  have hc := card_le_card hCross
  have hStrict := f.strict_high hvS
  have hH := mem_highVertices.mp hVH
  have hDeg : (cutNbrs G v).card=3 := by omega
  have hfH:=f.h
  have hfN:=f.n
  have hfT:=f.t
  obtain ⟨hZero,hCount,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨zz,zw,hZ,_,hPart,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G=({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq,f.pl,f.ql]; omega)
  have hLo := hCount v hVH
  have hHi := triangleCount_le_choose_cutNbrs G v
  rw [hDeg] at hHi
  have hThree : (3:ℕ).choose 2=3 := by decide
  rw [hThree] at hHi
  refine ⟨hDeg,by omega,?_⟩
  intro w hw
  rcases hCover w with h|h|he
  · exact h
  · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
    have hNo (k : V) (hk : k∈lowTwo G) {a b : V}
        (ha : a∈f.side f.large) (hb : b∈f.side (!f.large))
        (he : cutNbrs G k={a,b}) : ¬G.Adj v k := by
      intro hadj
      have h3 := lowTwo_support_effective_outside_at_least_three G f.color f.maximum hk hVH he
        (f.split_colors ha hb) hadj.symm
      rw [(highSide_mem.mp hvS).2] at h3
      change 3≤((cutNbrs G v)\f.side j).card at h3
      omega
    rcases h with rfl|rfl|rfl
    · exact (hNo f.p f.lowP f.xA f.yB f.nbrP (mem_cutNbrs.mp hw)).elim
    · exact (hNo f.q f.lowQ f.uA f.yB f.nbrQ (mem_cutNbrs.mp hw)).elim
    · exact (hNo f.l f.lowL f.vA f.zB f.nbrL (mem_cutNbrs.mp hw)).elim
  · subst w
    have he := triangle_count_le_of_low_neighbor G v zz (mem_cutNbrs.mp hw)
    rw [hDeg,hZ,card_singleton] at he
    have hOne : (3-1:ℕ).choose 2+(1-1)=1 := by decide
    rw [hOne] at he
    omega

theorem fragile_card (j : Bool) : f.allFragile.card=(f.fragile j).card+(f.fragile (!j)).card := by
  have hDis : Disjoint (f.fragile f.large) (f.fragile (!f.large)) :=
    (f.side_disjoint f.large).mono (filter_subset _ _) (filter_subset _ _)
  change (f.fragile f.large ∪ f.fragile (!f.large)).card=_
  rw [card_union_of_disjoint hDis]
  by_cases hj : j=f.large
  · rw [hj]
  · rw [Bool.eq_not_of_ne hj,Bool.not_not,Nat.add_comm]

theorem allFragile_high : f.allFragile⊆highVertices G := fun _ hv =>
  (mem_union.mp hv).elim (fun h=>f.side_high (mem_filter.mp h).1) (fun h=>f.side_high (mem_filter.mp h).1)

theorem allFragile_tau (v : V) (hv : v∈f.allFragile) : triangleCount G v=2 ∨ triangleCount G v=3 :=
  (mem_union.mp hv).elim (fun h=>(f.fragile_spec h).2.1) (fun h=>(f.fragile_spec h).2.1)

theorem fragile_budget : f.allFragile.card≤2 := by
  classical
  have hN:=f.n
  have hH:=f.h
  have hT:=f.t
  obtain ⟨_,_,hInj⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  have hS : f.allFragile.image (triangleCount G)⊆({2,3}:Finset ℕ) := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    simpa only [mem_insert,mem_singleton] using f.allFragile_tau v hv
  have hC := card_le_card hS
  rw [card_image_of_injOn (hInj.mono (show (f.allFragile:Set V)⊆highVertices G from f.allFragile_high))] at hC
  simpa using hC

theorem fragile_cross_card {j : Bool} {v : V} (hv : v∈f.fragile j) :
    (cutNbrs G v∩f.side (!j)).card=2 := by
  have hEq : cutNbrs G v∩f.side (!j)=cutNbrs G v\f.side j := by
    ext w
    rw [mem_inter,mem_sdiff]
    exact ⟨fun ⟨hn,hB⟩=>⟨hn,fun hA=>Finset.disjoint_left.mp (f.side_disjoint j) hA hB⟩,
      fun ⟨hn,hA⟩ => ⟨hn,(mem_union.mp ((f.side_union j).symm ▸ (f.fragile_spec hv).2.2 hn)).resolve_left hA⟩⟩
  rw [hEq]
  exact (mem_filter.mp hv).2

theorem exceptional_sub (j : Bool) : f.exceptional j⊆f.side j := by
  apply union_subset
  · by_cases hj : j=f.large
    · rw [if_pos hj,hj]
      exact insert_subset f.xA (singleton_subset_iff.mpr f.uA)
    · rw [if_neg hj]
      exact empty_subset _
  · exact biUnion_subset.mpr (fun _ _ => inter_subset_right)

theorem exceptional_card (j : Bool) :
    (f.exceptional j).card≤(if j=f.large then 2 else 0)+2*(f.fragile (!j)).card := by
  have hFirst : (if j=f.large then ({f.x,f.u}:Finset V) else ∅).card=(if j=f.large then 2 else 0) := by
    split <;> simp [f.xu]
  have hSecond : ((f.fragile (!j)).biUnion (fun w=>cutNbrs G w∩f.side j)).card ≤ 2*(f.fragile (!j)).card := by
    apply card_biUnion_le.trans
    rw [sum_const_nat (m:=2) (fun w hw=>by simpa only [Bool.not_not] using f.fragile_cross_card hw)]
    omega
  have h := card_union_le (if j=f.large then ({f.x,f.u}:Finset V) else ∅)
    ((f.fragile (!j)).biUnion (fun w=>cutNbrs G w∩f.side j))
  change (f.exceptional j).card≤_ at h
  omega

theorem no_opposite_fragile_neighbor {j : Bool} {v : V}
    (hv : v∈f.side j) (hReg : v∉f.exceptional j)
    {w : V} (hw : w∈f.fragile (!j)) : ¬G.Adj w v := by
  intro had
  exact hReg (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hv⟩⟩))

private theorem row_ge_two (A : Finset V) (hA : CanOmit G A) (v : V) (hv : v∈A) :
    2≤((cutNbrs G v)\A).card := by
  obtain ⟨u,w,hu,hw,huw,ha,hb⟩ := hA v hv
  exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr ha,hu⟩,
    w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hb,hw⟩,huw⟩

theorem shared_neighbor_fragile :
    ∃ a∈f.fragile f.large, G.Adj a f.y := by
  by_contra hn
  let A := f.side f.large
  have hA : CanOmit G A := highSide_omit G f.color f.maximum f.large
  have hY : f.y∉A := fun h=>Finset.disjoint_left.mp (f.side_disjoint f.large) h f.yB
  have hp : f.p∉A := f.p_not_side f.large
  have hq : f.q∉A := f.q_not_side f.large
  have hpY : f.p≠f.y := fun e=>f.p_not_side _ (e ▸ f.yB)
  have hqY : f.q≠f.y := fun e=>f.q_not_side _ (e ▸ f.yB)
  have hadp : G.Adj f.y f.p := (mem_cutNbrs.mp (by rw [f.nbrP]; simp)).symm
  have hadq : G.Adj f.y f.q := (mem_cutNbrs.mp (by rw [f.nbrQ]; simp)).symm
  refine odd_regular_add_one_failure G A hA f.fail f.A_target hY hp hq hpY hqY f.pq hadp hadq ?_
  intro a ha had
  have hh := row_ge_two A hA a ha
  have hN : ((cutNbrs G a)\A).card≠2 := fun e=>hn ⟨a,mem_filter.mpr ⟨ha,e⟩,had⟩
  omega

theorem shared_exceptional : f.y∈f.exceptional (!f.large) := by
  obtain ⟨a,ha,had⟩ := f.shared_neighbor_fragile
  apply mem_union_right
  exact mem_biUnion.mpr ⟨a,by simpa only [Bool.not_not] using ha,mem_inter.mpr ⟨mem_cutNbrs.mpr had,f.yB⟩⟩

theorem large_regular_no_add
    {v : V} (hv : v∈f.side f.large) (hReg : v∉f.exceptional f.large)
    {u w : V} (hu : u∉f.baseline (!f.large)) (hw : w∉f.baseline (!f.large))
    (huv : u≠v) (hwv : w≠v) (huw : u≠w)
    (hvu : G.Adj v u) (hvw : G.Adj v w) : False := by
  let P := f.baseline (!f.large)
  have hP := f.baseline_omit (!f.large)
  have hvP : v∉P := fun h=>Finset.disjoint_left.mp (f.opposite_disjoint_baseline (!f.large)) h
    (by simpa only [Bool.not_not] using hv)
  refine odd_regular_add_one_failure G P hP f.fail (by rw [f.baseline_card,f.t]) hvP hu hw huv hwv huw hvu hvw ?_
  intro t ht hadj
  by_cases htB : t∈f.side (!f.large)
  · have hLo := row_ge_two (f.side (!f.large)) (highSide_omit G f.color f.maximum (!f.large)) t htB
    have hN : ((cutNbrs G t)\f.side (!f.large)).card≠2 := fun e=>
      f.no_opposite_fragile_neighbor hv hReg (mem_filter.mpr ⟨htB,e⟩) hadj
    exact (show 3≤((cutNbrs G t)\f.side (!f.large)).card from by omega).trans
      (card_le_card (f.small_baseline_nbr_upper ht htB))
  · obtain ⟨_,he⟩ := f.baseline_extra ht htB
    have hx : v≠f.x := by
      intro he
      subst v
      exact hReg (mem_union_left _ (by simp))
    have hu' : v≠f.u := by
      intro he
      subst v
      exact hReg (mem_union_left _ (by simp))
    have hy' : v≠f.y := fun e=>Finset.disjoint_left.mp (f.side_disjoint f.large) hv (e.symm ▸ f.yB)
    have hN := mem_cutNbrs.mpr hadj
    rcases he with rfl|rfl
    · rw [f.nbrP,mem_insert,mem_singleton] at hN
      exact (hN.elim hx hy').elim
    · rw [f.nbrQ,mem_insert,mem_singleton] at hN
      exact (hN.elim hu' hy').elim

theorem regular_internal_le_one {j : Bool} {v : V} (hv : v∈f.side j)
    (hReg : v∉f.exceptional j) : (cutNbrs G v∩f.side j).card≤1 := by
  by_contra hN
  obtain ⟨u,hu,w,hw,huw⟩ := one_lt_card.mp (Nat.lt_of_not_ge hN)
  obtain ⟨huN,huS⟩ := mem_inter.mp hu
  obtain ⟨hwN,hwS⟩ := mem_inter.mp hw
  have huu := mem_cutNbrs.mp huN
  have hww := mem_cutNbrs.mp hwN
  by_cases hj : j=f.large
  · subst j
    have hOut (r : V) (hr : r∈f.side f.large) : r∉f.baseline (!f.large) := by
      intro h
      exact Finset.disjoint_left.mp (f.opposite_disjoint_baseline (!f.large)) h
        (by simpa only [Bool.not_not] using hr)
    exact f.large_regular_no_add hv hReg (hOut u huS) (hOut w hwS) huu.ne.symm hww.ne.symm huw huu hww
  · have he := Bool.eq_not_of_ne hj
    rw [he] at hv hReg huS hwS
    let A := f.side f.large
    have hA : CanOmit G A := highSide_omit G f.color f.maximum f.large
    have hOut (r : V) (hr : r∈f.side (!f.large)) : r∉A :=
      fun h=>Finset.disjoint_left.mp (f.side_disjoint f.large) h hr
    refine odd_regular_add_one_failure G A hA f.fail f.A_target (hOut v hv) (hOut u huS) (hOut w hwS)
      huu.ne.symm hww.ne.symm huw huu hww ?_
    intro t ht had
    have hLo := row_ge_two A hA t ht
    have hN : ((cutNbrs G t)\A).card≠2 := fun e =>
      f.no_opposite_fragile_neighbor hv hReg
        (by change t∈oddEffectiveFragile G f.color (!(!f.large)); rw [Bool.not_not]; exact mem_filter.mpr ⟨ht,e⟩) had
    omega

theorem linked_A_regular_misses_shared {v : V} (hv : v∈f.side f.large)
    (hReg : v∉f.exceptional f.large) (hLink : (cutNbrs G v∩f.side f.large).Nonempty) :
    ¬G.Adj v f.y := by
  intro had
  obtain ⟨u,hu⟩ := hLink
  have huA := (mem_inter.mp hu).2
  have huAdj := mem_cutNbrs.mp (mem_inter.mp hu).1
  have hne : f.y≠u := fun e=>Finset.disjoint_left.mp (f.side_disjoint f.large) huA (e ▸ f.yB)
  have hY : f.y∉f.baseline (!f.large) := by
    have hp : f.y≠f.p := fun e=>f.p_not_side _ (e ▸ f.yB)
    have hq : f.y≠f.q := fun e=>f.q_not_side _ (e ▸ f.yB)
    have hSide : (!f.large)≠f.large := by cases f.large <;> decide
    rw [baseline,if_neg hSide]
    simp [hp,hq]
  have hU : u∉f.baseline (!f.large) := fun h=>
    Finset.disjoint_left.mp (f.opposite_disjoint_baseline (!f.large)) h
      (by simpa only [Bool.not_not] using huA)
  exact f.large_regular_no_add hv hReg hY hU had.ne.symm huAdj.ne.symm hne had huAdj

end OddRepeatBranchFrame
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddRepeatBranchFrame
variable {G : SimpleGraph V} (f : OddRepeatBranchFrame G)

theorem linked_spec {j : Bool} {v w : V} (hw : w∈f.linked j v) :
    G.Adj v w ∧ w∈f.side j ∧ w∉f.exceptional j ∧ (cutNbrs G w∩f.side j).Nonempty := by
  obtain ⟨hN,hReg,hMate⟩ := mem_filter.mp hw
  exact ⟨mem_cutNbrs.mp (mem_inter.mp hN).1,(mem_inter.mp hN).2,hReg,hMate⟩

theorem baseline_row_three_high {j : Bool} {w : V} (hw : w∈f.baseline j)
