/- SPDX-License-Identifier: MIT -/
import OddT33SplitFourBranching

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem oddu_update_balance (G : SimpleGraph V) (c : V→Bool)
    (v : V) (j : Bool) :
    let d := Function.update c v j
    cutScore G d+2*rowCost G c v=cutScore G c+2*rowCost G d v := by
  classical
  let d := Function.update c v j
  have hbase : (∑ a∈(univ : Finset V).erase v,∑ b∈(univ : Finset V).erase v,crossCost G d a b)=
      (∑ a∈(univ : Finset V).erase v,∑ b∈(univ : Finset V).erase v,crossCost G c a b) := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    simp only [d,crossCost,Function.update_of_ne (mem_erase.mp ha).1,
      Function.update_of_ne (mem_erase.mp hb).1]
  change cutScore G d+2*rowCost G c v=cutScore G c+2*rowCost G d v
  rw [cutScore_split G d v,cutScore_split G c v,hbase]
  omega

omit [DecidableEq V] in
private theorem oddu_sum_cross_of_neighbors (G : SimpleGraph V) (c : V→Bool)
    (x : V) (S : Finset V) (h : cutNbrs G x=S) :
    rowCost G c x=∑ r∈S,crossCost G c x r := by
  classical
  unfold rowCost
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  have hn : ¬G.Adj x v := fun ha=>hv (h ▸ mem_cutNbrs.mpr ha)
  simp [crossCost,hn]

private theorem oddu_adj_sum (G : SimpleGraph V) (x : V) (S : Finset V) :
    (by classical exact (∑ a∈S, if G.Adj x a then (1:ℕ) else 0))=
      (cutNbrs G x∩S).card := by
  classical
  calc
    _ = ((S.filter (fun a=>G.Adj x a)).card) := by rw [←sum_filter]; simp
    _ = _ := congrArg Finset.card (by
      ext v
      simp [mem_cutNbrs,and_comm])

omit [Fintype V] [DecidableEq V] in
private theorem oddu_cross_small (G : SimpleGraph V) (c : V→Bool) (x v : V) :
    crossCost G c x v≤1 := by
  classical
  unfold crossCost
  split <;> decide

theorem oddu_close_oddu_split_low_support_strict_high_balance
    (G : SimpleGraph V) (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (A B : Finset V) {x y l z w : V}
    (hDis : Disjoint A B) (hx : x∈A) (hy : y∈B)
    (hA : ∀ a∈A,c a=c x) (hB : ∀ b∈B,c b= !c x)
    (hl : l∉A∪B) (hz : z∉A∪B) (hlz : l≠z) (hw : w∈A∪B)
    (hCover : ∀ v,v∈A∪B ∨ v=l ∨ v=z)
    (hL : cutNbrs G l={x,y}) (hZ : cutNbrs G z={w}) :
    (cutNbrs G x∩A).card+1≤(cutNbrs G x∩B).card := by
  classical
  let f := Function.update c x (!c x)
  let g := Function.update f l (c x)
  let k := Function.update g z (!g w)
  have hxy : x≠y := fun he=>Finset.disjoint_left.mp hDis hx (he.symm ▸ hy)
  have hlx : l≠x := fun he=>hl (he.symm ▸ mem_union_left _ hx)
  have hly : l≠y := fun he=>hl (he.symm ▸ mem_union_right _ hy)
  have hzx : z≠x := fun he=>hz (he.symm ▸ mem_union_left _ hx)
  have hzy : z≠y := fun he=>hz (he.symm ▸ mem_union_right _ hy)
  have hzw : z≠w := fun he=>hz (he.symm ▸ hw)
  have hlw : l≠w := fun he=>hl (he.symm ▸ hw)
  have hcols : c y= !c x := hB y hy
  have hxl : G.Adj x l := (mem_cutNbrs.mp (show x∈cutNbrs G l by rw [hL]; simp)).symm
  have hyl : G.Adj y l := (mem_cutNbrs.mp (show y∈cutNbrs G l by rw [hL]; simp)).symm
  have hzwA : G.Adj z w := mem_cutNbrs.mp (by rw [hZ]; simp)
  have hNbr {v : V} (hv : G.Adj z v) : v=w := by
    have h := mem_cutNbrs.mpr hv
    rwa [hZ,mem_singleton] at h
  have hU : A∪B∪{l}∪{z}=univ := by
    apply eq_univ_of_forall
    intro v
    rcases hCover v with h|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ h)
    · simp
    · simp
  have hZDis : Disjoint (A∪B∪{l}) ({z}:Finset V) := by
    apply Finset.disjoint_singleton_right.mpr
    simp [hz,hlz.symm]
  have hLDis : Disjoint (A∪B) ({l}:Finset V) :=
    Finset.disjoint_singleton_right.mpr hl
  have hPart (d : V→Bool) : rowCost G d x =
      (∑ v∈A,crossCost G d x v)+(∑ v∈B,crossCost G d x v)+crossCost G d x l+crossCost G d x z := by
    unfold rowCost
    rw [←hU,sum_union hZDis,sum_union hLDis,sum_union hDis,sum_singleton,sum_singleton]
  have hcA : (∑ v∈A,crossCost G c x v)=0 := by
    apply sum_eq_zero
    intro v hv
    simp [crossCost,hA v hv]
  have hcB : (∑ v∈B,crossCost G c x v)=(cutNbrs G x∩B).card := by
    refine Eq.trans ?_ (oddu_adj_sum G x B)
    apply sum_congr rfl
    intro v hv
    simp [crossCost,hB v hv]
  have hfA : (∑ v∈A,crossCost G f x v)=(cutNbrs G x∩A).card := by
    refine Eq.trans ?_ (oddu_adj_sum G x A)
    apply sum_congr rfl
    intro v hv
    by_cases he : v=x
    · subst v
      simp [crossCost]
    · simp [crossCost,f,Function.update_of_ne he,hA v hv]
  have hfB : (∑ v∈B,crossCost G f x v)=0 := by
    apply sum_eq_zero
    intro v hv
    have hne : v≠x := fun he=>Finset.disjoint_left.mp hDis hx (he ▸ hv)
    simp [crossCost,f,Function.update_of_ne hne,hB v hv]
  have hcRow := hPart c
  rw [hcA,hcB,zero_add] at hcRow
  have hfRow := hPart f
  rw [hfA,hfB,add_zero] at hfRow
  have hfL : rowCost G f l=crossCost G f x l+crossCost G f y l := by
    rw [oddu_sum_cross_of_neighbors G f l {x,y} hL,
      sum_insert (by simp [hxy]),sum_singleton,crossCost_symm G f l x,crossCost_symm G f l y]
  have hgL : rowCost G g l=2 := by
    rw [oddu_sum_cross_of_neighbors G g l {x,y} hL,sum_insert (by simp [hxy]),sum_singleton]
    simp [g,f,crossCost,Function.update_of_ne hlx.symm,Function.update_of_ne hly.symm,
      Function.update_of_ne hxy.symm,hcols,hxl.symm,hyl.symm]
  have hkZ : rowCost G k z=1 := by
    rw [oddu_sum_cross_of_neighbors G k z {w} hZ,sum_singleton]
    simp [k,crossCost,Function.update_of_ne hzw.symm,hzwA]
  have hgZ : rowCost G g z=crossCost G g z w := by
    rw [oddu_sum_cross_of_neighbors G g z {w} hZ,sum_singleton]
  have hyL : crossCost G f y l=crossCost G c y l := by
    simp [f,crossCost,Function.update_of_ne hxy.symm,Function.update_of_ne hlx]
  have hcL : crossCost G c x l+crossCost G c y l=1 := by
    simp [crossCost,hcols,hxl,hyl]
    cases c x <;> cases c l <;> decide
  have hLeaf : crossCost G c x z+rowCost G g z≤crossCost G f x z+1 := by
    by_cases he : w=x
    · subst w
      rw [hgZ,crossCost_symm G g z x]
      have hEq : crossCost G g x z=crossCost G f x z := by
        simp [g,crossCost,Function.update_of_ne hlx.symm,Function.update_of_ne hlz.symm]
      rw [hEq]
      have h := oddu_cross_small G c x z
      omega
    · have hNo : ¬G.Adj x z := fun h=>he (hNbr h.symm).symm
      simpa [crossCost,hNo,hgZ] using (oddu_cross_small G g z w)
  have h1 := oddu_update_balance G c x (!c x)
  have h2 := oddu_update_balance G f l (c x)
  have h3 := oddu_update_balance G g z (!g w)
  change cutScore G f+2*rowCost G c x=cutScore G c+2*rowCost G f x at h1
  change cutScore G g+2*rowCost G f l=cutScore G f+2*rowCost G g l at h2
  change cutScore G k+2*rowCost G g z=cutScore G g+2*rowCost G k z at h3
  have hMax' := hMax k
  omega

#print axioms oddu_close_oddu_split_low_support_strict_high_balance
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem oddu_close_oddu_both_clean_split_support_matching_budget
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31) (c : V→Bool)
    (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q, 3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q), 3≤((cutNbrs G b)\highSide G c (!q)).card) :
    let A := highSide G c q
    let B := highSide G c (!q)
    let k := (adjacentPairFamily G B).card
    let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
    k≤6 ∧ 2*k+E.card≤16 ∧
      ∃ l x y : V, lowTwo G={l} ∧ x∈A ∧ y∈B ∧ cutNbrs G l={x,y} ∧
        2≤(cutNbrs G x∩A).card ∧ (cutNbrs G x∩A).card+1≤(cutNbrs G x∩B).card ∧
        2*k+(cutNbrs G x∩B).card≤15 := by
  classical
  dsimp only
  let A := highSide G c q
  let B := highSide G c (!q)
  let K := adjacentPairFamily G B
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let H := highVertices G
  change K.card≤6 ∧ 2*K.card+E.card≤16 ∧ _
  have hAB : A∪B=H := highSides_union G c q
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hBC : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    change A.card=16 at hBig
    omega
  obtain ⟨l,x,y,hLow,hx,hy,_,hL,hxBranch⟩ :=
    t33lo_both_clean_split_support_is_internal_branching G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  change 2≤(cutNbrs G x∩A).card at hxBranch
  have hl : l∈lowTwo G := by simp [hLow]
  have hxH := (highSide_mem.mp hx).1
  have hxColor := (highSide_mem.mp hx).2
  obtain ⟨hZero,_,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,hw,_,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hlH : l∉H := by
    intro h
    have h1 := mem_lowTwo.mp hl
    have h2 := mem_highVertices.mp h
    omega
  have hzH : z∉H := by
    intro h
    have h2 := mem_highVertices.mp h
    rw [hZ,card_singleton] at h2
    omega
  have hlz : l≠z := by
    intro he
    have h1 := mem_lowTwo.mp hl
    rw [he,hZ,card_singleton] at h1
    omega
  have hCover (v : V) : v∈A∪B ∨ v=l ∨ v=z := by
    rw [hAB]
    rcases hCover0 v with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [hLow] using h))
    · exact Or.inr (Or.inr h)
  have hStrict := oddu_close_oddu_split_low_support_strict_high_balance G c hMax A B hDis hx hy
    (fun a ha=>(highSide_mem.mp ha).2.trans hxColor.symm)
    (fun b hb=>(highSide_mem.mp hb).2.trans (by rw [hxColor]))
    (by rwa [hAB]) (by rwa [hAB]) hlz (by rwa [hAB]) hCover hL hZ
  let B' := B\cutNbrs G x
  have hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1 :=
    fun b hb=>t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  have hXM {b v : V} (hb : b∈B) (hv : v∈B) (hAdj : G.Adj b v) : b∈B' := by
    refine mem_sdiff.mpr ⟨hb,?_⟩
    intro hbx
    exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
      hb hv (mem_cutNbrs.mp hbx).symm hAdj (fun b hb _=>hCleanA b hb)
  have hSub : K⊆oddEdgePairs G B' := by
    intro P hP
    obtain ⟨b,v,hb,hv,hbv,rfl⟩ := (odd_mem_edgePairs G B P).mp hP
    exact (odd_mem_edgePairs G B' _).mpr ⟨b,v,hXM hb hv hbv,hXM hv hb hbv.symm,hbv,rfl⟩
  have hDeg : ∀ b∈B',(cutNbrs G b∩B').card≤1 := by
    intro b hb
    exact (card_le_card (inter_subset_inter (Subset.rfl) sdiff_subset)).trans
      (hBM b (mem_sdiff.mp hb).1)
  have hhalf := odd_degree_one_edges_double_card_le G B' hDeg
  have hKS : 2*K.card≤B'.card := (Nat.mul_le_mul_left 2 (card_le_card hSub)).trans hhalf
  have hPart := card_sdiff_add_card_inter B (cutNbrs G x)
  rw [inter_comm B] at hPart
  change B'.card+(cutNbrs G x∩B).card=B.card at hPart
  have hKcross : 2*K.card+(cutNbrs G x∩B).card≤15 := by omega
  obtain ⟨l',x',y',hLow',hx',hy',_,hL',_,hUnique⟩ :=
    t33lo_both_clean_split_branching_constraints G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hll : l'=l := by
    have hh : l'∈lowTwo G := by simp [hLow']
    simpa [hLow] using hh
  subst l'
  have hxEq : x'=x := by
    have hm : x'∈cutNbrs G l := by rw [hL']; simp
    rw [hL] at hm
    rcases mem_insert.mp hm with h|h
    · exact h
    · have he := mem_singleton.mp h
      exact False.elim (Finset.disjoint_left.mp hDis hx' (he.symm ▸ hy))
  subst x'
  have hxE : x∈E := mem_filter.mpr ⟨hx,hxBranch⟩
  have hMiss : ((E\cutNbrs G x).erase x).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have hProp {a : V} (ha : a∈(E\cutNbrs G x).erase x) :
        a∈({u : V | u∈highSide G c q ∧
          u≠x ∧ ¬G.Adj x u ∧ 2≤(cutNbrs G u∩highSide G c q).card}:Set V) := by
      obtain ⟨hne,he⟩ := mem_erase.mp ha
      obtain ⟨hE,hN⟩ := mem_sdiff.mp he
      obtain ⟨hA,hBranch⟩ := mem_filter.mp hE
      exact ⟨hA,hne,fun h=>hN (mem_cutNbrs.mpr h),hBranch⟩
    exact hUnique (hProp hu) (hProp hv)
  have hEC : E.card≤(cutNbrs G x∩A).card+2 := by
    have hxN : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
    have h := card_sdiff_add_card_inter E (cutNbrs G x)
    have he := card_erase_of_mem hxN
    have hi : (E∩cutNbrs G x).card≤(cutNbrs G x∩A).card := by
      rw [inter_comm E]
      exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
    omega
  exact ⟨by omega,by omega,l,x,y,hLow,hx,hy,hL,hxBranch,hStrict,hKcross⟩

#print axioms oddu_close_oddu_both_clean_split_support_matching_budget
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33lo_tri_restricted_subset (G : SimpleGraph V) (H : Finset V)
    {x : V} {T : Finset V} (hT : T∈triangleFamily (highRestrictionGraph G H) x) : T⊆H := by
  classical
  obtain ⟨hC,_⟩ := mem_triangleFamily.mp hT
  intro y hy
  have hTwo : 1<(T.erase y).card := by rw [card_erase_of_mem hy,hC.card_eq]; decide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(T.erase y).card by omega)
  exact (hC.isClique hy (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm).2.1

private theorem t33lo_restricted_cut_inter (G : SimpleGraph V) (H A : Finset V)
    (x : V) (hx : x∈H) (hAH : A⊆H) :
    cutNbrs (highRestrictionGraph G H) x ∩ A = cutNbrs G x ∩ A := by
  classical
  ext v
  rw [mem_inter,mem_inter,mem_cutNbrs,mem_cutNbrs]
  change (G.Adj x v ∧ x∈H ∧ v∈H) ∧ v∈A ↔ _
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx,hAH h.2⟩,h.2⟩⟩

private theorem t33lo_restricted_common_inter (G : SimpleGraph V) (H B : Finset V)
    (x a : V) (hx : x∈H) (ha : a∈H) (hBH : B⊆H) :
    (cutNbrs (highRestrictionGraph G H) x ∩ cutNbrs (highRestrictionGraph G H) a) ∩ B =
    (cutNbrs G x ∩ cutNbrs G a) ∩ B := by
  classical
  rw [inter_right_comm,t33lo_restricted_cut_inter G H B x hx hBH,inter_assoc,
    inter_comm B,t33lo_restricted_cut_inter G H B a ha hBH,←inter_assoc]

omit [Fintype V] in
private theorem t33lo_adjacentPairs_restricted (G : SimpleGraph V) (H S : Finset V)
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


private theorem t33lo_triangle_local_bound (G : SimpleGraph V) (A B : Finset V)
    (v : V) (hv : v ∈ A) (k : ℕ)
    (hDeg : (cutNbrs G v ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj v a → ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G v ≤ (adjacentPairFamily G B).card + k +
      ∑ z ∈ (cutNbrs G v \ (A ∪ B)), ((cutNbrs G z).card - 1) := by
  classical
  let H := A ∪ B
  let J := highRestrictionGraph G H
  have hvH : v ∈ H := mem_union_left _ hv
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT => (erase_subset _ _).trans (t33lo_tri_restricted_subset G H hT))
    (by rw [t33lo_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33lo_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33lo_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right)] at hGeom
  have hEdge : adjacentPairFamily G (cutNbrs J v ∩ B) ⊆ adjacentPairFamily G B := by
    intro P hP
    obtain ⟨hP0,hPC⟩ := mem_filter.mp hP
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hP0
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSub.trans inter_subset_right,hCard⟩,hPC⟩
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right
    (hGeom.trans (Nat.add_le_add_right (card_le_card hEdge) k)) _)

private theorem t33lo_triangle_low_sum_bound (G : SimpleGraph V) (H : Finset V)
    {l z w : V} (hl : l ∈ lowTwo G) (hZ : cutNbrs G z = {w})
    (hCover : ∀ a, a ∈ H ∨ a = l ∨ a = z) (v : V) (k : ℕ)
    (hW : l ∈ cutNbrs G v → 1 ≤ k) :
    (∑ a ∈ (cutNbrs G v \ H), ((cutNbrs G a).card - 1)) ≤ k := by
  classical
  let S := cutNbrs G v \ H
  have hZ0 : (cutNbrs G z).card - 1 = 0 := by simp [hZ]
  have hL1 : (cutNbrs G l).card - 1 = 1 := by rw [mem_lowTwo.mp hl]
  by_cases hL : l ∈ S
  · have hSub : S.erase l ⊆ ({z} : Finset V) := by
      intro a ha
      have hh := mem_erase.mp ha
      obtain h | h | h := hCover a
      · exact False.elim ((mem_sdiff.mp hh.2).2 h)
      · exact False.elim (hh.1 h)
      · exact mem_singleton.mpr h
    have h0 : (∑ a ∈ S.erase l, ((cutNbrs G a).card - 1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      rw [mem_singleton.mp (hSub ha),hZ0]
    change (∑ a ∈ S, ((cutNbrs G a).card - 1)) ≤ k
    rw [←sum_erase_add _ _ hL,h0,hL1,Nat.zero_add]
    exact hW (mem_sdiff.mp hL).1
  · change (∑ a ∈ S, ((cutNbrs G a).card - 1)) ≤ k
    have h0 : (∑ a ∈ S, ((cutNbrs G a).card - 1)) = 0 := by
      apply sum_eq_zero
      intro a ha
      obtain h | h | h := hCover a
      · exact False.elim ((mem_sdiff.mp ha).2 h)
      · exact False.elim (hL (h ▸ ha))
      · rw [h,hZ0]
    omega

private theorem t33lo_triangle_exact_opposite (G : SimpleGraph V) (A B : Finset V)
    (v : V) (hv : v ∈ A) (k : ℕ)
    (hDeg : (cutNbrs G v ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj v a → ((cutNbrs G v ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G v ≤ (adjacentPairFamily G (cutNbrs G v ∩ B)).card + k +
      ∑ z ∈ (cutNbrs G v \ (A ∪ B)), ((cutNbrs G z).card - 1) := by
  classical
  let H := A ∪ B
  let J := highRestrictionGraph G H
  have hvH : v ∈ H := mem_union_left _ hv
  have hLoss := triangleCount_le_restricted_add G H v hvH
  have hGeom := triangleCount_le_pairs_add_of_common_bound J A B v k
    (fun T hT => (erase_subset _ _).trans (t33lo_tri_restricted_subset G H hT))
    (by rw [t33lo_restricted_cut_inter G H A v hvH subset_union_left]; exact hDeg)
    (fun a ha hAdj => by
      rw [t33lo_restricted_common_inter G H B v a hvH (mem_union_left _ ha) subset_union_right]
      exact hCommon a ha hAdj.1)
  change triangleCount J v ≤ (adjacentPairFamily J (cutNbrs J v ∩ B)).card + k at hGeom
  rw [t33lo_adjacentPairs_restricted G H _ (inter_subset_right.trans subset_union_right),
    t33lo_restricted_cut_inter G H B v hvH subset_union_right] at hGeom
  change triangleCount G v ≤ triangleCount J v + _ at hLoss
  exact hLoss.trans (Nat.add_le_add_right hGeom _)


omit [Fintype V] in
private theorem oddu_pairs_mono (G : SimpleGraph V) {U W : Finset V} (h : U⊆W) :
    adjacentPairFamily G U⊆adjacentPairFamily G W := by
  intro P hp
  obtain ⟨a,b,ha,hb,hab,he⟩ := (odd_mem_edgePairs G U _).mp hp
  exact (odd_mem_edgePairs G W _).mpr ⟨a,b,h ha,h hb,hab,he⟩

private theorem oddu_card_match_endpoints (G : SimpleGraph V) (B : Finset V)
    (hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1) :
    (by classical exact (B.filter (fun b=>0<(cutNbrs G b∩B).card)).card)=
      2*(adjacentPairFamily G B).card := by
  classical
  let K := adjacentPairFamily G B
  let M := B.filter (fun b=>0<(cutNbrs G b∩B).card)
  change M.card=2*K.card
  have hOther (P : Finset V) (h : P∈K) (b : V) (hb : b∈P) :
      ∃ v∈cutNbrs G b∩B,b∈B ∧ P={b,v} := by
    obtain ⟨x,y,hx,hy,hxy,he⟩ := (odd_mem_edgePairs G B P).mp h
    have h := he ▸ hb
    rcases (by simpa only [mem_insert,mem_singleton] using h : b=x ∨ b=y) with rfl|rfl
    · exact ⟨y,mem_inter.mpr ⟨mem_cutNbrs.mpr hxy,hy⟩,hx,he⟩
    · exact ⟨x,mem_inter.mpr ⟨mem_cutNbrs.mpr hxy.symm,hx⟩,hy,he.trans (pair_comm _ _)⟩
  have hp : (K : Set (Finset V)).PairwiseDisjoint id := by
    intro P hP Q hQ hn
    apply Finset.disjoint_left.mpr
    intro b hb hd
    obtain ⟨v,hv,hB,he⟩ := hOther P hP b hb
    obtain ⟨w,hw,_,hf⟩ := hOther Q hQ b hd
    have h := card_le_one.mp (hBM b hB) v hv w hw
    exact hn (he.trans ((h ▸ hf).symm))
  have hU : K.biUnion id=M := by
    ext b
    constructor
    · intro h
      obtain ⟨P,hP,hb⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,hbB,_⟩ := hOther P hP b hb
      exact mem_filter.mpr ⟨hbB,card_pos.mpr ⟨v,hv⟩⟩
    · intro h
      obtain ⟨hb,hc⟩ := mem_filter.mp h
      obtain ⟨v,hv⟩ := card_pos.mp hc
      obtain ⟨hvN,hvB⟩ := mem_inter.mp hv
      exact mem_biUnion.mpr ⟨{b,v},(odd_mem_edgePairs G B _).mpr
        ⟨b,v,hb,hvB,mem_cutNbrs.mp hvN,rfl⟩,mem_insert_self _ _⟩
  rw [←hU,card_biUnion hp]
  change (∑ P∈K,P.card)=2*K.card
  calc
    _ = ∑ P∈K,2 := sum_congr rfl (fun P hP=>(mem_powersetCard.mp (mem_filter.mp hP).1).2)
    _ = _ := by simp [Nat.mul_comm]

private theorem oddu_triangle_choose_le (G : SimpleGraph V) (v : V) (k : ℕ)
    (h : (cutNbrs G v).card≤k) : triangleCount G v≤k.choose 2 := by
  have he := card_le_card (incidentPairImage_sub G v)
  rw [incidentPairImage_card,card_powersetCard] at he
  exact he.trans (Nat.choose_le_choose 2 h)

private theorem oddu_charge_edges_erase (G : SimpleGraph V) (A : Finset V) {x : V} (hx : x∈A) :
    (adjacentPairFamily G (A.erase x)).card+(cutNbrs G x∩A).card=
      (adjacentPairFamily G A).card := by
  classical
  have hDis : Disjoint ({x}:Finset V) (A.erase x) :=
    Finset.disjoint_singleton_left.mpr (notMem_erase _ _)
  have h := odd_edgePairs_card_union G {x} (A.erase x) hDis
  have hSing : (oddEdgePairs G ({x}:Finset V)).card=0 := by
    have h := odd_edgePairs_card_le_choose G ({x}:Finset V)
    simpa using h
  have hN : cutNbrs G x∩A.erase x = cutNbrs G x∩A := by
    ext v
    constructor
    · intro hv 
      exact mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_of_mem_erase (mem_inter.mp hv).2⟩
    · intro hv
      exact mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_erase.mpr
        ⟨(mem_cutNbrs.mp (mem_inter.mp hv).1).ne.symm,(mem_inter.mp hv).2⟩⟩
  have hUnion : ({x}:Finset V)∪A.erase x=A := by rw [singleton_union,insert_erase hx]
  rw [hUnion,hSing,sum_singleton,hN,zero_add] at h
  exact h.symm

private theorem oddu_omission_pair_blocker (G : SimpleGraph V) (A : Finset V)
    (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hClean : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    {r b d : V} (hr : r∈A) (hb : b∉A) (hd : d∉A) (hbd : b≠d)
    (hB : 2≤((cutNbrs G b)\(A.erase r∪{b,d})).card)
    (hD : 2≤((cutNbrs G d)\(A.erase r∪{b,d})).card) :
    ∃ a∈A, ((cutNbrs G a)\A).card=3 ∧ G.Adj a b ∧ G.Adj a d := by
  classical
  by_contra! hNo
  let R : Finset V := {b,d}
  let S := A.erase r∪R
  have hDis : Disjoint (A.erase r) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hvA := mem_of_mem_erase hv
    simp only [R,mem_insert,mem_singleton] at hv'
    exact hv'.elim (fun h=>hb (h ▸ hvA)) (fun h=>hd (h ▸ hvA))
  have hC : S.card=((countSet G).card+1)/2 := by
    have hP := card_pos.mpr (show A.Nonempty from ⟨r,hr⟩)
    change (A.erase r∪R).card=_
    rw [card_union_of_disjoint hDis,card_erase_of_mem hr,show R.card=2 from card_pair hbd]
    omega
  apply hF
  refine ⟨S,?_,hC.ge⟩
  intro a ha
  have haF : 2≤((cutNbrs G a)\S).card := by
    rcases mem_union.mp ha with h|h
    · have haA := mem_of_mem_erase h
      let N := cutNbrs G a\A
      have hM : 3≤N.card := hClean a haA
      have hCard := card_sdiff_add_card_inter N R
      have hLoss : (N∩R).card≤2 := (card_le_card inter_subset_right).trans_eq (card_pair hbd)
      have hBad : (N∩R).card=2 → N.card=3 → False := by
        intro he hN
        have hEq : N∩R=R := eq_of_subset_of_card_le inter_subset_right (by rw [he,show R.card=2 from card_pair hbd])
        have hbN : b∈N∩R := by rw [hEq]; simp [R]
        have hdN : d∈N∩R := by rw [hEq]; simp [R]
        exact hNo a haA hN (mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hbN).1).1)
          (mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hdN).1).1)
      have hKeep : 2≤(N\R).card := by
        by_contra! h
        exact hBad (by omega) (by omega)
      apply hKeep.trans
      apply card_le_card
      intro v hv
      obtain ⟨hvN,hvR⟩ := mem_sdiff.mp hv
      obtain ⟨hvG,hvA⟩ := mem_sdiff.mp hvN
      exact mem_sdiff.mpr ⟨hvG,fun h=>(mem_union.mp h).elim
        (fun h=>hvA (mem_of_mem_erase h)) hvR⟩
    · simp only [R,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hB
      · exact hD
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp haF
  exact ⟨u,v,(mem_sdiff.mp hu).2,(mem_sdiff.mp hv).2,hne,
    mem_cutNbrs.mp (mem_sdiff.mp hu).1,mem_cutNbrs.mp (mem_sdiff.mp hv).1⟩

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem oddu_omission_pair_blocker_erase (G : SimpleGraph V) (A : Finset V)
    (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hClean : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    {r b d : V} (hr : r∈A) (hb : b∉A) (hd : d∉A) (hbd : b≠d)
    (hB : 2≤((cutNbrs G b)\(A.erase r∪{b,d})).card)
    (hD : 2≤((cutNbrs G d)\(A.erase r∪{b,d})).card) :
    ∃ a∈A.erase r, ((cutNbrs G a)\A).card=3 ∧ G.Adj a b ∧ G.Adj a d := by
  classical
  by_contra! hNo
  let R : Finset V := {b,d}
  let S := A.erase r∪R
  have hDis : Disjoint (A.erase r) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hvA := mem_of_mem_erase hv
    simp only [R,mem_insert,mem_singleton] at hv'
    exact hv'.elim (fun h=>hb (h ▸ hvA)) (fun h=>hd (h ▸ hvA))
  have hC : S.card=((countSet G).card+1)/2 := by
    have hP := card_pos.mpr (show A.Nonempty from ⟨r,hr⟩)
    change (A.erase r∪R).card=_
    rw [card_union_of_disjoint hDis,card_erase_of_mem hr,show R.card=2 from card_pair hbd]
    omega
  apply hF
  refine ⟨S,?_,hC.ge⟩
  intro a ha
  have haF : 2≤((cutNbrs G a)\S).card := by
    rcases mem_union.mp ha with h|h
    · have haA := mem_of_mem_erase h
      let N := cutNbrs G a\A
      have hM : 3≤N.card := hClean a haA
      have hCard := card_sdiff_add_card_inter N R
      have hLoss : (N∩R).card≤2 := (card_le_card inter_subset_right).trans_eq (card_pair hbd)
      have hBad : (N∩R).card=2 → N.card=3 → False := by
        intro he hN
        have hEq : N∩R=R := eq_of_subset_of_card_le inter_subset_right (by rw [he,show R.card=2 from card_pair hbd])
        have hbN : b∈N∩R := by rw [hEq]; simp [R]
        have hdN : d∈N∩R := by rw [hEq]; simp [R]
        exact hNo a h hN (mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hbN).1).1)
          (mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hdN).1).1)
      have hKeep : 2≤(N\R).card := by
        by_contra! h
        exact hBad (by omega) (by omega)
      apply hKeep.trans
      apply card_le_card
      intro v hv
      obtain ⟨hvN,hvR⟩ := mem_sdiff.mp hv
      obtain ⟨hvG,hvA⟩ := mem_sdiff.mp hvN
      exact mem_sdiff.mpr ⟨hvG,fun h=>(mem_union.mp h).elim
        (fun h=>hvA (mem_of_mem_erase h)) hvR⟩
    · simp only [R,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hB
      · exact hD
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp haF
  exact ⟨u,v,(mem_sdiff.mp hu).2,(mem_sdiff.mp hv).2,hne,
    mem_cutNbrs.mp (mem_sdiff.mp hu).1,mem_cutNbrs.mp (mem_sdiff.mp hv).1⟩


private theorem oddu_incidence_budget
    {U W : Type*} [DecidableEq U] [DecidableEq W]
    (P : Finset U) (R : Finset W) (adj : U→W→Prop) [DecidableRel adj]
    (k : ℕ) (hRows : ∀ a∈P,(R.filter (adj a)).card≤k)
    (hCols : ∀ r∈R,2≤(P.filter (fun a=>adj a r)).card) :
    2*R.card≤k*P.card := by
  have hX : (∑ r∈R,(P.filter (fun a=>adj a r)).card)=∑ a∈P,(R.filter (adj a)).card := by
    calc
      _ = ∑ r∈R,∑ a∈P,if adj a r then 1 else 0 := by
        apply sum_congr rfl
        intro r _
        rw [←sum_filter]
        simp
      _ = ∑ a∈P,∑ r∈R,if adj a r then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro a _
        rw [←sum_filter]
        simp
  calc
    _ = ∑ r∈R,2 := by simp [Nat.mul_comm]
    _ ≤ ∑ r∈R,(P.filter (fun a=>adj a r)).card := sum_le_sum hCols
    _ = _ := hX
    _ ≤ ∑ a∈P,k := sum_le_sum hRows
    _ = _ := by simp [Nat.mul_comm]

private theorem oddu_bipartite_cap {m n : ℕ} (h : m+n≤3) : m*n≤2 := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 := by omega
  rcases hm with rfl|rfl|rfl|rfl <;> simp_all <;> omega

private theorem oddu_tripartite_cap {m n p : ℕ} (h : m+n+p≤3) : m*n+m*p+n*p≤3 := by
  have hs : m=0 ∨ n=0 ∨ p=0 ∨ (m=1 ∧ n=1 ∧ p=1) := by omega
  rcases hs with rfl|rfl|rfl|⟨rfl,rfl,rfl⟩
  · simpa using (oddu_bipartite_cap (m:=n) (n:=p) (by omega)).trans (show 2≤3 by decide)
  · simpa using (oddu_bipartite_cap (m:=m) (n:=p) (by omega)).trans (show 2≤3 by decide)
  · simpa using (oddu_bipartite_cap (m:=m) (n:=n) (by omega)).trans (show 2≤3 by decide)
  · decide

private theorem oddu_product_filter_count (G : SimpleGraph V) (a : V) (L R : Finset V) :
    (by classical exact ((L.product R).filter (fun p=>G.Adj a p.1 ∧ G.Adj a p.2)).card)=
        (cutNbrs G a∩L).card*(cutNbrs G a∩R).card := by
  classical
  have hEq : (L.product R).filter (fun p=>G.Adj a p.1 ∧ G.Adj a p.2)=
      (cutNbrs G a∩L).product (cutNbrs G a∩R) := by
    ext p
    constructor
    · intro h
      obtain ⟨hp,h1,h2⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨mem_inter.mpr ⟨mem_cutNbrs.mpr h1,(mem_product.mp hp).1⟩,
        mem_inter.mpr ⟨mem_cutNbrs.mpr h2,(mem_product.mp hp).2⟩⟩
    · intro h
      obtain ⟨hp,hq⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hp).2,(mem_inter.mp hq).2⟩,
        mem_cutNbrs.mp (mem_inter.mp hp).1,mem_cutNbrs.mp (mem_inter.mp hq).1⟩
  rw [hEq]
  exact Finset.card_product _ _

private theorem oddu_product_rows_cap (G : SimpleGraph V) (a : V) (L R A : Finset V)
    (hDis : Disjoint L R) (hL : Disjoint L A) (hR : Disjoint R A)
    (h3 : (cutNbrs G a\A).card≤3) :
    (by classical exact ((L.product R).filter (fun p=>G.Adj a p.1 ∧ G.Adj a p.2)).card)≤2 := by
  rw [oddu_product_filter_count]
  apply oddu_bipartite_cap
  have hS : (cutNbrs G a∩L)∪(cutNbrs G a∩R)⊆cutNbrs G a\A := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun hvA=>Finset.disjoint_left.mp hL (mem_inter.mp h).2 hvA⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun hvA=>Finset.disjoint_left.mp hR (mem_inter.mp h).2 hvA⟩
  have h := (card_le_card hS).trans h3
  rwa [card_union_of_disjoint (hDis.mono inter_subset_right inter_subset_right)] at h

private theorem oddu_tripartite_demand_cap (G : SimpleGraph V) (a : V) (L R S A : Finset V)
    (hLR : Disjoint L R) (hLS : Disjoint L S) (hRS : Disjoint R S)
    (hLA : Disjoint L A) (hRA : Disjoint R A) (hSA : Disjoint S A)
    (h3 : (cutNbrs G a\A).card≤3) :
    (by classical exact (((L.product R)∪(L.product S)∪(R.product S)).filter
      (fun p=>G.Adj a p.1 ∧ G.Adj a p.2)).card)≤3 := by
  classical
  rw [filter_union,filter_union]
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  rw [oddu_product_filter_count,oddu_product_filter_count,oddu_product_filter_count]
  apply oddu_tripartite_cap
  have hS' : (cutNbrs G a∩L)∪(cutNbrs G a∩R)∪(cutNbrs G a∩S)⊆cutNbrs G a\A := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun hvA=>Finset.disjoint_left.mp hLA (mem_inter.mp h).2 hvA⟩
      · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun hvA=>Finset.disjoint_left.mp hRA (mem_inter.mp h).2 hvA⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun hvA=>Finset.disjoint_left.mp hSA (mem_inter.mp h).2 hvA⟩
  have hD : Disjoint ((cutNbrs G a∩L)∪(cutNbrs G a∩R)) (cutNbrs G a∩S) :=
    disjoint_union_left.mpr ⟨hLS.mono inter_subset_right inter_subset_right,
      hRS.mono inter_subset_right inter_subset_right⟩
  have h := (card_le_card hS').trans h3
  rwa [card_union_of_disjoint hD,card_union_of_disjoint (hLR.mono inter_subset_right inter_subset_right)] at h

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem oddu_high_count_lower (r : ℕ) (τ : V→ℕ) (H E M : Finset V)
    (hH : H.card=31) (hMin : ∀ v∈H,2≤τ v) (hInj : Set.InjOn τ (↑H : Set V))
    (hOut : ∀ v∈H, v∉E → v∉M → τ v<r) :
    (by classical exact (M.filter (fun v=>r≤τ v)).card) + E.card+(r-2)≥31 := by
  classical
  let Good := M.filter (fun v=>r≤τ v)
  let Low := H.filter (fun v=>τ v<r)
  have hS : H ⊆ Low∪E∪Good := by
    intro v hv
    by_cases hl : τ v<r
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,hl⟩))
    · by_cases he : v∈E
      · exact mem_union_left _ (mem_union_right _ he)
      · have hm : v∈M := by by_contra h; exact hl (hOut v hv he h)
        exact mem_union_right _ (mem_filter.mpr ⟨hm,by omega⟩)
  have hLC : Low.card≤r-2 := by
    have hSub : Low.image τ ⊆ Ico 2 r := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨hvH,hvr⟩ := mem_filter.mp hv
      exact mem_Ico.mpr ⟨hMin v hvH,hvr⟩
    have h := card_le_card hSub
    rwa [card_image_of_injOn (hInj.mono (filter_subset _ _)),Nat.card_Ico] at h
  have hC := (card_le_card hS).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  change Good.card+E.card+(r-2)≥31
  omega

omit [Fintype V] in
private theorem oddu_choose_match_disjoint (G : SimpleGraph V) (M : Finset V)
    (hMate : ∀ b∈M,∃ d∈M,G.Adj b d) (F : Finset V)
    (hF : ∀ b∈F, ∀ d∈M,G.Adj b d → d∈F)
    (T : Finset V) (hT : T⊆M) (hC : F.card<T.card) :
    ∃ b∈T,∃ d∈M,G.Adj b d ∧ Disjoint ({b,d}:Finset V) F := by
  classical
  have hPick : ∃ b∈T,b∉F := by
    by_contra! h
    have hh := card_le_card h
    omega
  obtain ⟨b,hb,hbF⟩ := hPick
  obtain ⟨d,hd,hbd⟩ := hMate b (hT hb)
  exact ⟨b,hb,d,hd,hbd,Finset.disjoint_left.mpr (by
    intro v hv hvF
    rcases mem_insert.mp hv with he|hv
    · exact hbF (he ▸ hvF)
    · have he := mem_singleton.mp hv
      exact hbF (hF d (he ▸ hvF) b (hT hb) hbd.symm))⟩

private theorem oddu_pair_closed (G : SimpleGraph V) (B M : Finset V)
    (hMB : M⊆B) (hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1)
    {b d : V} (hb : b∈M) (hd : d∈M) (hbd : G.Adj b d) :
    ∀ v∈({b,d}:Finset V), ∀ w∈M,G.Adj v w → w∈({b,d}:Finset V) := by
  intro v hv w hw h
  rcases mem_insert.mp hv with hv|hv
  · subst v
    have he := card_le_one.mp (hBM b (hMB hb)) w (mem_inter.mpr ⟨mem_cutNbrs.mpr h,hMB hw⟩)
      d (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd,hMB hd⟩)
    exact mem_insert_of_mem (mem_singleton.mpr he)
  · have hv' := mem_singleton.mp hv
    subst v
    have he := card_le_one.mp (hBM d (hMB hd)) w (mem_inter.mpr ⟨mem_cutNbrs.mpr h,hMB hw⟩)
      b (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd.symm,hMB hb⟩)
    exact mem_insert.mpr (Or.inl he)

private theorem oddu_three_matched_pairs_of_thresholds
    (G : SimpleGraph V) (B M : Finset V) (hMB : M⊆B)
    (hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1)
    (hMate : ∀ b∈M,∃ d∈M,G.Adj b d)
    (T₁ T₂ T₃ : Finset V) (hT₁ : T₁⊆M) (hT₂ : T₂⊆M) (hT₃ : T₃⊆M)
    (hC₁ : 1≤T₁.card) (hC₂ : 3≤T₂.card) (hC₃ : 5≤T₃.card) :
    ∃ b₁∈T₁,∃ d₁∈M,∃ b₂∈T₂,∃ d₂∈M,∃ b₃∈T₃,∃ d₃∈M,
      G.Adj b₁ d₁ ∧ G.Adj b₂ d₂ ∧ G.Adj b₃ d₃ ∧
      Disjoint ({b₁,d₁}:Finset V) {b₂,d₂} ∧
      Disjoint ({b₁,d₁}:Finset V) {b₃,d₃} ∧
      Disjoint ({b₂,d₂}:Finset V) {b₃,d₃} := by
  classical
  obtain ⟨b₁,hb₁⟩ := card_pos.mp hC₁
  obtain ⟨d₁,hd₁,hbd₁⟩ := hMate b₁ (hT₁ hb₁)
  let F₁ : Finset V := {b₁,d₁}
  have hF₁ : ∀ v∈F₁, ∀ w∈M,G.Adj v w → w∈F₁ :=
    oddu_pair_closed G B M hMB hBM (hT₁ hb₁) hd₁ hbd₁
  have hF₁C : F₁.card=2 := card_pair hbd₁.ne
  obtain ⟨b₂,hb₂,d₂,hd₂,hbd₂,h₂₁⟩ := oddu_choose_match_disjoint G M hMate
    F₁ hF₁ T₂ hT₂ (by omega)
  let F₂ : Finset V := {b₂,d₂}
  have hF₂ : ∀ v∈F₂, ∀ w∈M,G.Adj v w → w∈F₂ :=
    oddu_pair_closed G B M hMB hBM (hT₂ hb₂) hd₂ hbd₂
  have hF₂C : F₂.card=2 := card_pair hbd₂.ne
  have hF₁₂ : ∀ v∈F₁∪F₂, ∀ w∈M,G.Adj v w → w∈F₁∪F₂ := by
    intro v hv w hw h
    exact (mem_union.mp hv).elim (fun hv=>mem_union_left _ (hF₁ v hv w hw h))
      (fun hv=>mem_union_right _ (hF₂ v hv w hw h))
  have hF₁₂C := card_union_le F₁ F₂
  obtain ⟨b₃,hb₃,d₃,hd₃,hbd₃,h₃⟩ := oddu_choose_match_disjoint G M hMate
    (F₁∪F₂) hF₁₂ T₃ hT₃ (by omega)
  exact ⟨b₁,hb₁,d₁,hd₁,b₂,hb₂,d₂,hd₂,b₃,hb₃,d₃,hd₃,hbd₁,hbd₂,hbd₃,
    h₂₁.symm,h₃.symm.mono subset_union_left Subset.rfl,
    h₃.symm.mono subset_union_right Subset.rfl⟩

omit [Fintype V] in
private theorem oddu_demand_three_card {L R S : Finset V}
    (hL : L.card=2) (hR : R.card=2) (hS : S.card=2)
    (hLR : Disjoint L R) (hRS : Disjoint R S) :
    ((L.product R)∪(L.product S)∪(R.product S)).card=12 := by
  have h1 : Disjoint (L.product R) (L.product S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp hRS (mem_product.mp hp).2 (mem_product.mp hq).2
  have h2 : Disjoint ((L.product R)∪(L.product S)) (R.product S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp hLR
      ((mem_union.mp hp).elim (fun h=>(mem_product.mp h).1) (fun h=>(mem_product.mp h).1))
      (mem_product.mp hq).1
  have h1C : (L.product R).card=L.card*R.card := Finset.card_product _ _
  have h2C : (L.product S).card=L.card*S.card := Finset.card_product _ _
  have h3C : (R.product S).card=R.card*S.card := Finset.card_product _ _
  rw [card_union_of_disjoint h2,card_union_of_disjoint h1,h1C,h2C,h3C,hL,hR,hS]

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem oddu_two_omission_pair_blockers (G : SimpleGraph V) (A B : Finset V)
    (hDis : Disjoint A B) (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hClean : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    {b d e f v : V} (hb : b∈B) (hd : d∈B) (he : e∈B) (hf : f∈B)
    (hbe : G.Adj b e) (hdf : G.Adj d f) (hbd : b≠d)
    (hed : e≠d) (hfb : f≠b)
    (hv : v∈A) (hbv : G.Adj b v) (hdv : G.Adj d v) :
    (by classical exact ((A.filter (fun a=>((cutNbrs G a)\A).card=3)).filter
      (fun a=>G.Adj a b ∧ G.Adj a d)).card)≥2 := by
  classical
  have hBA {a : V} (ha : a∈B) : a∉A := fun h=>Finset.disjoint_left.mp hDis h ha
  have hOne {r : V} (hr : r∈A) (hbr : G.Adj b r) (hdr : G.Adj d r) :
      ∃ a∈A.erase r, ((cutNbrs G a)\A).card=3 ∧ G.Adj a b ∧ G.Adj a d := by
    let U := A.erase r∪({b,d}:Finset V)
    have hOut : r∉U := by
      intro h
      rcases mem_union.mp h with h|h
      · exact (mem_erase.mp h).1 rfl
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim (fun h=>hBA hb (h ▸ hr)) (fun h=>hBA hd (h ▸ hr))
    have hE : e∉U := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hBA he (mem_of_mem_erase h)
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim hbe.ne.symm hed
    have hF' : f∉U := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hBA hf (mem_of_mem_erase h)
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim hfb hdf.ne.symm
    have hBK : 2≤(cutNbrs G b\U).card := one_lt_card.mpr ⟨r,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbr,hOut⟩,e,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbe,hE⟩,
      fun h=>hBA he (h ▸ hr)⟩
    have hDK : 2≤(cutNbrs G d\U).card := one_lt_card.mpr ⟨r,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hdr,hOut⟩,f,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hdf,hF'⟩,
      fun h=>hBA hf (h ▸ hr)⟩
    exact oddu_omission_pair_blocker_erase G A hF hSize hClean hr (hBA hb) (hBA hd) hbd hBK hDK
  obtain ⟨a,ha,ha3,hab,had⟩ := hOne hv hbv hdv
  obtain ⟨p,hp,hp3,hpb,hpd⟩ := hOne (mem_of_mem_erase ha) hab.symm had.symm
  exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase ha,ha3⟩,hab,had⟩,
    p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase hp,hp3⟩,hpb,hpd⟩,(mem_erase.mp hp).1.symm⟩

private theorem oddu_outer_blocker_rank_four (G : SimpleGraph V) (A B H : Finset V)
    (hAB : A∪B=H) (a : V) (ha : a∈A) (hDeg : (cutNbrs G a∩A).card≤1)
    (h3 : (cutNbrs G a\A).card≤3) (hDis : Disjoint A B)
    (hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1) {l z w : V} (hl : l∈lowTwo G)
    (hZ : cutNbrs G z={w}) (hCover : ∀ r, r∈H ∨ r=l ∨ r=z) (hNoL : ¬G.Adj a l) :
    triangleCount G a≤4 := by
  classical
  have hS : cutNbrs G a∩B⊆cutNbrs G a\A := by
    intro r hr
    obtain ⟨hrN,hrB⟩ := mem_inter.mp hr
    exact mem_sdiff.mpr ⟨hrN,fun h=>Finset.disjoint_left.mp hDis h hrB⟩
  have hCard := (card_le_card hS).trans h3
  have hh := t33lo_triangle_exact_opposite G A B a ha 3 hDeg (fun v _ _=>
    (card_le_card (show (cutNbrs G a∩cutNbrs G v)∩B⊆cutNbrs G a∩B from fun v hv=>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1,(mem_inter.mp hv).2⟩)).trans hCard)
  rw [hAB] at hh
  have hMatch : ∀ v∈cutNbrs G a∩B,(cutNbrs G v∩(cutNbrs G a∩B)).card≤1 :=
    fun v hv=>(card_le_card (inter_subset_inter Subset.rfl inter_subset_right)).trans
      (hBM v (mem_inter.mp hv).2)
  have hE := odd_degree_one_edges_double_card_le G (cutNbrs G a∩B) hMatch
  change 2*(adjacentPairFamily G (cutNbrs G a∩B)).card≤(cutNbrs G a∩B).card at hE
  have hLow := t33lo_triangle_low_sum_bound G H hl hZ hCover a 0
    (fun h=>False.elim (hNoL (mem_cutNbrs.mp h)))
  omega

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem oddu_demand_columns (G : SimpleGraph V) (A B M : Finset V)
    (hDis : Disjoint A B) (hMB : M⊆B)
