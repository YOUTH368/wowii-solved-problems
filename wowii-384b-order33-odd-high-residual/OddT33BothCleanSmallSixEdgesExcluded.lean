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

theorem oddu_split_low_support_strict_high_balance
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

#print axioms oddu_split_low_support_strict_high_balance
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem oddu_both_clean_split_support_matching_budget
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
  have hStrict := oddu_split_low_support_strict_high_balance G c hMax A B hDis hx hy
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

#print axioms oddu_both_clean_split_support_matching_budget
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

theorem oddu_both_clean_small_side_not_six_edges
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c) (q : Bool)
    (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q,3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q),3≤((cutNbrs G b)\highSide G c (!q)).card) :
    (adjacentPairFamily G (highSide G c (!q))).card≠6 := by
  classical
  intro hK
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let K := adjacentPairFamily G B
  let J := adjacentPairFamily G A
  let M := B.filter (fun a=>0<(cutNbrs G a∩B).card)
  change K.card=6 at hK
  have hAC : A.card=16 := hBig
  have hBC : B.card=15 := by
    have h := highSide_card_add G c q
    change A.card+B.card=H.card at h
    change H.card=31 at hh
    omega
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAB : A∪B=H := highSides_union G c q
  have hBA : B∪A=H := by rw [union_comm,hAB]
  have hBudget := oddu_both_clean_split_support_matching_budget G hF hc hShape hn ht hh
    c hMax q hBig hCleanA hCleanB
  have hE4 : E.card≤4 := by
    have h := hBudget.2.1
    change 2*K.card+E.card≤16 at h
    omega
  obtain ⟨l,x,y,hLow,hx,hy,hL,hx2,hxBal,hxB⟩ := hBudget.2.2
  change 2≤(cutNbrs G x∩A).card at hx2
  change (cutNbrs G x∩A).card+1≤(cutNbrs G x∩B).card at hxBal
  change 2*K.card+(cutNbrs G x∩B).card≤15 at hxB
  have hxA : (cutNbrs G x∩A).card=2 := by omega
  have hxBc : (cutNbrs G x∩B).card=3 := by omega
  have hxE : x∈E := mem_filter.mpr ⟨hx,hx2⟩
  let A' := A.erase x
  let J' := adjacentPairFamily G A'
  have hDel : J'.card+2=J.card := by
    have h := oddu_charge_edges_erase G A hx
    rw [hxA] at h
    exact h
  have hAS : E⊆A := filter_subset _ _
  have hOuter {a : V} (ha : a∈A) (haE : a∉E) : (cutNbrs G a∩A).card≤1 := by
    by_contra! h
    exact haE (mem_filter.mpr ⟨ha,h⟩)
  have hCharge := adjacentPairFamily_card_le_charged_edges G A E (A\E)
      (fun v hv hve=>hOuter hv hve) (fun v hv hve _=>mem_sdiff.mpr ⟨hv,hve⟩)
  change J.card≤(A\E).card+(adjacentPairFamily G E).card at hCharge
  have hCountE := card_sdiff_add_card_eq_card hAS
  have hEdgeE (h4 : E.card=4) : (adjacentPairFamily G E).card≤5 := by
    have h := oddu_charge_edges_erase G E hxE
    have hEC : (E.erase x).card=3 := by rw [card_erase_of_mem hxE,h4]
    have hLim := odd_edgePairs_card_le_choose G (E.erase x)
    change (adjacentPairFamily G (E.erase x)).card≤(E.erase x).card.choose 2 at hLim
    rw [hEC,show (3:ℕ).choose 2=3 by decide] at hLim
    have hXE : (cutNbrs G x∩E).card≤2 :=
      (card_le_card (inter_subset_inter Subset.rfl hAS)).trans hxA.le
    omega
  have hSmallJ (he : E.card≤3) : J.card≤16 := by
    have h := odd_edgePairs_card_le_choose G E
    change (adjacentPairFamily G E).card≤E.card.choose 2 at h
    have hs : E.card=0 ∨ E.card=1 ∨ E.card=2 ∨ E.card=3 := by omega
    rcases hs with h0|h1|h2|h3
    all_goals (first | rw [h0] at h hCountE | rw [h1] at h hCountE | rw [h2] at h hCountE | rw [h3] at h hCountE)
    · have ht0 : (0:ℕ).choose 2=0 := by decide
      omega
    · have ht1 : (1:ℕ).choose 2=0 := by decide
      omega
    · have ht2 : (2:ℕ).choose 2=1 := by decide
      omega
    · have ht3 : (3:ℕ).choose 2=3 := by decide
      omega
  have hJ17 : J.card≤17 := by
    by_cases he : E.card=4
    · have h := hEdgeE he
      omega
    · exact (hSmallJ (by omega)).trans (by decide)
  have hBM : ∀ b∈B,(cutNbrs G b∩B).card≤1 :=
    fun b hb=>t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  have hMC : M.card=12 := by
    have h := oddu_card_match_endpoints G B hBM
    change M.card=2*K.card at h
    omega
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,hw,_,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  have hl : l∈lowTwo G := by simp [hLow]
  have hCover (a : V) : a∈H ∨ a=l ∨ a=z := by
    rcases hCover0 a with ha|ha|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl (by simpa [hLow] using ha))
    · exact Or.inr (Or.inr ha)
  have hLowB (v : V) : (∑ a∈cutNbrs G v\H,((cutNbrs G a).card-1))≤1 :=
    t33lo_triangle_low_sum_bound G H hl hZ hCover v 1 (fun _=>le_rfl)
  have hAU {a : V} (ha : a∈A\E) : triangleCount G a≤22 := by
    obtain ⟨haA,haE⟩ := mem_sdiff.mp ha
    have hh := t33lo_triangle_local_bound G A B a haA 15 (hOuter haA haE) (fun v _ _=>
      (card_le_card (inter_subset_right : ((cutNbrs G a∩cutNbrs G v)∩B)⊆B)).trans_eq hBC)
    rw [hAB] at hh
    change triangleCount G a≤K.card+15+_ at hh
    have hl := hLowB a
    omega
  have hBU {b : V} (hb : b∈B\M) : triangleCount G b≤18 := by
    obtain ⟨hbB,hbM⟩ := mem_sdiff.mp hb
    have he : (cutNbrs G b∩B).card=0 := by
      by_contra! h
      exact hbM (mem_filter.mpr ⟨hbB,by omega⟩)
    have h := t33lo_triangle_local_bound G B A b hbB 0 (hBM b hbB)
      (fun v hv he'=>by
        have hp := card_pos.mpr (show (cutNbrs G b∩B).Nonempty from ⟨v,mem_inter.mpr ⟨mem_cutNbrs.mpr he',hv⟩⟩)
        omega)
    rw [hBA] at h
    change triangleCount G b≤J.card+0+_ at h
    have hl := hLowB b
    omega
  have hxτ : triangleCount G x≤21 := by
    have hsub : cutNbrs G x ⊆ (cutNbrs G x∩A) ∪ (cutNbrs G x∩B) ∪ {l} ∪ {z} := by
      intro r hr
      rcases hCover r with h|rfl|rfl
      · rw [←hAB] at h
        exact mem_union_left _ (mem_union_left _
          ((mem_union.mp h).elim (fun h=>mem_union_left _ (mem_inter.mpr ⟨hr,h⟩))
            (fun h=>mem_union_right _ (mem_inter.mpr ⟨hr,h⟩))))
      · simp
      · simp
    have h := card_le_card hsub
    have h1 := card_union_le (cutNbrs G x∩A) (cutNbrs G x∩B)
    have h2 := card_union_le ((cutNbrs G x∩A)∪(cutNbrs G x∩B)) ({l}:Finset V)
    have h3 := card_union_le ((cutNbrs G x∩A)∪(cutNbrs G x∩B)∪{l}) ({z}:Finset V)
    rw [card_singleton] at h2 h3
    exact (oddu_triangle_choose_le G x 7 (by omega)).trans (by decide)
  have hNoX {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) : ¬G.Adj b x :=
    fun hbx=>t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
      hb hd hbx hbd (fun a ha _=>hCleanA a ha)
  have hNoL {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) : ¬G.Adj b l :=
    t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hCleanA hb hd hbd hl
  have hEqSet {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) :
      cutNbrs G b\(B∪A')=cutNbrs G b\H := by
    ext v
    constructor
    · intro h
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,?_⟩
      intro hv
      rw [←hAB] at hv
      have hN := mem_cutNbrs.mp (mem_sdiff.mp h).1
      have hOut := (mem_sdiff.mp h).2
      rcases mem_union.mp hv with hA|hB
      · exact hOut (mem_union_right _ (mem_erase.mpr ⟨fun he=>hNoX hb hd hbd (he ▸ hN),hA⟩))
      · exact hOut (mem_union_left _ hB)
    · intro h
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,?_⟩
      intro he
      apply (mem_sdiff.mp h).2
      rw [←hAB]
      exact (mem_union.mp he).elim (mem_union_right _) (fun h=>mem_union_left _ (mem_of_mem_erase h))
  have hRankM {b d : V} (hb : b∈B) (hd : d∈B) (hbd : G.Adj b d) :
      triangleCount G b≤(adjacentPairFamily G (cutNbrs G b∩A')).card+14 := by
    have hNoTwin : ((cutNbrs G b∩cutNbrs G d)∩A').card≤14 := by
      by_contra! h
      have hAC' : A'.card=15 := by
        change (A.erase x).card=15
        rw [card_erase_of_mem hx,hAC]
      have hs : A'⊆((cutNbrs G b∩cutNbrs G d)∩A') :=
        (eq_of_subset_of_card_le inter_subset_right (by omega)).ge
      have hTwin : triangleCount G b=triangleCount G d := by
        apply triangleCount_eq_of_twins_on G H
        · intro v hv hne1 hne2
          rw [←hAB] at hv
          rcases mem_union.mp hv with hA|hB
          · by_cases he : v=x
            · subst v
              exact ⟨fun h=>False.elim (hNoX hb hd hbd h),fun h=>False.elim (hNoX hd hb hbd.symm h)⟩
            · have h := (mem_inter.mp (hs (mem_erase.mpr ⟨he,hA⟩))).1
              exact ⟨fun _=>mem_cutNbrs.mp (mem_inter.mp h).2,fun _=>mem_cutNbrs.mp (mem_inter.mp h).1⟩
          · have hNA : ¬G.Adj b v := fun h=>hne2 (card_le_one.mp (hBM b hb) v
              (mem_inter.mpr ⟨mem_cutNbrs.mpr h,hB⟩) d (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd,hd⟩))
            have hNB : ¬G.Adj d v := fun h=>hne1 (card_le_one.mp (hBM d hd) v
              (mem_inter.mpr ⟨mem_cutNbrs.mpr h,hB⟩) b (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd.symm,hb⟩))
            exact ⟨fun h=>False.elim (hNA h),fun h=>False.elim (hNB h)⟩
        · intro v hv T hT a ha
          rcases hCover a with h|h|h
          · exact h
          · subst a
            have hvN : v≠l := by
              obtain h|h := hv
              · subst v
                have h1 := mem_highVertices.mp (highSide_mem.mp hb).1
                have h2 := mem_lowTwo.mp hl
                exact fun e=>by rw [e] at h1; omega
              · subst v
                have h1 := mem_highVertices.mp (highSide_mem.mp hd).1
                have h2 := mem_lowTwo.mp hl
                exact fun e=>by rw [e] at h1; omega
            have hTab := mem_triangleFamily.mp hT
            have hAdj := hTab.1.isClique hTab.2 ha hvN
            exact hv.elim (fun he=>False.elim (hNoL hb hd hbd (he ▸ hAdj)))
              (fun he=>False.elim (hNoL hd hb hbd.symm (he ▸ hAdj)))
          · subst a
            have hz := mem_triangleFamily.mp hT
            have hDeg := card_le_card (show T.erase z⊆cutNbrs G z from fun r hr=>
              mem_cutNbrs.mpr (hz.1.isClique ha (mem_erase.mp hr).2 (mem_erase.mp hr).1.symm))
            rw [card_erase_of_mem ha,hz.1.card_eq,hZ,card_singleton] at hDeg
            omega
      exact hbd.ne (hInj (highSide_mem.mp hb).1 (highSide_mem.mp hd).1 hTwin)
    have hExact := t33lo_triangle_exact_opposite G B A' b hb 14 (hBM b hb) (fun v hv hAdj=>by
      have he := card_le_one.mp (hBM b hb) v (mem_inter.mpr ⟨mem_cutNbrs.mpr hAdj,hv⟩)
        d (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd,hd⟩)
      subst v
      exact hNoTwin)
    rw [hEqSet hb hd hbd] at hExact
    have h0 := t33lo_triangle_low_sum_bound G H hl hZ hCover b 0
      (fun h=>False.elim (hNoL hb hd hbd (mem_cutNbrs.mp h)))
    omega
  have hMate {b : V} (hb : b∈M) : ∃ d∈B,G.Adj b d := by
    obtain ⟨d,hd⟩ := card_pos.mp (mem_filter.mp hb).2
    exact ⟨d,(mem_inter.mp hd).2,mem_cutNbrs.mp (mem_inter.mp hd).1⟩
  have hMR {b : V} (hb : b∈M) : triangleCount G b≤J'.card+14 := by
    obtain ⟨d,hd,hbd⟩ := hMate hb
    have h := hRankM (mem_filter.mp hb).1 hd hbd
    have hh := card_le_card (oddu_pairs_mono G (inter_subset_right : cutNbrs G b∩A'⊆A'))
    change _≤J'.card at hh
    omega
  let X := H\(E.erase x)
  have hXS : X⊆H := sdiff_subset
  have hXC : 28≤X.card := by
    have hs := card_sdiff_add_card_eq_card (show E.erase x⊆H from
      (erase_subset _ _).trans (hAS.trans (fun a ha=>(highSide_mem.mp ha).1)))
    rw [card_erase_of_mem hxE] at hs
    change X.card+(E.card-1) = H.card at hs
    have hH : H.card=31 := hh
    omega
  have hXR (v : V) (hv : v∈X) : triangleCount G v≤max 22 (J'.card+14) := by
    obtain ⟨hvH,hvE⟩ := mem_sdiff.mp hv
    rw [←hAB] at hvH
    have hbounded : triangleCount G v≤22 ∨ triangleCount G v≤J'.card+14 := by
      rcases mem_union.mp hvH with hvA|hvB
      · apply Or.inl
        by_cases hxv : v=x
        · subst v; omega
        · exact hAU (mem_sdiff.mpr ⟨hvA,fun h=>hvE (mem_erase.mpr ⟨hxv,h⟩)⟩)
      · by_cases hm : v∈M
        · exact Or.inr (hMR hm)
        · exact Or.inl ((hBU (mem_sdiff.mpr ⟨hvB,hm⟩)).trans (by decide))
    exact hbounded.elim (fun h=>h.trans (le_max_left _ _)) (fun h=>h.trans (le_max_right _ _))
  have hCollect {n : ℕ} (h : ∀ v∈X,triangleCount G v≤n) :
      X.image (triangleCount G)⊆Icc 2 n := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨hMin _ (hXS hv),h v hv⟩
  have hXinj : (X.image (triangleCount G)).card=X.card := card_image_of_injOn (hInj.mono hXS)
  have hJ : J.card=17 := by
    by_contra! he
    have hs := card_le_card (hCollect (n:=28) (fun v hv=>(hXR v hv).trans (max_le (by decide) (by omega))))
    rw [hXinj,show (Icc 2 28 : Finset ℕ).card=27 by decide] at hs
    omega
  have hE : E.card=4 := by by_contra! he; have := hSmallJ (by omega); omega
  have hCX := hCollect (n:=29) (fun v hv=>(hXR v hv).trans (max_le (by decide) (by omega)))
  have hRange : X.image (triangleCount G)=Icc 2 29 := by
    apply eq_of_subset_of_card_le hCX
    rw [hXinj,show (Icc 2 29 : Finset ℕ).card=28 by decide]
    exact hXC
  have hEH {a : V} (ha : a∈E.erase x) : 30≤triangleCount G a := by
    by_contra! h
    have haH := (highSide_mem.mp (hAS (mem_of_mem_erase ha))).1
    have hT : triangleCount G a∈Icc 2 29 := mem_Icc.mpr ⟨hMin a haH,by omega⟩
    rw [←hRange] at hT
    obtain ⟨v,hv,he⟩ := mem_image.mp hT
    exact (mem_sdiff.mp hv).2 ((hInj (hXS hv) haH he).symm ▸ ha)
  obtain ⟨b,hb,hb29⟩ : ∃ b∈X,triangleCount G b=29 := by
    apply mem_image.mp
    rw [hRange]
    decide
  have hbM : b∈M := by
    have hbH := hXS hb
    rw [←hAB] at hbH
    rcases mem_union.mp hbH with hA|hB
    · by_cases he : b=x
      · subst b; omega
      · have hf := hAU (mem_sdiff.mpr ⟨hA,fun h=>(mem_sdiff.mp hb).2 (mem_erase.mpr ⟨he,h⟩)⟩)
        omega
    · by_contra h
      have hf := hBU (mem_sdiff.mpr ⟨hB,h⟩)
      omega
  obtain ⟨d₀,hd₀,hbd₀⟩ := hMate hbM
  have hbB := (mem_filter.mp hbM).1
  have hbFull : adjacentPairFamily G (cutNbrs G b∩A')=J' := by
    have hsub := oddu_pairs_mono G (inter_subset_right : cutNbrs G b∩A'⊆A')
    have hR := hRankM hbB hd₀ hbd₀
    change _⊆J' at hsub
    exact eq_of_subset_of_card_le hsub (by omega)
  have hEE : (adjacentPairFamily G E).card=5 := by
    have h := hEdgeE hE
    omega
  have hXEin : (cutNbrs G x∩E).card=2 := by
    have h := oddu_charge_edges_erase G E hxE
    have h1 := odd_edgePairs_card_le_choose G (E.erase x)
    change (adjacentPairFamily G (E.erase x)).card≤(E.erase x).card.choose 2 at h1
    rw [card_erase_of_mem hxE,hE,show (3:ℕ).choose 2=3 by decide] at h1
    have h2 : (cutNbrs G x∩E).card≤2 := (card_le_card (inter_subset_inter Subset.rfl hAS)).trans hxA.le
    omega
  have hXNe : cutNbrs G x∩E = cutNbrs G x∩A :=
    eq_of_subset_of_card_le (inter_subset_inter Subset.rfl hAS) (by rw [hXEin,hxA])
  have hNoIso {v : V} (hv : v∈A') : ∃ r∈A',G.Adj v r := by
    obtain ⟨hvx,hvA⟩ := mem_erase.mp hv
    have hDeg : 0<(cutNbrs G v∩A).card := by
      by_contra! hNo
      have hvE : v∉E := fun h=>by have h' := (mem_filter.mp h).2; omega
      have hvS : v∈A\E := mem_sdiff.mpr ⟨hvA,hvE⟩
      have hCh := adjacentPairFamily_card_le_charged_edges G A E ((A\E).erase v)
        (fun r hr he=>hOuter hr he)
        (fun r hr he hrN=>by
          refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨hr,he⟩⟩
          rintro rfl
          have hp := card_pos.mpr hrN
          omega)
      change J.card≤((A\E).erase v).card+(adjacentPairFamily G E).card at hCh
      rw [card_erase_of_mem hvS] at hCh
      omega
    by_cases h : G.Adj v x
    · have hvE := (mem_inter.mp (hXNe.symm ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hvA⟩)).2
      have hv2 : 2≤(cutNbrs G v∩A).card := (mem_filter.mp hvE).2
      have hxS : x∈cutNbrs G v∩A := mem_inter.mpr ⟨mem_cutNbrs.mpr h,hx⟩
      have hC := card_erase_of_mem hxS
      obtain ⟨r,hr⟩ := card_pos.mp (show 0<((cutNbrs G v∩A).erase x).card by omega)
      obtain ⟨hrx,hrS⟩ := mem_erase.mp hr
      exact ⟨r,mem_erase.mpr ⟨hrx,(mem_inter.mp hrS).2⟩,mem_cutNbrs.mp (mem_inter.mp hrS).1⟩
    · obtain ⟨r,hr⟩ := card_pos.mp hDeg
      obtain ⟨hrN,hrA⟩ := mem_inter.mp hr
      exact ⟨r,mem_erase.mpr ⟨fun e=>h (mem_cutNbrs.mp (e ▸ hrN)),hrA⟩,mem_cutNbrs.mp hrN⟩
  have hbAll : ∀ v∈A',G.Adj b v := by
    intro v hv
    obtain ⟨r,hr,hvr⟩ := hNoIso hv
    have hP : ({v,r}:Finset V)∈J' := (odd_mem_edgePairs G A' _).mpr ⟨v,r,hv,hr,hvr,rfl⟩
    rw [←hbFull] at hP
    exact mem_cutNbrs.mp (mem_inter.mp ((mem_powersetCard.mp (mem_filter.mp hP).1).1
      (mem_insert_self v {r}))).1
  obtain ⟨r,hrE,hrx,hrN⟩ : ∃ r∈E,r≠x ∧ ¬G.Adj x r := by
    have hs := card_sdiff_add_card_inter E (cutNbrs G x)
    rw [inter_comm E,hXEin] at hs
    have hxIn : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
    have he := card_erase_of_mem hxIn
    obtain ⟨r,hr⟩ := card_pos.mp (show 0<((E\cutNbrs G x).erase x).card by omega)
    exact ⟨r,(mem_sdiff.mp (mem_erase.mp hr).2).1,(mem_erase.mp hr).1,
      fun h=>(mem_sdiff.mp (mem_erase.mp hr).2).2 (mem_cutNbrs.mpr h)⟩
  obtain ⟨p,hp,_,_,hp2,_,_,_⟩ := t33lo_nonadjacent_branch_has_unique_two_triangle_blocker
    G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB hLow hx hy hL (hAS hrE)
    hrx.symm hrN (mem_filter.mp hrE).2
  let P := A.filter (fun a=>((cutNbrs G a)\A).card=3 ∧ G.Adj a b)
  have hPR : P.image (triangleCount G)⊆Icc 3 6 := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨haA,haRow,hab⟩ := mem_filter.mp ha
    have haH := (highSide_mem.mp haA).1
    have haLo := hMin a haH
    have hNo2 : triangleCount G a≠2 := fun h=>Finset.disjoint_left.mp hDis haA
      ((hInj haH (highSide_mem.mp hp).1 (h.trans hp2.symm)).symm ▸ hp)
    have hax : a≠x := fun h=>hNoX hbB hd₀ hbd₀ ((h ▸ hab).symm)
    have haS : (crossNbrs G c a).card≤3 := by
      refine (card_le_card (t := cutNbrs G a\A) ?_).trans_eq haRow
      intro u hu
      obtain ⟨huN,huC⟩ := mem_crossNbrs.mp hu
      exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr huN,fun h=>huC
        ((highSide_mem.mp haA).2.trans (highSide_mem.mp h).2.symm)⟩
    have haT := maximal_cut_stable G c hMax a
    have haHi := (oddu_triangle_choose_le G a 6 (by omega)).trans (show (6:ℕ).choose 2≤15 by decide)
    have haE : a∉E := fun h=>by have := hEH (mem_erase.mpr ⟨hax,h⟩); omega
    have haInner := hOuter haA haE
    have haSplit := card_sdiff_add_card_inter (cutNbrs G a) A
    have ha6 := (oddu_triangle_choose_le G a 4 (by omega)).trans (show (4:ℕ).choose 2≤6 by decide)
    exact mem_Icc.mpr ⟨by omega,ha6⟩
  have hPC : P.card≤4 := by
    have h := card_le_card hPR
    rw [card_image_of_injOn (hInj.mono (fun a h=>(highSide_mem.mp (mem_filter.mp h).1).1)),
      show (Icc 3 6 : Finset ℕ).card=4 by decide] at h
    exact h
  let Y := (M.erase b).erase d₀
  have hd₀M : d₀∈M := mem_filter.mpr ⟨hd₀,card_pos.mpr
    ⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr hbd₀.symm,hbB⟩⟩⟩
  have hYC : Y.card=10 := by
    change ((M.erase b).erase d₀).card=10
    rw [card_erase_of_mem (mem_erase.mpr ⟨hbd₀.ne.symm,hd₀M⟩),card_erase_of_mem hbM,hMC]
  have hCoverY : Y⊆P.biUnion (fun a=>((cutNbrs G a)\A).erase b) := by
    intro d hd
    obtain ⟨hdd₀,hd⟩ := mem_erase.mp hd
    obtain ⟨hdb,hdM⟩ := mem_erase.mp hd
    have hdB : d∈B := (mem_filter.mp hdM).1
    obtain ⟨e,he,hde⟩ := hMate hdM
    have hbNo : ¬G.Adj b d := by
      intro h
      exact hdd₀ (card_le_one.mp (hBM b hbB) d
        (mem_inter.mpr ⟨mem_cutNbrs.mpr h,hdB⟩) d₀ (mem_inter.mpr ⟨mem_cutNbrs.mpr hbd₀,hd₀⟩))
    have hbe : e≠b := fun h=>hbNo ((h ▸ hde).symm)
    have hdV : ∃ v∈A,G.Adj d v := by
      by_contra! hn
      have hS : cutNbrs G d\B⊆({z}:Finset V) := by
        intro a ha
        obtain ⟨haN,haB⟩ := mem_sdiff.mp ha
        rcases hCover a with h|rfl|rfl
        · rw [←hAB] at h
          exact False.elim ((mem_union.mp h).elim (fun h=>hn a h (mem_cutNbrs.mp haN)) haB)
        · exact False.elim (hNoL hdB he hde (mem_cutNbrs.mp haN))
        · exact mem_singleton_self _
      have hC := card_le_card hS
      rw [card_singleton] at hC
      have hL := hCleanB d hdB
      change 3≤(cutNbrs G d\B).card at hL
      omega
    obtain ⟨v,hv,hdv⟩ := hdV
    have hvx : v≠x := fun h=>hNoX hdB he hde (h ▸ hdv)
    have hbv := hbAll v (mem_erase.mpr ⟨hvx,hv⟩)
    let S := A.erase v∪({b,d}:Finset V)
    have hBA' {w : V} (hwB : w∈B) : w∉A := fun h=>Finset.disjoint_left.mp hDis h hwB
    have hvOut : v∉S := by
      intro h
      rcases mem_union.mp h with h|h
      · exact (mem_erase.mp h).1 rfl
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim (fun h=>hBA' hbB (h ▸ hv)) (fun h=>hBA' hdB (h ▸ hv))
    have hD0Out : d₀∉S := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hBA' hd₀ (mem_of_mem_erase h)
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim hbd₀.ne.symm hdd₀.symm
    have heOut : e∉S := by
      intro h
      rcases mem_union.mp h with h|h
      · exact hBA' he (mem_of_mem_erase h)
      · simp only [mem_insert,mem_singleton] at h
        exact h.elim hbe hde.ne.symm
    have hBkeep : 2≤(cutNbrs G b\S).card := one_lt_card.mpr ⟨v,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbv,hvOut⟩,d₀,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbd₀,hD0Out⟩,
      fun h=>hBA' hd₀ (h ▸ hv)⟩
    have hDkeep : 2≤(cutNbrs G d\S).card := one_lt_card.mpr ⟨v,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hdv,hvOut⟩,e,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hde,heOut⟩,
      fun h=>hBA' he (h ▸ hv)⟩
    obtain ⟨a,ha,haRow,hab,had⟩ := oddu_omission_pair_blocker G A hF (by omega)
      hCleanA hv (hBA' hbB) (hBA' hdB) hdb.symm hBkeep hDkeep
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,haRow,hab⟩,
      mem_erase.mpr ⟨hdb,mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,hBA' hdB⟩⟩⟩
  have hU := (card_le_card hCoverY).trans card_biUnion_le
  have hSum : (∑ a∈P,((cutNbrs G a\A).erase b).card)=2*P.card := by
    calc
      _ = ∑ a∈P,2 := by
        apply sum_congr rfl
        intro a ha
        obtain ⟨_,hRow,hab⟩ := mem_filter.mp ha
        have hbN : b∈cutNbrs G a\A :=
          mem_sdiff.mpr ⟨mem_cutNbrs.mpr hab,fun h=>Finset.disjoint_left.mp hDis h hbB⟩
        rw [card_erase_of_mem hbN,hRow]
      _ = _ := by simp [Nat.mul_comm]
  rw [hYC,hSum] at hU
  omega

#print axioms oddu_both_clean_small_side_not_six_edges
end Wowii384b.Kernel
