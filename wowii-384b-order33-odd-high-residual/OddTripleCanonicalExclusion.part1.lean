import OddFragileBudget
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def oddEdgePairs (G : SimpleGraph V) (X : Finset V) : Finset (Finset V) := by
  classical
  exact (X.powersetCard 2).filter (fun Y => G.IsClique (Y : Set V))

omit [Fintype V] in
theorem odd_mem_edgePairs (G : SimpleGraph V) (X : Finset V) (S : Finset V) :
    S ∈ oddEdgePairs G X ↔ ∃ x y, x ∈ X ∧ y ∈ X ∧ G.Adj x y ∧ S={x,y} := by
  classical
  constructor
  · intro hs
    obtain ⟨hs,hcl⟩ := mem_filter.mp hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hcard
    subst S
    have hx : x ∈ ({x,y} : Finset V) := mem_insert_self _ _
    have hy : y ∈ ({x,y} : Finset V) := mem_insert_of_mem (mem_singleton_self _)
    exact ⟨x,y,hsub hx,hsub hy,hcl (mem_coe.mpr hx) (mem_coe.mpr hy) hxy,rfl⟩
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),by simp [hxy.ne]⟩,?_⟩
    intro a ha b hb hab
    have h₁ := mem_coe.mp ha
    have h₂ := mem_coe.mp hb
    simp only [mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · exact (hab rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (hab rfl).elim

theorem odd_incidentPairImage_eq_edgePairs (G : SimpleGraph V) (v : V) :
    incidentPairImage G v = oddEdgePairs G (cutNbrs G v) := by
  classical
  ext S
  constructor
  · intro hS
    obtain ⟨T,hT,hEq⟩ := mem_image.mp hS
    refine mem_filter.mpr ⟨incidentPairImage_sub G v hS,?_⟩
    intro a ha b hb hab
    exact (mem_triangleFamily.mp hT).1.isClique
      (mem_erase.mp (hEq.symm ▸ (mem_coe.mp ha))).2
      (mem_erase.mp (hEq.symm ▸ (mem_coe.mp hb))).2 hab
  · intro hS
    obtain ⟨x,y,hx,hy,hxy,rfl⟩ := (odd_mem_edgePairs G (cutNbrs G v) S).mp hS
    have h₁ := mem_cutNbrs.mp hx
    have h₂ := mem_cutNbrs.mp hy
    apply mem_image.mpr
    refine ⟨{v,x,y},mem_triangleFamily.mpr ⟨is3Clique_triple_iff.mpr ⟨h₁,h₂,hxy⟩,by simp⟩,?_⟩
    exact erase_insert (by simp [h₁.ne,h₂.ne])

theorem odd_triangleCount_eq_edgePairs (G : SimpleGraph V) (v : V) :
    triangleCount G v = (oddEdgePairs G (cutNbrs G v)).card := by
  rw [← odd_incidentPairImage_eq_edgePairs,incidentPairImage_card]

noncomputable def oddCrossPairs (G : SimpleGraph V) (X Y : Finset V) : Finset (Finset V) :=
  X.biUnion (fun x => ((cutNbrs G x) ∩ Y).image (fun y => ({x,y} : Finset V)))

theorem odd_mem_crossPairs (G : SimpleGraph V) (X Y : Finset V) (S : Finset V) :
    S ∈ oddCrossPairs G X Y ↔ ∃ x y, x∈X ∧ y∈Y ∧ G.Adj x y ∧ S={x,y} := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx,hh⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    exact ⟨x,y,hx,(mem_inter.mp hy).2,mem_cutNbrs.mp (mem_inter.mp hy).1,he.symm⟩
  · rintro ⟨x,y,hx,hy,had,rfl⟩
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hy⟩,rfl⟩⟩

theorem odd_edgePairs_union (G : SimpleGraph V) (X Y : Finset V) :
    oddEdgePairs G (X ∪ Y) = (oddEdgePairs G X ∪ oddEdgePairs G Y) ∪ oddCrossPairs G X Y := by
  classical
  ext S
  simp only [mem_union,odd_mem_edgePairs,odd_mem_crossPairs]
  constructor
  · rintro ⟨x,y,(hx|hx),(hy|hy),ha,he⟩
    · exact Or.inl (Or.inl ⟨x,y,hx,hy,ha,he⟩)
    · exact Or.inr ⟨x,y,hx,hy,ha,he⟩
    · exact Or.inr ⟨y,x,hy,hx,ha.symm,he.trans (Finset.pair_comm _ _)⟩
    · exact Or.inl (Or.inr ⟨x,y,hx,hy,ha,he⟩)
  · rintro ((⟨x,y,hx,hy,ha,he⟩|⟨x,y,hx,hy,ha,he⟩)|⟨x,y,hx,hy,ha,he⟩)
    · exact ⟨x,y,Or.inl hx,Or.inl hy,ha,he⟩
    · exact ⟨x,y,Or.inr hx,Or.inr hy,ha,he⟩
    · exact ⟨x,y,Or.inl hx,Or.inr hy,ha,he⟩

theorem odd_crossPairs_card (G : SimpleGraph V) (X Y : Finset V)
    (hXY : Disjoint X Y) :
    (oddCrossPairs G X Y).card = ∑ x ∈ X, (cutNbrs G x ∩ Y).card := by
  classical
  let E (x : V) := ((cutNbrs G x) ∩ Y).image (fun y => ({x,y} : Finset V))
  have hPair : (X : Set V).PairwiseDisjoint E := by
    intro x hx t ht hxt
    apply Finset.disjoint_left.mpr
    intro S hxs hts
    obtain ⟨y,hy,he⟩ := mem_image.mp hxs
    obtain ⟨z,hz,hf⟩ := mem_image.mp hts
    have heq : ({t,z} : Finset V) = {x,y} := hf.trans he.symm
    have htS : t ∈ ({x,y} : Finset V) := by rw [← heq]; simp
    rcases mem_insert.mp htS with heq | heq
    · exact hxt heq.symm
    · exact Finset.disjoint_left.mp hXY (mem_coe.mp ht) ((mem_singleton.mp heq).symm ▸ (mem_inter.mp hy).2)
  change (X.biUnion E).card = _
  rw [card_biUnion hPair]
  apply sum_congr rfl
  intro x hx
  apply card_image_of_injOn
  intro y hy z hz he
  have hy' : y ∈ cutNbrs G x ∩ Y := mem_coe.mp hy
  have hyx : y ≠ x := (mem_cutNbrs.mp (mem_inter.mp hy').1).ne.symm
  change ({x,y} : Finset V) = {x,z} at he
  have h : y ∈ ({x,z} : Finset V) := by
    rw [← he]
    exact mem_insert_of_mem (mem_singleton_self y)
  exact mem_singleton.mp ((mem_insert.mp h).resolve_left hyx)

theorem odd_edgePairs_card_union (G : SimpleGraph V) (X Y : Finset V)
    (hXY : Disjoint X Y) :
    (oddEdgePairs G (X ∪ Y)).card = (oddEdgePairs G X).card+(oddEdgePairs G Y).card+
      ∑ x ∈ X, (cutNbrs G x ∩ Y).card := by
  classical
  have h₁ : Disjoint (oddEdgePairs G X) (oddEdgePairs G Y) := by
    apply Finset.disjoint_left.mpr
    intro S hx hy
    obtain ⟨a,b,ha,_,_,he⟩ := (odd_mem_edgePairs G X S).mp hx
    have hSub := (mem_powersetCard.mp (mem_filter.mp hy).1).1
    exact Finset.disjoint_left.mp hXY ha (hSub (he.symm ▸ mem_insert_self a ({b} : Finset V)))
  have h₂ : Disjoint (oddEdgePairs G X ∪ oddEdgePairs G Y) (oddCrossPairs G X Y) := by
    apply Finset.disjoint_left.mpr
    intro S h hxy
    obtain ⟨a,b,ha,hb,_,he⟩ := (odd_mem_crossPairs G X Y S).mp hxy
    rcases mem_union.mp h with h|h
    · have hSub := (mem_powersetCard.mp (mem_filter.mp h).1).1
      exact Finset.disjoint_left.mp hXY (hSub (he.symm ▸ mem_insert_of_mem (mem_singleton_self b))) hb
    · have hSub := (mem_powersetCard.mp (mem_filter.mp h).1).1
      exact Finset.disjoint_left.mp hXY ha (hSub (he.symm ▸ mem_insert_self a ({b} : Finset V)))
  rw [odd_edgePairs_union,card_union_of_disjoint h₂,card_union_of_disjoint h₁,
    odd_crossPairs_card G X Y hXY]

omit [Fintype V] in
theorem odd_edgePairs_card_le_choose (G : SimpleGraph V) (X : Finset V) :
    (oddEdgePairs G X).card ≤ X.card.choose 2 := by
  classical
  unfold oddEdgePairs
  rw [←card_powersetCard]
  exact card_filter_le _ _

theorem odd_edgePairs_charge_low_degree (G : SimpleGraph V) (X H : Finset V)
    (hH : H ⊆ X) (s : ℕ)
    (hDeg : ∀ v ∈ X \ H, (cutNbrs G v ∩ X).card ≤ s) :
    (oddEdgePairs G X).card ≤ H.card.choose 2+s*(X.card-H.card) := by
  let L := X \ H
  let E (w : V) := ((cutNbrs G w) ∩ X).image (fun v => ({w,v} : Finset V))
  have hSub : oddEdgePairs G X ⊆ oddEdgePairs G H ∪ L.biUnion E := by
    intro S hS
    obtain ⟨u,v,hu,hv,had,rfl⟩ := (odd_mem_edgePairs G X S).mp hS
    by_cases huH : u∈H
    · by_cases hvH : v∈H
      · exact mem_union_left _ ((odd_mem_edgePairs G H _).mpr ⟨u,v,huH,hvH,had,rfl⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,hvH⟩,
          mem_image.mpr ⟨u,mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,hu⟩,pair_comm _ _⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨hu,huH⟩,
        mem_image.mpr ⟨v,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hv⟩,rfl⟩⟩)
  calc
    (oddEdgePairs G X).card ≤ (oddEdgePairs G H ∪ L.biUnion E).card := card_le_card hSub
    _ ≤ (oddEdgePairs G H).card+(L.biUnion E).card := card_union_le _ _
    _ ≤ H.card.choose 2+∑ w∈L, (E w).card := Nat.add_le_add (odd_edgePairs_card_le_choose G H) card_biUnion_le
    _ ≤ H.card.choose 2+∑ _w∈L, s := by
      apply Nat.add_le_add_left
      exact sum_le_sum (fun w hw => card_image_le.trans (hDeg w hw))
    _ = H.card.choose 2+s*(X.card-H.card) := by
      rw [sum_const_nat (m:=s) (fun _ _ => rfl)]
      change _ + (X \ H).card*s = _
      rw [card_sdiff_of_subset hH, Nat.mul_comm]

theorem odd_triangle_count_high_partition_cap
    (G : SimpleGraph V) (v : V) (X Y L : Finset V)
    (hXY : Disjoint X Y)
    (hCover : cutNbrs G v ⊆ (X ∪ Y) ∪ L)
    (hBudget : ∑ l ∈ L, ((cutNbrs G l).card-1) ≤ 1) :
    triangleCount G v ≤ (oddEdgePairs G X).card+(oddEdgePairs G Y).card+
      (∑ x∈X,(cutNbrs G x ∩ Y).card)+1 := by
  classical
  let I := incidentPairImage G v
  let Q := I.filter (fun S => Disjoint S L)
  let W := I.filter (fun S => ¬ Disjoint S L)
  have hQ : Q ⊆ oddEdgePairs G (X ∪ Y) := by
    intro P hp
    obtain ⟨hI,hD⟩ := mem_filter.mp hp
    have hSub := (mem_powersetCard.mp (incidentPairImage_sub G v hI)).1
    have hpE : P ∈ oddEdgePairs G (cutNbrs G v) := by rwa [← odd_incidentPairImage_eq_edgePairs]
    obtain ⟨x,y,hx,hy,had,rfl⟩ := (odd_mem_edgePairs G _ _).mp hpE
    have hxC : x ∈ X ∪ Y := (mem_union.mp (hCover hx)).resolve_right (fun h =>
      disjoint_left.mp hD (mem_insert_self _ _) h)
    have hyC : y ∈ X ∪ Y := (mem_union.mp (hCover hy)).resolve_right (fun h =>
      disjoint_left.mp hD (mem_insert_of_mem (mem_singleton_self _)) h)
    exact (odd_mem_edgePairs G _ _).mpr ⟨x,y,hxC,hyC,had,rfl⟩
  have hW : W ⊆ L.biUnion (fun l => I.filter (fun S => l∈S)) := by
    intro S hs
    obtain ⟨hI,hD⟩ := mem_filter.mp hs
    have hex : ∃ l∈L, l∈S := by
      by_contra h
      exact hD (disjoint_left.mpr (fun l hS hL => h ⟨l,hL,hS⟩))
    obtain ⟨l,hl,hlS⟩ := hex
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨hI,hlS⟩⟩
  have hOne : W.card ≤ 1 := by
    apply (card_le_card hW).trans (card_biUnion_le.trans ?_)
    apply (sum_le_sum ?_).trans hBudget
    intro l hl
    by_cases hlN : l∈cutNbrs G v
    · exact incidentPairs_through_neighbor_card G v l hlN
    · have hEmpty : (I.filter (fun S => l∈S)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hS
        obtain ⟨hI,hIl⟩ := mem_filter.mp hS
        exact hlN ((mem_powersetCard.mp (incidentPairImage_sub G v hI)).1 hIl)
      simp [hEmpty]
  have hSplit := card_filter_add_card_filter_not (s:=I) (p:=fun S => Disjoint S L)
  change Q.card+W.card=I.card at hSplit
  change _ = (incidentPairImage G v).card at hSplit
  rw [incidentPairImage_card] at hSplit
  have hQCard := card_le_card hQ
  rw [odd_edgePairs_card_union G X Y hXY] at hQCard
  omega

omit [Fintype V] in
theorem odd_two_vertex_edgePairs_card (G : SimpleGraph V)
    {a b : V} (hab : a ≠ b) :
    (oddEdgePairs G {a,b}).card = (by classical exact if G.Adj a b then 1 else 0) := by
  classical
  have hPair (S : Finset V) (hs : S ∈ oddEdgePairs G {a,b}) : S={a,b} := by
    obtain ⟨hS,_⟩ := mem_filter.mp hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
    exact eq_of_subset_of_card_le hsub (by simp [hcard,hab])
  by_cases h : G.Adj a b
  · have he : oddEdgePairs G {a,b} = {{a,b}} := by
      ext S
      simp only [mem_singleton]
      constructor
      · exact hPair S
      · rintro rfl
        exact (odd_mem_edgePairs G _ _).mpr ⟨a,b,by simp,by simp,h,rfl⟩
    simp [he,h]
  · have he : oddEdgePairs G {a,b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hPairS := hPair S hS
      subst S
      have hcl := (mem_filter.mp hS).2
      exact h (hcl (by simp) (by simp) hab)
    simp [he,h]

theorem odd_triple_external_triangle_formula
    (G : SimpleGraph V) (B : Finset V) {p q r : V}
    (hq : q ∉ B) (hr : r ∉ B) (hqr : G.Adj q r)
    (X Y Z : Finset V) (hX : X ⊆ B)
    (hP : cutNbrs G p = ({q,r} : Finset V) ∪ X)
    (hQ : cutNbrs G q ∩ B = Y) (hR : cutNbrs G r ∩ B = Z) :
    triangleCount G p = 1+(X∩Y).card+(X∩Z).card+(oddEdgePairs G X).card := by
  classical
  have hD : Disjoint ({q,r} : Finset V) X := Finset.disjoint_left.mpr (by
    intro v hv hv'
    rcases (by simpa only [mem_insert,mem_singleton] using hv : v=q ∨ v=r) with rfl|rfl
    · exact hq (hX hv')
    · exact hr (hX hv'))
  have hQX : cutNbrs G q ∩ X = X∩Y := by
    rw [←hQ]
    ext w
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.2,h.1,hX h.2⟩,fun h => ⟨h.2.1,h.1⟩⟩
  have hRX : cutNbrs G r ∩ X = X∩Z := by
    rw [←hR]
    ext w
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.2,h.1,hX h.2⟩,fun h => ⟨h.2.1,h.1⟩⟩
  rw [odd_triangleCount_eq_edgePairs,hP,odd_edgePairs_card_union _ _ _ hD,
    odd_two_vertex_edgePairs_card G hqr.ne,if_pos hqr]
  rw [sum_insert (by simp [hqr.ne]),sum_singleton,hQX,hRX]
  omega

theorem odd_degree_one_edges_double_card_le (G : SimpleGraph V) (S : Finset V)
    (hDeg : ∀ v ∈ S, (cutNbrs G v ∩ S).card ≤ 1) :
    2*(oddEdgePairs G S).card ≤ S.card := by
  classical
  let E := oddEdgePairs G S
  have hSub (P : Finset V) (h : P ∈ E) : P ⊆ S :=
    (mem_powersetCard.mp (mem_filter.mp h).1).1
  have hCard (P : Finset V) (h : P ∈ E) : P.card=2 :=
    (mem_powersetCard.mp (mem_filter.mp h).1).2
  have hOther (P : Finset V) (h : P ∈ E) (v : V) (hv : v∈P) :
      ∃ w ∈ (cutNbrs G v ∩ S), P={v,w} := by
    obtain ⟨x,y,hx,hy,had,he⟩ := (odd_mem_edgePairs G S P).mp h
    have he' := he ▸ hv
    rcases (by simpa only [mem_insert,mem_singleton] using he' : v=x ∨ v=y) with rfl|rfl
    · exact ⟨y,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hy⟩,he⟩
    · exact ⟨x,mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,hx⟩,he.trans (pair_comm _ _)⟩
  have hDis : (E : Set (Finset V)).PairwiseDisjoint id := by
    intro P hP Q hQ hNe
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    have hPS : P∈E := mem_coe.mp hP
    have hQS : Q∈E := mem_coe.mp hQ
    obtain ⟨w,hw,he⟩ := hOther P hPS v hvP
    obtain ⟨z,hz,hf⟩ := hOther Q hQS v hvQ
    have hzW := card_le_one.mp (hDeg v (hSub P hPS hvP)) w hw z hz
    exact hNe (he.trans ((hzW ▸ hf).symm))
  have hU : E.biUnion id ⊆ S := by
    intro v hv
    obtain ⟨P,hP,hvP⟩ := mem_biUnion.mp hv
    exact hSub P hP hvP
  have hB := card_le_card hU
  rw [card_biUnion hDis] at hB
  change (∑ P ∈ E, P.card) ≤ S.card at hB
  rw [sum_const_nat (m:=2) (fun P hP=>hCard P hP)] at hB
  simpa only [Nat.mul_comm] using hB

#print axioms odd_degree_one_edges_double_card_le
#print axioms odd_two_vertex_edgePairs_card
#print axioms odd_triple_external_triangle_formula
#print axioms odd_triangle_count_high_partition_cap
#print axioms odd_edgePairs_card_union
#print axioms odd_edgePairs_charge_low_degree
#print axioms odd_triangleCount_eq_edgePairs
#print axioms odd_edgePairs_union
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset
variable {V : Type*} [DecidableEq V]

theorem odd_triple_count_set_arithmetic
    (xy xz yz eX eY eZ : ℕ)
    (hxy : xy ≤ 1) (hxz : xz ≤ 1) (hyz : yz ≤ 1)
    (heX : eX ≤ 1) (heY : eY ≤ 1) (heZ : eZ ≤ 1)
    (nx ny nz : ℕ)
    (hx : nx = 1+xy+xz+eX) (hy : ny = 1+xy+yz+eY) (hz : nz = 1+xz+yz+eZ)
    (hminX : 2 ≤ nx) (hminY : 2 ≤ ny) (hminZ : 2 ≤ nz)
    (hneXY : nx ≠ ny) (hneXZ : nx ≠ nz) (hneYZ : ny ≠ nz) :
    (nx=2 ∨ ny=2 ∨ nz=2) ∧ (nx=3 ∨ ny=3 ∨ nz=3) ∧ (nx=4 ∨ ny=4 ∨ nz=4) := by
  refine ⟨?_,?_,?_⟩ <;> omega

theorem odd_triple_intersection_path_arithmetic
    (xy xz yz eX eY eZ : ℕ)
    (hxy : xy ≤ 1) (hxz : xz ≤ 1) (hyz : yz ≤ 1)
    (heX : eX ≤ 1) (heY : eY ≤ 1) (heZ : eZ ≤ 1)
    (hx : 2 = 1+xy+xz+eX) (hy : 4 = 1+xy+yz+eY) (hz : 3 = 1+xz+yz+eZ) :
    xy=1 ∧ xz=0 ∧ yz=1 ∧ eX=0 ∧ eY=1 ∧ eZ=1 := by
  omega

/-- Local finite incidence certificate for the saturated heavy/nonbranching case.
Indices 0,1,2,3 denote the four B sites a,b,c,d in path order.
J is the set of row-three sites; S is the set neighboring the heavy vertex. -/
theorem odd_heavy_two_row_three_if_outer_row_three :
    ∀ J S : Finset (Fin 4),
    (0 : Fin 4) ∈ J → (3 : Fin 4) ∈ J → 3 ≤ S.card →
    ((1 : Fin 4) ∈ S → ∃ v∈J∩S, v=0 ∨ v=2) →
    ((2 : Fin 4) ∈ S → ∃ v∈J∩S, v=1 ∨ v=3) →
    2 ≤ (J∩S).card := by
  decide +kernel

theorem odd_two_sets_path_extract (X Y Z : Finset V)
    (hX : X.card=2) (hY : Y.card=2) (hZ : Z.card=2)
    (hXY : (X∩Y).card=1) (hXZ : (X∩Z).card=0) (hYZ : (Y∩Z).card=1) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      X={a,b} ∧ Y={b,c} ∧ Z={c,d} := by
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (X∩Y).card)
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < (Y∩Z).card)
  have hDis : Disjoint X Z := by
    apply disjoint_left.mpr
    intro w hwX hwZ
    have hP := card_pos.mpr ⟨w,mem_inter.mpr ⟨hwX,hwZ⟩⟩
    omega
  obtain ⟨hbX,hbY⟩ := mem_inter.mp hb
  obtain ⟨hcY,hcZ⟩ := mem_inter.mp hc
  have hbc : b ≠ c := fun he => disjoint_left.mp hDis hbX (he ▸ hcZ)
  have hYE : Y={b,c} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hbY (singleton_subset_iff.mpr hcY)) ?_
    simp [hbc,hY]
  obtain ⟨a,ha⟩ := card_pos.mp (by rw [card_erase_of_mem hbX,hX]; decide : 0<(X.erase b).card)
  obtain ⟨d,hd⟩ := card_pos.mp (by rw [card_erase_of_mem hcZ,hZ]; decide : 0<(Z.erase c).card)
  obtain ⟨hab,haX⟩ := mem_erase.mp ha
  obtain ⟨hdc,hdZ⟩ := mem_erase.mp hd
  have hXE : X={a,b} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset haX (singleton_subset_iff.mpr hbX)) ?_
    simp [hab,hX]
  have hZE : Z={c,d} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hcZ (singleton_subset_iff.mpr hdZ)) ?_
    simp [hdc.symm,hZ]
  exact ⟨a,b,c,d,hab,(fun e => disjoint_left.mp hDis haX (e ▸ hcZ)),
    (fun e => disjoint_left.mp hDis haX (e ▸ hdZ)),hbc,
    (fun e => disjoint_left.mp hDis hbX (e ▸ hdZ)),hdc.symm,hXE,hYE,hZE⟩

#print axioms odd_two_sets_path_extract
#print axioms odd_triple_intersection_path_arithmetic
#print axioms odd_heavy_two_row_three_if_outer_row_three
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_triangleCount_le_of_equiv
    (G : SimpleGraph V) (f : V ≃ V) (hf : ∀ x y, G.Adj x y → G.Adj (f x) (f y)) (v : V) :
    triangleCount G v ≤ triangleCount G (f v) := by
  classical
  rw [←triangleFamily_card,←triangleFamily_card]
  apply card_le_card_of_injOn (fun S => S.map f.toEmbedding)
  · intro S hS
    obtain ⟨hC,hv⟩ := mem_triangleFamily.mp hS
    refine mem_triangleFamily.mpr ⟨⟨?_,by rw [card_map,hC.card_eq]⟩,mem_map.mpr ⟨v,hv,rfl⟩⟩
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    exact hf x y (hC.isClique hx hy (fun he => hab (congrArg f he)))
  · intro S _ T _ h
    exact map_injective _ h

theorem odd_triangleCount_of_equiv
    (G : SimpleGraph V) (f : V ≃ V) (hf : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y) (v : V) :
    triangleCount G (f v) = triangleCount G v := by
  apply le_antisymm ?_ (odd_triangleCount_le_of_equiv G f (fun x y => (hf x y).mpr) v)
  have hb : ∀ x y, G.Adj x y → G.Adj (f.symm x) (f.symm y) := by
    intro x y h
    apply (hf (f.symm x) (f.symm y)).mp
    simpa only [Equiv.apply_symm_apply] using h
  simpa only [Equiv.symm_apply_apply] using odd_triangleCount_le_of_equiv G f.symm hb (f v)

theorem odd_closed_twins_triangleCount
    (G : SimpleGraph V) (p q : V) (_hpq : p ≠ q)
    (ht : ∀ v, v ≠ p → v ≠ q → (G.Adj p v ↔ G.Adj q v)) :
    triangleCount G p = triangleCount G q := by
  classical
  have h (x y : V) : G.Adj (Equiv.swap p q x) (Equiv.swap p q y) ↔ G.Adj x y := by
    by_cases hx : x=p
    · subst x
      by_cases hy : y=p
      · subst y
        simp
      · by_cases hyq : y=q
        · subst y
          simp [adj_comm]
        · simpa [Equiv.swap_apply_def,hy,hyq] using (ht y hy hyq).symm
    · by_cases hxq : x=q
      · subst x
        by_cases hy : y=p
        · subst y
          simp [adj_comm]
        · by_cases hyq : y=q
          · subst y
            simp
          · simpa [Equiv.swap_apply_def,hy,hyq,_hpq.symm] using ht y hy hyq
      · by_cases hy : y=p
        · subst y
          simpa [Equiv.swap_apply_def,hx,hxq,adj_comm] using (ht x hx hxq).symm
        · by_cases hyq : y=q
          · subst y
            simpa [Equiv.swap_apply_def,hx,hxq,_hpq.symm,adj_comm] using ht x hx hxq
          · simp [Equiv.swap_apply_def,hx,hxq,hy,hyq]
  simpa using (odd_triangleCount_of_equiv G (Equiv.swap p q) h p).symm

#print axioms odd_closed_twins_triangleCount
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem odd_inter_card_le_one_of_two_ne {X Y : Finset V}
    (hX : X.card=2) (hY : Y.card=2) (hne : X ≠ Y) : (X∩Y).card ≤ 1 := by
  by_contra hh
  have hL : X.card ≤ (X∩Y).card := by omega
  have hR : Y.card ≤ (X∩Y).card := by omega
  exact hne ((eq_of_subset_of_card_le inter_subset_left hL).symm.trans
    (eq_of_subset_of_card_le inter_subset_right hR))

theorem odd_triple_ordered_neighborhood_data
    (G : SimpleGraph V) (B : Finset V) {p q r : V}
    (hp : p ∉ B) (hq : q ∉ B) (hr : r ∉ B)
    (hpq : G.Adj p q) (hpr : G.Adj p r) (hqr : G.Adj q r)
    (X Y Z : Finset V) (hX : X ⊆ B) (hY : Y ⊆ B) (hZ : Z ⊆ B)
    (hXC : X.card=2) (hYC : Y.card=2) (hZC : Z.card=2)
    (hP : cutNbrs G p = ({q,r} : Finset V) ∪ X)
    (hQ : cutNbrs G q = ({p,r} : Finset V) ∪ Y)
    (hR : cutNbrs G r = ({p,q} : Finset V) ∪ Z)
    (htP : triangleCount G p=2) (htQ : triangleCount G q=4) (htR : triangleCount G r=3) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      X={a,b} ∧ Y={b,c} ∧ Z={c,d} ∧ ¬G.Adj a b ∧ G.Adj b c ∧ G.Adj c d := by
  classical
  have hNoTwins (u v t : V) (_huv : u≠v) (I J : Finset V)
      (hu : cutNbrs G u = {v,t} ∪ I) (hv : cutNbrs G v = {u,t} ∪ J)
      (hne : triangleCount G u ≠ triangleCount G v) : I ≠ J := by
    intro e
    subst J
    apply hne (odd_closed_twins_triangleCount G u v _huv ?_)
    intro w hwu hwv
    rw [←mem_cutNbrs,←mem_cutNbrs,hu,hv]
    simp [hwu,hwv]
  have hXY := odd_inter_card_le_one_of_two_ne hXC hYC
    (hNoTwins p q r hpq.ne X Y hP hQ (by omega))
  have hXZ := odd_inter_card_le_one_of_two_ne hXC hZC
    (hNoTwins p r q hpr.ne X Z (by simpa only [pair_comm] using hP) hR (by omega))
  have hYZ := odd_inter_card_le_one_of_two_ne hYC hZC
    (hNoTwins q r p hqr.ne Y Z (by simpa only [pair_comm] using hQ)
      (by simpa only [pair_comm] using hR) (by omega))
  have hInt (t u v : V) (hu : u∉B) (hv : v∉B) (S : Finset V) (hS : S⊆B)
      (he : cutNbrs G t = ({u,v} : Finset V) ∪ S) : cutNbrs G t ∩ B = S := by
    rw [he]
    ext w
    simp only [mem_inter,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨((rfl|rfl)|h),hw⟩
      · exact (hu hw).elim
      · exact (hv hw).elim
      · exact h
    · exact fun h => ⟨Or.inr h,hS h⟩
  have hP' := hInt p q r hq hr X hX hP
  have hQ' := hInt q p r hp hr Y hY hQ
  have hR' := hInt r p q hp hq Z hZ hR
  have hCountP := odd_triple_external_triangle_formula G B hq hr hqr X Y Z hX hP hQ' hR'
  have hCountQ := odd_triple_external_triangle_formula G B hp hr hpr Y X Z hY hQ hP' hR'
  have hCountR := odd_triple_external_triangle_formula G B hp hq hpq Z X Y hZ hR hP' hQ'
  rw [htP] at hCountP
  rw [htQ,inter_comm Y X] at hCountQ
  rw [htR,inter_comm Z X,inter_comm Z Y] at hCountR
  have hC1 : (oddEdgePairs G X).card ≤ 1 := (odd_edgePairs_card_le_choose G X).trans (by rw [hXC]; decide)
  have hC2 : (oddEdgePairs G Y).card ≤ 1 := (odd_edgePairs_card_le_choose G Y).trans (by rw [hYC]; decide)
  have hC3 : (oddEdgePairs G Z).card ≤ 1 := (odd_edgePairs_card_le_choose G Z).trans (by rw [hZC]; decide)
  obtain ⟨hxy,hxz,hyz,heX,heY,heZ⟩ := odd_triple_intersection_path_arithmetic _ _ _ _ _ _
    hXY hXZ hYZ hC1 hC2 hC3 hCountP hCountQ hCountR
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hXE,hYE,hZE⟩ :=
    odd_two_sets_path_extract X Y Z hXC hYC hZC hxy hxz hyz
  rw [hXE,odd_two_vertex_edgePairs_card G hab] at heX
  rw [hYE,odd_two_vertex_edgePairs_card G hbc] at heY
  rw [hZE,odd_two_vertex_edgePairs_card G hcd] at heZ
  have hNoAB : ¬G.Adj a b := by by_contra h; simp [h] at heX
  have hBC : G.Adj b c := by by_contra h; simp [h] at heY
  have hCD : G.Adj c d := by by_contra h; simp [h] at heZ
  exact ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hXE,hYE,hZE,hNoAB,hBC,hCD⟩

#print axioms odd_triple_ordered_neighborhood_data
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_three_sites_pairwise_count_bounds
    (G : SimpleGraph V) (B D : Finset V)
    (hD : D.card=3) (hBD : Disjoint B D)
    (hExt : ∀ v ∈ D, cutNbrs G v = (D.erase v) ∪ (cutNbrs G v ∩ B))
    (hExtC : ∀ v ∈ D, (cutNbrs G v ∩ B).card=2)
    (hClique : G.IsClique (D : Set V))
    (hCount : ∀ v∈D, 2≤triangleCount G v)
    (hInj : Set.InjOn (triangleCount G) (D : Set V)) :
    D.image (triangleCount G) = ({2,3,4} : Finset ℕ) := by
  classical
  have hExtNe (u v : V) (hu : u ∈ D) (hv : v ∈ D) (hne : u≠v) :
      (cutNbrs G u ∩ B) ≠ (cutNbrs G v ∩ B) := by
    intro he
    have heq : triangleCount G u = triangleCount G v := by
      apply odd_closed_twins_triangleCount G u v hne
      intro w hwu hwv
      rw [←mem_cutNbrs,←mem_cutNbrs,hExt u hu,hExt v hv,he]
      simp [hwu,hwv]
    exact hne (hInj hu hv heq)
  have hMax (v : V) (hv : v∈D) : triangleCount G v ≤ 4 := by
    have hDel : (D.erase v).card=2 := by rw [card_erase_of_mem hv,hD]
    obtain ⟨u,w,huw,he⟩ := card_eq_two.mp hDel
    have huE : u∈D.erase v := by rw [he]; simp
    have hwE : w∈D.erase v := by rw [he]; simp
    obtain ⟨huv,hu⟩ := mem_erase.mp huE
    obtain ⟨hwv,hw⟩ := mem_erase.mp hwE
    let X := cutNbrs G v ∩ B
    let Y := cutNbrs G u ∩ B
    let Z := cutNbrs G w ∩ B
    have hQ : cutNbrs G v = {u,w} ∪ X := by rw [hExt v hv,he]
    have hEq := odd_triple_external_triangle_formula G B (fun h => Finset.disjoint_left.mp hBD h hu)
      (fun h => Finset.disjoint_left.mp hBD h hw) (hClique hu hw huw) X Y Z inter_subset_right hQ rfl rfl
    have hXY : (X∩Y).card ≤1 := odd_inter_card_le_one_of_two_ne (hExtC v hv) (hExtC u hu)
      (hExtNe v u hv hu huv.symm)
    have hXZ : (X∩Z).card ≤1 := odd_inter_card_le_one_of_two_ne (hExtC v hv) (hExtC w hw)
      (hExtNe v w hv hw hwv.symm)
    have hE : (oddEdgePairs G X).card ≤1 := (odd_edgePairs_card_le_choose G X).trans
      (by change (cutNbrs G v ∩ B).card.choose 2 ≤ 1; rw [hExtC v hv]; decide)
    omega
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    have hLo := hCount v hv
    have hHi := hMax v hv
    simp only [mem_insert,mem_singleton]
    omega
  · rw [card_image_of_injOn hInj,hD]
    decide

end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_retain_one_omit_three_forces_row_three
    (G : SimpleGraph V) (B L : Finset V) (k : V) (hk : k ∈ B)
    (hDis : Disjoint B L) (hLC : L.card = 3)
    (hBs : B.card+2 = ((countSet G).card+1)/2) (hF : Fails G)
    (hRow : ∀ v ∈ B.erase k, 3 ≤ ((cutNbrs G v) \ B).card)
    (hLoss : ∀ v ∈ B.erase k, (cutNbrs G v ∩ L).card ≤ 2)
    (hFresh : ∀ w ∈ L, ∃ u v : V,
      u ∉ (B.erase k ∪ L) ∧ v ∉ (B.erase k ∪ L) ∧
      u ≠ v ∧ G.Adj w u ∧ G.Adj w v) :
    ∃ v ∈ B.erase k, ((cutNbrs G v) \ B).card=3 ∧ (cutNbrs G v ∩ L).card=2 := by
  by_contra hn
  classical
  let O := B.erase k ∪ L
  have hD : Disjoint (B.erase k) L := hDis.mono_left (erase_subset _ _)
  have hCard : O.card = B.card+2 := by
    change (B.erase k ∪ L).card = _
    rw [card_union_of_disjoint hD,card_erase_of_mem hk,hLC]
    have hPos : 0 < B.card := card_pos.mpr ⟨k,hk⟩
    omega
  apply hF
  refine ⟨O,?_,by omega⟩
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · let N := cutNbrs G v \ B
    have hEq : N ∩ L = cutNbrs G v ∩ L := by
      ext w
      simp only [N,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
        ⟨⟨h.1,fun hB => disjoint_left.mp hDis hB h.2⟩,h.2⟩⟩
    have hAdd := card_sdiff_add_card_inter N L
    rw [hEq] at hAdd
    have hLower : 3 ≤ N.card := hRow v hv
    have hUpper := hLoss v hv
    have hUseful : 1 < (N \ L).card := by
      by_contra hBad
      apply hn
      refine ⟨v,hv,?_,?_⟩
      · change N.card = 3
        omega
      · omega
    obtain ⟨u,hu,w,hw,huw⟩ := one_lt_card.mp hUseful
    have hRet (x : V) (hx : x ∈ N \ L) : x ∉ O ∧ G.Adj v x := by
      obtain ⟨hxN,hxL⟩ := mem_sdiff.mp hx
      obtain ⟨hxAdj,hxB⟩ := mem_sdiff.mp hxN
      exact ⟨fun hh => (mem_union.mp hh).elim (fun he => hxB (mem_erase.mp he).2) hxL,
        mem_cutNbrs.mp hxAdj⟩
    exact ⟨u,w,(hRet u hu).1,(hRet w hw).1,huw,(hRet u hu).2,(hRet w hw).2⟩
  · exact hFresh v hv

omit [Fintype V] [DecidableEq V] in
theorem odd_distinct_high_heavy_card
    (S : Finset V) (f : V → ℕ) (k : ℕ)
    (hInj : Set.InjOn f (S : Set V))
    (hMin : ∀ v ∈ S, 2 ≤ f v) :
    S.card - (k-1) ≤ (S.filter (fun v => k < f v)).card := by
  let T := S.filter (fun v => ¬ k < f v)
  have hSubset : T.image f ⊆ Finset.Icc 2 k := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    exact Finset.mem_Icc.mpr ⟨hMin v hv,Nat.le_of_not_gt ht⟩
  have hBound := card_le_card hSubset
  rw [card_image_of_injOn (hInj.mono (show (T : Set V) ⊆ (S : Set V) from
    fun _ hv => mem_coe.mpr (mem_filter.mp (mem_coe.mp hv)).1)),Nat.card_Icc] at hBound
  have hSplit := card_filter_add_card_filter_not (s:=S) (p:=fun v => k < f v)
  change (S.filter (fun v => k < f v)).card + T.card = S.card at hSplit
  omega

theorem odd_order33_t31_h29_heavy_card
    (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=31)
    (hh : (highVertices G).card=29) (k : ℕ) :
    29-(k-1) ≤ ((highVertices G).filter (fun v => k < triangleCount G v)).card := by
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  simpa only [hh] using odd_distinct_high_heavy_card (highVertices G) (triangleCount G) k hInj hMin

theorem odd_cover_card_le_incidence
    (G : SimpleGraph V) (K D : Finset V)
    (hCover : ∀ v ∈ D, ∃ w ∈ K, G.Adj w v) :
    D.card ≤ ∑ w ∈ K, (cutNbrs G w ∩ D).card := by
  classical
  have hSub : D ⊆ K.biUnion (fun w => cutNbrs G w ∩ D) := by
    intro v hv
    obtain ⟨w,hw,ha⟩ := hCover v hv
    exact mem_biUnion.mpr ⟨w,hw,mem_inter.mpr ⟨mem_cutNbrs.mpr ha,hv⟩⟩
  exact (card_le_card hSub).trans card_biUnion_le

theorem odd_disjoint_incidence_caps
    (G : SimpleGraph V) (K H D : Finset V) (hHD : Disjoint H D)
    (cap : V → ℕ)
    (hCap : ∀ w ∈ K, (cutNbrs G w ∩ (H ∪ D)).card ≤ cap w) :
    (∑ w ∈ K, (cutNbrs G w ∩ H).card) + (∑ w ∈ K, (cutNbrs G w ∩ D).card)
      ≤ ∑ w ∈ K, cap w := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w hw
  have hD : Disjoint (cutNbrs G w ∩ H) (cutNbrs G w ∩ D) :=
    hHD.mono inter_subset_right inter_subset_right
  have h := hCap w hw
  rw [Finset.inter_union_distrib_left, card_union_of_disjoint hD] at h
  exact h

theorem odd_split_pools_incidence_budget
    (G : SimpleGraph V) (K₁ K₂ H D : Finset V)
    (hK : Disjoint K₁ K₂) (hHD : Disjoint H D)
    (hH₁ : ∀ v ∈ H, ∃ w ∈ K₁, G.Adj w v)
    (hH₂ : ∀ v ∈ H, ∃ w ∈ K₂, G.Adj w v)
    (hD : ∀ v ∈ D, ∃ w ∈ K₁ ∪ K₂, G.Adj w v)
    (cap : V → ℕ)
    (hCap : ∀ w ∈ K₁ ∪ K₂, (cutNbrs G w ∩ (H ∪ D)).card ≤ cap w) :
    2*H.card+D.card ≤ ∑ w ∈ K₁ ∪ K₂, cap w := by
  have h₁ := odd_cover_card_le_incidence G K₁ H hH₁
  have h₂ := odd_cover_card_le_incidence G K₂ H hH₂
  have h₃ := odd_cover_card_le_incidence G (K₁ ∪ K₂) D hD
  have h := odd_disjoint_incidence_caps G (K₁ ∪ K₂) H D hHD cap hCap
  rw [sum_union hK] at h
  omega

theorem odd_pair_swap_forces_actual_blocker
    (G : SimpleGraph V) (B : Finset V) (hF : Fails G)
    (hBs : B.card+2 = ((countSet G).card+1)/2)
    {k p q w m n : V} (hk : k ∈ B) (hP : p ∉ B) (hQ : q ∉ B) (hW : w ∉ B)
    (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w)
    (hRow : ∀ v ∈ B.erase k, 3 ≤ ((cutNbrs G v) \ B).card)
    (hNbrP : cutNbrs G p ∩ B = {k,m}) (hNbrQ : cutNbrs G q ∩ B = {k,n})
    (hmn : m ≠ n)
    (hFresh : ∀ t ∈ ({p,q,w} : Finset V), ∃ u v : V,
      u ∉ (B.erase k ∪ {p,q,w}) ∧ v ∉ (B.erase k ∪ {p,q,w}) ∧
      u ≠ v ∧ G.Adj t u ∧ G.Adj t v) :
    ∃ v ∈ ({m,n} : Finset V), ((cutNbrs G v) \ B).card=3 ∧ G.Adj v w := by
  classical
  let L : Finset V := {p,q,w}
  have hD : Disjoint B L := disjoint_left.mpr (by
    intro v hv ht
    rcases (by simpa [L] using ht : v=p ∨ v=q ∨ v=w) with rfl | rfl | rfl
    · exact hP hv
    · exact hQ hv
    · exact hW hv)
  have hLC : L.card=3 := by simp [L,hpq,hpw,hqw]
  have hNo (v : V) (hv : v ∈ B.erase k) : ¬ (G.Adj v p ∧ G.Adj v q) := by
    rintro ⟨hp,hq⟩
    have h₁ := mem_inter.mpr ⟨mem_cutNbrs.mpr hp.symm,(mem_erase.mp hv).2⟩
    have h₂ := mem_inter.mpr ⟨mem_cutNbrs.mpr hq.symm,(mem_erase.mp hv).2⟩
    rw [hNbrP,mem_insert,mem_singleton] at h₁
    rw [hNbrQ,mem_insert,mem_singleton] at h₂
    have hn := (mem_erase.mp hv).1
    exact hmn ((h₁.resolve_left hn).symm.trans (h₂.resolve_left hn))
  have hLoss (v : V) (hv : v ∈ B.erase k) : (cutNbrs G v ∩ L).card ≤ 2 := by
    obtain hp | hp := not_and_or.mp (hNo v hv)
    · have hSub : cutNbrs G v ∩ L ⊆ ({q,w} : Finset V) := by
        intro t ht
        obtain ⟨hN,hT⟩ := mem_inter.mp ht
        rcases (by simpa [L] using hT : t=p ∨ t=q ∨ t=w) with rfl | rfl | rfl
        · exact (hp (mem_cutNbrs.mp hN)).elim
        · simp
        · simp
      exact (card_le_card hSub).trans (by simp [hqw])
    · have hSub : cutNbrs G v ∩ L ⊆ ({p,w} : Finset V) := by
        intro t ht
        obtain ⟨hN,hT⟩ := mem_inter.mp ht
        rcases (by simpa [L] using hT : t=p ∨ t=q ∨ t=w) with rfl | rfl | rfl
        · simp
        · exact (hp (mem_cutNbrs.mp hN)).elim
        · simp
      exact (card_le_card hSub).trans (by simp [hpw])
  obtain ⟨v,hv,hvR,hvLoss⟩ := odd_retain_one_omit_three_forces_row_three
    G B L k hk hD hLC hBs hF hRow hLoss hFresh
  by_cases hp : G.Adj v p
  · have hpK := mem_inter.mpr ⟨mem_cutNbrs.mpr hp.symm,(mem_erase.mp hv).2⟩
    rw [hNbrP,mem_insert,mem_singleton] at hpK
    have he := hpK.resolve_left (mem_erase.mp hv).1
    refine ⟨v,mem_insert.mpr (Or.inl he),hvR,?_⟩
    by_contra hNotW
    have hNotQ : ¬ G.Adj v q := fun h => hNo v hv ⟨hp,h⟩
    have hSub : cutNbrs G v ∩ L ⊆ ({p} : Finset V) := by
      intro t ht
      obtain ⟨hN,hT⟩ := mem_inter.mp ht
      rcases (by simpa [L] using hT : t=p ∨ t=q ∨ t=w) with rfl | rfl | rfl
      · simp
      · exact (hNotQ (mem_cutNbrs.mp hN)).elim
      · exact (hNotW (mem_cutNbrs.mp hN)).elim
    have hCard := card_le_card hSub
    rw [hvLoss,card_singleton] at hCard
    omega
  · have hEq : cutNbrs G v ∩ L = ({q,w} : Finset V) := by
      apply eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨hN,hT⟩ := mem_inter.mp ht
        rcases (by simpa [L] using hT : t=p ∨ t=q ∨ t=w) with rfl | rfl | rfl
        · exact (hp (mem_cutNbrs.mp hN)).elim
        · simp
        · simp
      · simp [hvLoss,hqw]
    have hvq : q ∈ cutNbrs G v ∩ L := by rw [hEq]; simp
    have hvw : w ∈ cutNbrs G v ∩ L := by rw [hEq]; simp
    have hpK := mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_inter.mp hvq).1).symm,
      (mem_erase.mp hv).2⟩
    rw [hNbrQ,mem_insert,mem_singleton] at hpK
    have he := hpK.resolve_left (mem_erase.mp hv).1
    exact ⟨v,mem_insert.mpr (Or.inr (mem_singleton.mpr he)),hvR,mem_cutNbrs.mp (mem_inter.mp hvw).1⟩

#print axioms odd_pair_swap_forces_actual_blocker
#print axioms odd_cover_card_le_incidence
#print axioms odd_disjoint_incidence_caps
#print axioms odd_split_pools_incidence_budget
#print axioms odd_distinct_high_heavy_card
#print axioms odd_order33_t31_h29_heavy_card
#print axioms odd_retain_one_omit_three_forces_row_three
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem odd_tied_triple_path_from_cover
    (G : SimpleGraph V) (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool)
    (hBs : (highSide G c (!q)).card+2 = ((countSet G).card+1)/2) (hF : Fails G)
    (x y l : Fin 3 → V)
    (hxSide : ∀ i, x i ∈ highSide G c q) (hySide : ∀ i, y i ∈ highSide G c (!q))
    (hL : ∀ i, cutNbrs G (l i) = {x i,y i})
    (z zz : V) (hZ : cutNbrs G z = {zz})
    (hCover : ∀ v, v ∈ highVertices G ∨ (∃ i, v=l i) ∨ v=z)
    (hCount : ∀ v∈highVertices G, 2≤triangleCount G v)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hD3 : ((oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)).card=3) :
    ∃ p t r a b d e : V,
      ({p,t,r} : Finset V) = (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4) ∧
      ({a,b,d,e} : Finset V) ⊆ highSide G c (!q) ∧
      a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e ∧
      cutNbrs G p = {t,r,a,b} ∧ cutNbrs G t = {p,r,b,d} ∧ cutNbrs G r = {p,t,d,e} ∧
      triangleCount G p=2 ∧ triangleCount G t=4 ∧ triangleCount G r=3 ∧
      ¬ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
  have hDC : D.card=3 := hD3
  have hAB : Disjoint A B := highSides_disjoint G c q
  have hABun : A ∪ B = highVertices G := highSides_union G c q
  have hAD : D ⊆ A := fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).1
  have hDH : D ⊆ highVertices G := fun _ hv => (highSide_mem.mp (hAD hv)).1
  have hBD : Disjoint B D := hAB.symm.mono_right hAD
  have hClique := (odd_large_degree_four_fragiles_clique_and_cap G c hMax q hBs hF).1
  have hLP (i : Fin 3) : l i∈lowTwo G := by
    have hne : x i ≠ y i := fun he => Finset.disjoint_left.mp hAB (he ▸ hxSide i) (hySide i)
    rw [mem_lowTwo,hL i]
    simp [hne]
  have hColors (i : Fin 3) : c (x i)≠c (y i) := by
    rw [(highSide_mem.mp (hxSide i)).2,(highSide_mem.mp (hySide i)).2]
    cases q <;> decide
  have hNhigh (v : V) (hv : v∈D) : cutNbrs G v ⊆ A ∪ B := by
    have hAvoid := odd_degree_four_fragile_avoids_pendant_and_split_lows G c hMax q
      (mem_filter.mp hv).1 (mem_filter.mp hv).2
    intro w hw
    rcases hCover w with h | ⟨i,rfl⟩ | hZEq
    · rwa [hABun]
    · exact (hAvoid.2.2 (l i) (hLP i) (x i) (y i) (hL i) (hColors i) (mem_cutNbrs.mp hw)).elim
    · subst w
      have hzv := mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
      rw [hZ,mem_singleton] at hzv
      exact (hAvoid.2.1 ⟨z,hzv.symm ▸ hZ⟩).elim
  have hInt (v : V) (hv : v ∈ D) : cutNbrs G v ∩ A = D.erase v := by
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨hwv,hw⟩ := mem_erase.mp hw
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr (hClique hv hw hwv.symm),hAD hw⟩
    · have hDeg := (mem_filter.mp hv).2
      have hRow := (mem_filter.mp (mem_filter.mp hv).1).2
      have hCard : ((cutNbrs G v) \ A).card+(cutNbrs G v ∩ A).card=(cutNbrs G v).card :=
        card_sdiff_add_card_inter _ _
      change ((cutNbrs G v) \ A).card=2 at hRow
      rw [card_erase_of_mem hv,hDC]
      omega
  have hExt (v : V) (hv : v ∈ D) : cutNbrs G v = (D.erase v) ∪ (cutNbrs G v ∩ B) := by
    rw [←hInt v hv,←Finset.inter_union_distrib_left]
    exact (inter_eq_left.mpr (hNhigh v hv)).symm
  have hExtC (v : V) (hv : v ∈ D) : (cutNbrs G v ∩ B).card=2 := by
    have hD' : Disjoint (D.erase v) (cutNbrs G v ∩ B) :=
      hAB.mono ((erase_subset _ _).trans hAD) inter_subset_right
    have h := congrArg Finset.card (hExt v hv)
    rw [card_union_of_disjoint hD',card_erase_of_mem hv,hDC,(mem_filter.mp hv).2] at h
    omega
  have hImg := odd_three_sites_pairwise_count_bounds G B D hDC hBD hExt hExtC hClique
    (fun v hv => hCount v (hDH hv)) (hInj.mono (show (D : Set V) ⊆ highVertices G from hDH))
  obtain ⟨p,hp,hpT⟩ := mem_image.mp (show 2 ∈ D.image (triangleCount G) by rw [hImg]; simp)
  obtain ⟨t,ht,htT⟩ := mem_image.mp (show 4 ∈ D.image (triangleCount G) by rw [hImg]; simp)
  obtain ⟨r,hr,hrT⟩ := mem_image.mp (show 3 ∈ D.image (triangleCount G) by rw [hImg]; simp)
  have hpt : p ≠ t := fun e => by subst t; omega
  have hpr : p ≠ r := fun e => by subst r; omega
  have htr : t ≠ r := fun e => by subst r; omega
  have hDE : D={p,t,r} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hp (insert_subset ht (singleton_subset_iff.mpr hr)))
      (by simp [hpt,hpr,htr,hDC])
  have hpN : cutNbrs G p = {t,r} ∪ (cutNbrs G p ∩ B) := by
    calc
      _ = D.erase p ∪ (cutNbrs G p ∩ B) := hExt p hp
      _ = _ := by
        have he : D.erase p = ({t,r} : Finset V) := by
          rw [hDE]
          ext j
          simp only [mem_erase,mem_insert,mem_singleton]
          constructor
          · rintro ⟨h,(rfl|rfl|rfl)⟩
            · exact (h rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl|rfl)
            · exact ⟨hpt.symm,Or.inr (Or.inl rfl)⟩
            · exact ⟨hpr.symm,Or.inr (Or.inr rfl)⟩
        rw [he]
  have htN : cutNbrs G t = {p,r} ∪ (cutNbrs G t ∩ B) := by
    calc
      _ = D.erase t ∪ (cutNbrs G t ∩ B) := hExt t ht
      _ = _ := by
        have he : D.erase t = ({p,r} : Finset V) := by
          rw [hDE]
          ext j
          simp only [mem_erase,mem_insert,mem_singleton]
          constructor
          · rintro ⟨h,(rfl|rfl|rfl)⟩
            · exact Or.inl rfl
            · exact (h rfl).elim
            · exact Or.inr rfl
          · rintro (rfl|rfl)
            · exact ⟨hpt,Or.inl rfl⟩
            · exact ⟨htr.symm,Or.inr (Or.inr rfl)⟩
        rw [he]
  have hrN : cutNbrs G r = {p,t} ∪ (cutNbrs G r ∩ B) := by
    calc
      _ = D.erase r ∪ (cutNbrs G r ∩ B) := hExt r hr
      _ = _ := by
        have he : D.erase r = ({p,t} : Finset V) := by
          rw [hDE]
          ext j
          simp only [mem_erase,mem_insert,mem_singleton]
          constructor
          · rintro ⟨h,(rfl|rfl|rfl)⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (h rfl).elim
          · rintro (rfl|rfl)
            · exact ⟨hpr,Or.inl rfl⟩
            · exact ⟨htr,Or.inr (Or.inl rfl)⟩
        rw [he]
  obtain ⟨a,b,d,e,hab,had,hae,hbd,hbe,hde,hX,hY,hZ',hEdge1,hEdge2,hEdge3⟩ :=
    odd_triple_ordered_neighborhood_data G B
      (fun h => Finset.disjoint_left.mp hBD h hp)
      (fun h => Finset.disjoint_left.mp hBD h ht)
      (fun h => Finset.disjoint_left.mp hBD h hr)
      (hClique hp ht hpt) (hClique hp hr hpr) (hClique ht hr htr)
      _ _ _ inter_subset_right inter_subset_right inter_subset_right
      (hExtC p hp) (hExtC t ht) (hExtC r hr) hpN htN hrN hpT htT hrT
  have hSubX : ({a,b} : Finset V)⊆B := hX ▸ inter_subset_right
  have hSubZ : ({d,e} : Finset V)⊆B := hZ' ▸ inter_subset_right
  refine ⟨p,t,r,a,b,d,e,hDE.symm,?_,hab,had,hae,hbd,hbe,hde,?_,?_,?_,hpT,htT,hrT,hEdge1,hEdge2,hEdge3⟩
  · exact insert_subset (hSubX (by simp)) (insert_subset (hSubX (by simp))
      (insert_subset (hSubZ (by simp)) (singleton_subset_iff.mpr (hSubZ (by simp)))))
  · rw [hpN,hX]
    ext j
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  · rw [htN,hY]
    ext j
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  · rw [hrN,hZ']
    ext j
    simp only [mem_union,mem_insert,mem_singleton]
    tauto

#print axioms odd_tied_triple_path_from_cover
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_cross_pairs_le_size_product (G : SimpleGraph V) (X Y : Finset V) :
    (∑ x∈X,(cutNbrs G x ∩ Y).card) ≤ X.card*Y.card := by
  calc
    _ ≤ ∑ _x∈X, Y.card := sum_le_sum (fun _ _ => card_le_card inter_subset_right)
    _ = _ := by rw [sum_const_nat (m:=Y.card) (fun _ _ => rfl)]

theorem odd_nonbranching_neighborhood_triangle_cap
    (G : SimpleGraph V) (v : V) (X Y K L : Finset V)
    (hXY : Disjoint X Y) (hX : X.card≤1)
    (hCover : cutNbrs G v ⊆ (X∪Y)∪L) (hK : K⊆Y)
    (hKC : K.card≤2) (hRC : Y.card-K.card≤10)
    (hDeg : ∀ u ∈ Y\K, (cutNbrs G u ∩ Y).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v ≤24 := by
  have hCap := odd_triangle_count_high_partition_cap G v X Y L hXY hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hYA := odd_edgePairs_charge_low_degree G Y K hK 1 hDeg
  have hCross := odd_cross_pairs_le_size_product G X Y
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hK1 : K.card.choose 2 ≤ 1 := by
    have h := Nat.choose_le_choose 2 hKC
    exact h.trans (by decide)
  have hY12 : Y.card≤12 := by
    have h := card_le_card hK
    omega
  have hMul : X.card*Y.card≤12 := (Nat.mul_le_mul hX hY12).trans_eq (by decide)
  omega

theorem odd_regular_small_side_triangle_cap
    (G : SimpleGraph V) (v : V) (X U H L : Finset V)
    (hXY : Disjoint X U) (hX : X.card≤1)
    (hCover : cutNbrs G v ⊆ (X∪U)∪L) (hH : H⊆U)
    (hUC : U.card=12) (hHC : H.card≤2)
    (hDeg : ∀ u ∈ U\H, (cutNbrs G u ∩ U).card ≤ 1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1) ≤ 1) : triangleCount G v ≤24 := by
  have hCap := odd_triangle_count_high_partition_cap G v X U L hXY hCover hBudget
  have hXA := odd_edgePairs_card_le_choose G X
  have hUA := odd_edgePairs_charge_low_degree G U H hH 1 hDeg
  have hCross := odd_cross_pairs_le_size_product G X U
  have hX0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hMul : X.card*U.card≤12 := (Nat.mul_le_mul hX hUC.le).trans_eq (by decide)
  have hUE : (oddEdgePairs G U).card ≤ 11 := by
    by_cases hH0 : H.card=0
    · have hHE : H=∅ := card_eq_zero.mp hH0
      have hAll (u : V) (hu : u ∈ U) : (cutNbrs G u ∩ U).card ≤ 1 :=
        hDeg u (by simpa [hHE] using hu)
      have hMatch := odd_degree_one_edges_double_card_le G U hAll
      omega
    · have hH1 : H.card=1 ∨ H.card=2 := by omega
      rcases hH1 with h|h
      · rw [h,hUC] at hUA
        exact hUA.trans (by decide)
      · rw [h,hUC] at hUA
        exact hUA.trans (by decide)
  omega

#print axioms odd_nonbranching_neighborhood_triangle_cap
#print axioms odd_regular_small_side_triangle_cap
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_triple_zero_partition (G : SimpleGraph V) (hShape : CanonicalShape G)
    (hZero : 0 ∈ countSet G) :
    ∃ z w : V, cutNbrs G z = {w} ∧ w ∈ highVertices G ∧
      (highVertices G).card + (lowTwo G).card + 1 = Fintype.card V ∧
      (∀ v, v ∈ highVertices G ∨ v ∈ lowTwo G ∨ v = z) := by
  classical
  rcases hShape with ⟨_,hp⟩ | ⟨z,w,hz,hw,hzw,_,hUniq,hNbr⟩
