/- SPDX-License-Identifier: MIT -/
import MainTranslationWeights
import RationalMultiedges
import Mathlib.Data.Fintype.Sum

namespace MainHypergraph
open Finset HadwigerLean TranslationDegrees MainTranslationWeights RationalMultiedges

variable {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

abbrev Vertex (T G : Type*) := T⊕G
abbrev Edge (T G : Type*) := (T×G)⊕G

def mainEdge (U : T→Finset G) (t : T) (g : G) : Finset (Vertex T G) :=
  insert (Sum.inl t) ((shifted (U t) g).image Sum.inr)

def edge (U : T→Finset G) : Edge T G→Finset (Vertex T G)
  | Sum.inl (t,g) => mainEdge U t g
  | Sum.inr x => {Sum.inr x}

def mainEdges (U : T→Finset G) (R : Finset G) : Finset (Edge T G) :=
  (tagged (fun t=>allowed (U t) R)).image Sum.inl

def fillerEdges : Finset (Edge T G) := (univ : Finset G).image Sum.inr

def H (U : T→Finset G) (R : Finset G) : IndexedHypergraph (Vertex T G) (Edge T G) where
  vertices := univ
  edges := mainEdges U R∪fillerEdges
  edge := edge U
  edge_subset := by intro e _;exact subset_univ _

def W (U : T→Finset G) (R : Finset G) : Edge T G→ℚ
  | Sum.inl (t,_) => weight (U t) R
  | Sum.inr x => 1-pointLoad U R x

theorem mainEdges_mem (U : T→Finset G) (R : Finset G) (t : T) (g : G) :
    Sum.inl (t,g)∈(H U R).edges ↔ g∈allowed (U t) R := by
  simp [H,mainEdges,fillerEdges,tagged_mem]

theorem fillerEdges_mem (U : T→Finset G) (R : Finset G) (x : G) :
    Sum.inr x∈(H U R).edges := by
  simp [H,mainEdges,fillerEdges]

omit [Fintype G] [Fintype T] in
theorem edge_tag_mem (U : T→Finset G) (t a : T) (g : G) :
    Sum.inl a∈edge U (Sum.inl (t,g)) ↔ a=t := by simp [edge,mainEdge]

omit [Fintype G] [Fintype T] in
theorem edge_point_mem (U : T→Finset G) (t : T) (g x : G) :
    Sum.inr x∈edge U (Sum.inl (t,g)) ↔ x∈shifted (U t) g := by simp [edge,mainEdge]

omit [Fintype G] [Fintype T] in
theorem mainEdge_card (U : T→Finset G) (t : T) (g : G) :
    (mainEdge U t g).card=1+(U t).card := by
  unfold mainEdge
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inr_injective]
  unfold shifted
  rw [
    card_image_of_injective _ (fun _ _ he=>add_left_cancel he)]
  omega

omit [Fintype G] [Fintype T] in
theorem edge_card_bounds (U : T→Finset G) (hU : ∀ t,(U t).card≤8) (e : Edge T G) :
    1≤(edge U e).card ∧ (edge U e).card≤9 := by
  cases e with
  | inl p =>
    obtain ⟨t,g⟩:=p
    rw [edge,mainEdge_card]
    have:=hU t
    omega
  | inr x => simp [edge]

theorem main_avoids (U : T→Finset G) (R : Finset G) (t : T) (g : G)
    (hg : Sum.inl (t,g)∈(H U R).edges) : Disjoint R (shifted (U t) g) :=
  (mem_filter.mp ((mainEdges_mem U R t g).mp hg)).2

omit [DecidableEq T] in
theorem W_nonneg (U : T→Finset G) (R : Finset G)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8)
    (hR : 32*R.card≤Fintype.card G) (hSum : 2*(∑ t,(U t).card)≤Fintype.card G) :
    ∀ e,0≤W U R e := by
  intro e
  cases e with
  | inl p => exact weight_nonneg _ _
  | inr x =>
    have hb:=pointLoad_upper U R x hn hU hR hSum
    change 0≤1-pointLoad U R x
    linarith

omit [AddCommGroup G] [Fintype G] in
theorem tagged_sum (F : T→Finset G) (f : T×G→ℚ) :
    ∑ p∈tagged F,f p=∑ t,∑ g∈F t,f (t,g) := by
  unfold tagged
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro t _
    rw [sum_image (fun a _ b _ he=>congrArg Prod.snd he)]
  · intro i _ j _ hne
    change Disjoint ((F i).image (Prod.mk i)) ((F j).image (Prod.mk j))
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨a,_,hea⟩:=mem_image.mp hp
    obtain ⟨b,_,heb⟩:=mem_image.mp hq
    exact hne (congrArg Prod.fst (hea.trans heb.symm))

theorem sum_edges (U : T→Finset G) (R : Finset G) (f : Edge T G→ℚ) :
    ∑ e∈(H U R).edges,f e=
      (∑ t,∑ g∈allowed (U t) R,f (Sum.inl (t,g)))+∑ x,f (Sum.inr x) := by
  change ∑ e∈mainEdges U R∪fillerEdges,f e=_
  have hd : Disjoint (mainEdges U R) (fillerEdges : Finset (Edge T G)) := by
    rw [disjoint_left]
    intro e he hf
    obtain ⟨p,_,rfl⟩:=mem_image.mp he
    obtain ⟨x,_,h⟩:=mem_image.mp hf
    exact Sum.inr_ne_inl h
  rw [sum_union hd]
  unfold mainEdges fillerEdges
  rw [sum_image (fun _ _ _ _ he=>Sum.inl.inj he),sum_image (fun _ _ _ _ he=>Sum.inr.inj he),tagged_sum]

theorem H_tag_mem (U : T→Finset G) (R : Finset G) (a t : T) (g : G) :
    Sum.inl a∈(H U R).edge (Sum.inl (t,g)) ↔ a=t := edge_tag_mem U t a g

theorem H_point_mem (U : T→Finset G) (R : Finset G) (x g : G) (t : T) :
    Sum.inr x∈(H U R).edge (Sum.inl (t,g)) ↔ x∈shifted (U t) g := edge_point_mem U t g x

theorem H_filler_tag_mem (U : T→Finset G) (R : Finset G) (t : T) (x : G) :
    Sum.inl t∉(H U R).edge (Sum.inr x) := by simp [H,edge]

theorem H_filler_point_mem (U : T→Finset G) (R : Finset G) (x y : G) :
    Sum.inr x∈(H U R).edge (Sum.inr y) ↔ x=y := by simp [H,edge]

theorem tag_degree_exact (U : T→Finset G) (R : Finset G) (a : T)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8)
    (hR : 32*R.card≤Fintype.card G) :
    weightedDegree (H U R) (W U R) (Sum.inl a)=1 := by
  classical
  unfold weightedDegree
  rw [sum_filter,sum_edges]
  simp only [H_tag_mem,H_filler_tag_mem,W,if_false,sum_const_zero,add_zero]
  have h (t : T) : (∑ g∈allowed (U t) R,if a=t then weight (U t) R else 0)=
      if a=t then 1 else 0 := by
    by_cases ht : a=t
    · simp only [ht,if_true]
      exact tag_weight _ _ hn (hU t) hR
    · simp [ht]
  simp_rw [h]
  simp

theorem point_degree_exact (U : T→Finset G) (R : Finset G) (x : G) :
    weightedDegree (H U R) (W U R) (Sum.inr x)=1 := by
  classical
  unfold weightedDegree
  rw [sum_filter,sum_edges]
  simp only [H_point_mem,H_filler_point_mem,W]
  rw [←pointLoad_sum]
  simp

theorem degree_exact (U : T→Finset G) (R : Finset G)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8)
    (hR : 32*R.card≤Fintype.card G) :
    ∀ v,weightedDegree (H U R) (W U R) v=1 := by
  intro v
  cases v with
  | inl a => exact tag_degree_exact U R a hn hU hR
  | inr x => exact point_degree_exact U R x

theorem tag_tag_codegree (U : T→Finset G) (R : Finset G) (a b : T) (hne : a≠b) :
    weightedCodegree (H U R) (W U R) (Sum.inl a) (Sum.inl b)=0 := by
  classical
  unfold weightedCodegree
  rw [sum_filter,sum_edges]
  simp only [H_tag_mem,H_filler_tag_mem,W,false_and,if_false,sum_const_zero,add_zero]
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro g _
  exact if_neg (fun h=>hne (h.1.trans h.2.symm))

theorem tag_point_codegree (U : T→Finset G) (R : Finset G) (a : T) (x : G) :
    weightedCodegree (H U R) (W U R) (Sum.inl a) (Sum.inr x)=
      ((hitAllowed (U a) R x).card:ℚ)*weight (U a) R := by
  classical
  unfold weightedCodegree
  rw [sum_filter,sum_edges]
  simp only [H_tag_mem,H_point_mem,H_filler_tag_mem,H_filler_point_mem,W,false_and,if_false,sum_const_zero,add_zero]
  have h (t : T) : (∑ g∈allowed (U t) R,if a=t ∧ x∈shifted (U t) g then weight (U t) R else 0)=
      if a=t then ((hitAllowed (U t) R x).card:ℚ)*weight (U t) R else 0 := by
    by_cases ht : a=t
    · simp only [ht,true_and,if_true]
      exact hit_weight_sum _ _ _
    · simp [ht]
  simp_rw [h]
  simp

theorem point_point_codegree (U : T→Finset G) (R : Finset G) (x y : G) (hne : x≠y) :
    weightedCodegree (H U R) (W U R) (Sum.inr x) (Sum.inr y)=pairLoad U R x y := by
  classical
  unfold weightedCodegree
  rw [sum_filter,sum_edges]
  simp only [H_point_mem,H_filler_point_mem,W]
  rw [←pairLoad_sum]
  have hzero : (∑ z : G,if x=z ∧ y=z then 1-pointLoad U R z else 0)=0 := by
    apply sum_eq_zero
    intro z _
    exact if_neg (fun h=>hne (h.1.trans h.2.symm))
  rw [hzero,add_zero]

theorem codegree_symm (U : T→Finset G) (R : Finset G) (v w : Vertex T G) :
    weightedCodegree (H U R) (W U R) v w=weightedCodegree (H U R) (W U R) w v := by
  unfold weightedCodegree
  rw [show ((H U R).edges.filter fun e=>v∈(H U R).edge e ∧ w∈(H U R).edge e)=
      ((H U R).edges.filter fun e=>w∈(H U R).edge e ∧ v∈(H U R).edge e) by ext e; simp [and_comm]]

/-- Every distinct weighted pair is controlled by the sparse difference
budget, including the tag-point pairs. -/
theorem codegree_upper (U : T→Finset G) (R : Finset G) (C : ℕ)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8) (hR : 32*R.card≤Fintype.card G)
    (hC : ∀ δ:G,δ≠0→(active U δ).card≤C) (hC1 : 1≤C)
    (v w : Vertex T G) (hne : v≠w) :
    weightedCodegree (H U R) (W U R) v w≤(32*C:ℚ)/(3*(Fintype.card G:ℚ)) := by
  cases v with
  | inl a =>
    cases w with
    | inl b =>
      rw [tag_tag_codegree U R a b (fun he=>hne (congrArg Sum.inl he))]
      positivity
    | inr x =>
      rw [tag_point_codegree]
      have hc : (1:ℚ)≤C := by exact_mod_cast hC1
      have hN : 0<3*(Fintype.card G:ℚ) := by positivity
      refine (tagPointLoad_upper _ _ _ hn (hU a) hR).trans ?_
      apply (div_le_div_iff_of_pos_right hN).mpr
      linarith
  | inr x =>
    cases w with
    | inl a =>
      rw [codegree_symm,tag_point_codegree]
      have hc : (1:ℚ)≤C := by exact_mod_cast hC1
      have hN : 0<3*(Fintype.card G:ℚ) := by positivity
      refine (tagPointLoad_upper _ _ _ hn (hU a) hR).trans ?_
      apply (div_le_div_iff_of_pos_right hN).mpr
      linarith
    | inr y =>
      have hxy : x≠y := fun he=>hne (congrArg Sum.inr he)
      rw [point_point_codegree U R x y hxy]
      have hδ : y-x≠0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hcc : ((active U (y-x)).card:ℚ)≤C := by exact_mod_cast hC _ hδ
      have hN : 0<3*(Fintype.card G:ℚ) := by positivity
      refine (pairLoad_active U R x y hn hU hR).trans ?_
      apply (div_le_div_iff_of_pos_right hN).mpr
      linarith

#print axioms mainEdges_mem
#print axioms fillerEdges_mem
#print axioms edge_tag_mem
#print axioms edge_point_mem
#print axioms mainEdge_card
#print axioms edge_card_bounds
#print axioms main_avoids
#print axioms W_nonneg
#print axioms tagged_sum
#print axioms sum_edges
#print axioms tag_degree_exact
#print axioms point_degree_exact
#print axioms degree_exact
#print axioms tag_tag_codegree
#print axioms tag_point_codegree
#print axioms point_point_codegree
#print axioms codegree_upper
end MainHypergraph
