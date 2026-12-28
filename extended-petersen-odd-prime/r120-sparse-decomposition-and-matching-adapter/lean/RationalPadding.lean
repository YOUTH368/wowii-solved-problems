/- SPDX-License-Identifier: MIT -/
import NinePoolPadding
import RationalMultiedges

namespace RationalPadding
open Finset HadwigerLean RationalMultiedges NinePoolPadding

variable {V E : Type*} [DecidableEq V]

abbrev PV (V : Type*) (M : ℕ) := V ⊕ Dummy M
abbrev PE (E : Type*) (M : ℕ) := E × Config M

def padEdge (H : IndexedHypergraph V E) (M : ℕ) (p : PE E M) : Finset (PV V M) :=
    (H.edge p.1).image Sum.inl ∪ (padding (9-(H.edge p.1).card) p.2).image Sum.inr

def padGraph (H : IndexedHypergraph V E) (M : ℕ) : IndexedHypergraph (PV V M) (PE E M) where
  vertices := H.vertices.image Sum.inl ∪ (univ : Finset (Dummy M)).image Sum.inr
  edges := H.edges ×ˢ univ
  edge := padEdge H M
  edge_subset p hp := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨x,hx,rfl⟩:=mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨x,H.edge_subset _ (mem_product.mp hp).1 hx,rfl⟩)
    · obtain ⟨x,_,rfl⟩:=mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩)

def padWeight (M : ℕ) (w : E→ℚ) (p : PE E M) : ℚ :=
    w p.1/(9*(M:ℚ)^9)

def padMass (H : IndexedHypergraph V E) (w : E→ℚ) : ℚ :=
    ∑ e∈H.edges,w e*(9-(H.edge e).card:ℕ)

theorem pad_mem_left (H : IndexedHypergraph V E) (M : ℕ) (p : PE E M) (v : V) :
    Sum.inl v∈padEdge H M p ↔ v∈H.edge p.1 := by simp [padEdge]

theorem pad_mem_right (H : IndexedHypergraph V E) (M : ℕ) (p : PE E M) (v : Dummy M) :
    Sum.inr v∈padEdge H M p ↔ v∈padding (9-(H.edge p.1).card) p.2 := by simp [padEdge]

theorem pad_uniform (H : IndexedHypergraph V E) (M : ℕ) (h : ∀ e∈H.edges,(H.edge e).card≤9) :
    (padGraph H M).IsUniform 9 := by
  intro p hp
  have he:=h p.1 (mem_product.mp hp).1
  have hd : Disjoint ((H.edge p.1).image (Sum.inl : V→PV V M))
      ((padding (9-(H.edge p.1).card) p.2).image Sum.inr) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨x,hx,he⟩:=mem_image.mp hv
    obtain ⟨y,hy,he'⟩:=mem_image.mp hv'
    have hn : (Sum.inl x : PV V M)≠Sum.inr y:=by simp
    exact hn (he.trans he'.symm)
  change (padEdge H M p).card=9
  unfold padEdge
  rw [card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective,padding_card _ (by omega)]
  omega

theorem padWeight_nonneg (M : ℕ) (w : E→ℚ) (hw : ∀ e,0≤w e) (p : PE E M) :
    0≤padWeight M w p := div_nonneg (hw _) (by positivity)

/-- Sum any indicator-restricted family of padded edge copies by first
summing their equally-weighted configuration fibers. -/
theorem pad_sum (H : IndexedHypergraph V E) (M : ℕ) (w : E→ℚ)
    (P : PE E M→Prop) [DecidablePred P] :
    ∑ p∈(padGraph H M).edges.filter P,padWeight M w p =
      ∑ e∈H.edges, (((univ : Finset (Config M)).filter (fun c=>P (e,c))).card:ℚ)*
        (w e/(9*(M:ℚ)^9)) := by
  change (∑ p∈(H.edges ×ˢ (univ : Finset (Config M))).filter P,padWeight M w p)=_
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  simp [padWeight]

theorem pad_degree_left (H : IndexedHypergraph V E) (M : ℕ) (hM : 0<M) (w : E→ℚ) (v : V) :
    weightedDegree (padGraph H M) (padWeight M w) (Sum.inl v)=weightedDegree H w v := by
  unfold weightedDegree
  rw [pad_sum]
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hv:v∈H.edge e
  · have hf : (univ.filter (fun c : Config M=>Sum.inl v∈(padGraph H M).edge (e,c)))=univ := by
      ext c
      simp [padGraph,pad_mem_left,hv]
    rw [hf,card_univ,config_card]
    push_cast
    simp only [if_pos hv]
    have hM' : (M:ℚ)≠0 := by exact_mod_cast hM.ne'
    field_simp
  · have hf : (univ.filter (fun c : Config M=>Sum.inl v∈(padGraph H M).edge (e,c)))=∅ := by
      ext c
      simp [padGraph,pad_mem_left,hv]
    rw [hf,card_empty]
    simp [hv]

theorem pad_degree_right (H : IndexedHypergraph V E) (M : ℕ) (hM : 0<M)
    (w : E→ℚ) (v : Dummy M) :
    weightedDegree (padGraph H M) (padWeight M w) (Sum.inr v)=padMass H w/(9*(M:ℚ)) := by
  unfold weightedDegree padMass
  rw [pad_sum,sum_div]
  apply sum_congr rfl
  intro e he
  have hf : (univ.filter (fun c : Config M=>Sum.inr v∈(padGraph H M).edge (e,c)))=
      hits (9-(H.edge e).card) v := by
    ext c
    simp [padGraph,pad_mem_right,hits]
  rw [hf,hits_card _ (by omega) v.1 v.2]
  push_cast
  have hM' : (M:ℚ)≠0 := by exact_mod_cast hM.ne'
  field_simp

theorem pad_codegree_left (H : IndexedHypergraph V E) (M : ℕ) (hM : 0<M)
    (w : E→ℚ) (u v : V) :
    weightedCodegree (padGraph H M) (padWeight M w) (Sum.inl u) (Sum.inl v)=weightedCodegree H w u v := by
  unfold weightedCodegree
  rw [pad_sum,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hv:u∈H.edge e ∧ v∈H.edge e
  · have hf : (univ.filter (fun c : Config M=>Sum.inl u∈(padGraph H M).edge (e,c) ∧ Sum.inl v∈(padGraph H M).edge (e,c)))=univ := by
      ext c
      simp [padGraph,pad_mem_left,hv]
    rw [hf,card_univ,config_card]
    push_cast
    simp only [if_pos hv]
    have hM' : (M:ℚ)≠0 := by exact_mod_cast hM.ne'
    field_simp
  · have hf : (univ.filter (fun c : Config M=>Sum.inl u∈(padGraph H M).edge (e,c) ∧ Sum.inl v∈(padGraph H M).edge (e,c)))=∅ := by
      ext c
      simp [padGraph,pad_mem_left,hv]
    rw [hf,card_empty]
    simp [hv]

theorem pad_codegree_cross (H : IndexedHypergraph V E) (M : ℕ) (hM : 0<M)
    (w : E→ℚ) (hw : ∀e,0≤w e) (v:V) (x:Dummy M) :
    weightedCodegree (padGraph H M) (padWeight M w) (Sum.inl v) (Sum.inr x)≤weightedDegree H w v/(M:ℚ) := by
  unfold weightedCodegree weightedDegree
  rw [pad_sum,sum_filter,sum_div]
  apply sum_le_sum
  intro e _
  by_cases hv : v∈H.edge e
  · have hf : (univ.filter (fun c : Config M=>Sum.inl v∈(padGraph H M).edge (e,c) ∧ Sum.inr x∈(padGraph H M).edge (e,c)))=
      hits (9-(H.edge e).card) x := by ext c; simp [padGraph,pad_mem_left,pad_mem_right,hits,hv]
    rw [hf,hits_card _ (by omega) x.1 x.2,if_pos hv]
    push_cast
    have hM' : (M:ℚ)≠0:=by exact_mod_cast hM.ne'
    have hMpos : (0:ℚ)<M:=by exact_mod_cast hM
    have hd : ((9-(H.edge e).card:ℕ):ℚ)≤9:=by exact_mod_cast Nat.sub_le 9 _
    calc
      _ = ((9-(H.edge e).card:ℕ):ℚ)*w e/(9*(M:ℚ)) := by field_simp
      _ ≤ 9*w e/(9*(M:ℚ)) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (hw e)) (by positivity)
      _ = _ := by ring
  · have hf : (univ.filter (fun c : Config M=>Sum.inl v∈(padGraph H M).edge (e,c) ∧ Sum.inr x∈(padGraph H M).edge (e,c)))=∅ := by
      ext c
      simp [padGraph,pad_mem_left,hv]
    rw [hf,card_empty,if_neg hv]
    simp

theorem pad_codegree_right (H : IndexedHypergraph V E) (M : ℕ) (hM : 0<M)
    (w : E→ℚ) (hw : ∀e,0≤w e) (x y : Dummy M) (hxy:x≠y) :
    weightedCodegree (padGraph H M) (padWeight M w) (Sum.inr x) (Sum.inr y)≤
      padMass H w/(9*(M:ℚ)^2) := by
  unfold weightedCodegree padMass
  rw [pad_sum,sum_div]
  apply sum_le_sum
  intro e _
  have hf : (univ.filter (fun c : Config M=>Sum.inr x∈(padGraph H M).edge (e,c) ∧ Sum.inr y∈(padGraph H M).edge (e,c)))=
      pairHits (9-(H.edge e).card) x y := by ext c; simp [padGraph,pad_mem_right,pairHits]
  rw [hf]
  have hc : (pairHits (9-(H.edge e).card) x y).card≤(9-(H.edge e).card)*M^7 := by
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    by_cases hij:i=j
    · subst j
      have h : x≠y:=fun he=>hxy (Prod.ext rfl he)
      rw [pairHits_same_pool_empty _ _ _ _ h,card_empty]
      exact Nat.zero_le _
    · exact pairHits_cross_bound _ (by omega) i j x y hij
  have hM' : (M:ℚ)≠0:=by exact_mod_cast hM.ne'
  calc
    _ ≤ (((9-(H.edge e).card)*M^7:ℕ):ℚ)*(w e/(9*(M:ℚ)^9)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (div_nonneg (hw e) (by positivity))
    _ = _ := by push_cast;field_simp

#print axioms pad_uniform
#print axioms padWeight_nonneg
#print axioms pad_sum
#print axioms pad_degree_left
#print axioms pad_degree_right
#print axioms pad_codegree_left
#print axioms pad_codegree_cross
#print axioms pad_codegree_right
end RationalPadding
