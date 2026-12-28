/- SPDX-License-Identifier: MIT -/
import RationalPadding
import RationalNearPerfect

namespace DummyCompletion
open Finset HadwigerLean RationalMultiedges RationalNearPerfect RationalPadding NinePoolPadding

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def appendEmpty (H : IndexedHypergraph V E) : IndexedHypergraph V (E⊕Unit) where
  vertices:=H.vertices
  edges:=insert (Sum.inr ()) (H.edges.image Sum.inl)
  edge := fun e=>match e with | .inl x=>H.edge x | .inr _=>∅
  edge_subset := by
    rintro (e|u) he
    · exact H.edge_subset e (by simpa using he)
    · exact empty_subset _

def appendWeight (H : IndexedHypergraph V E) (M:ℕ) (w : E→ℚ) : E⊕Unit→ℚ :=
  fun e=>match e with | .inl x=>w x | .inr _=>(M:ℚ)-padMass H w/9

omit [DecidableEq V] [DecidableEq E] in
theorem append_nonneg (H : IndexedHypergraph V E) (M:ℕ) (w:E→ℚ)
    (hw:∀e,0≤w e) (hP:padMass H w≤9*(M:ℚ)) (e:E⊕Unit) :
    0≤appendWeight H M w e := by
  cases e with
  | inl x => exact hw x
  | inr _ => dsimp [appendWeight];linarith

omit [DecidableEq V] in
theorem append_rank (H : IndexedHypergraph V E) (h:∀ e∈H.edges,(H.edge e).card≤9)
    (e:E⊕Unit) (he:e∈(appendEmpty H).edges) :
    ((appendEmpty H).edge e).card≤9 := by
  cases e with
  | inl x => exact h _ (by simpa [appendEmpty] using he)
  | inr _ => simp [appendEmpty]

theorem append_degree (H : IndexedHypergraph V E) (M:ℕ) (w:E→ℚ) (v:V) :
    weightedDegree (appendEmpty H) (appendWeight H M w) v=weightedDegree H w v := by
  have he : (appendEmpty H).edges.filter (fun e=>v∈(appendEmpty H).edge e)=
      (H.edges.filter (fun e=>v∈H.edge e)).image Sum.inl := by
    ext e
    constructor
    · intro he
      obtain ⟨he1,he2⟩:=mem_filter.mp he
      cases e with
      | inl x => exact mem_image.mpr ⟨x,mem_filter.mpr ⟨by simpa [appendEmpty] using he1,he2⟩,rfl⟩
      | inr u => have hfalse : v∈(∅:Finset V):=he2; simp at hfalse
    · intro he
      obtain ⟨x,hx,rfl⟩:=mem_image.mp he
      obtain ⟨hx1,hx2⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨x,hx1,rfl⟩),hx2⟩
  unfold weightedDegree
  rw [he,sum_image Sum.inl_injective.injOn]
  rfl

theorem append_codegree (H : IndexedHypergraph V E) (M:ℕ) (w:E→ℚ) (u v:V) :
    weightedCodegree (appendEmpty H) (appendWeight H M w) u v=weightedCodegree H w u v := by
  have he : (appendEmpty H).edges.filter (fun e=>u∈(appendEmpty H).edge e ∧ v∈(appendEmpty H).edge e)=
      (H.edges.filter (fun e=>u∈H.edge e ∧ v∈H.edge e)).image Sum.inl := by
    ext e
    constructor
    · intro he
      obtain ⟨he1,he2⟩:=mem_filter.mp he
      cases e with
      | inl x => exact mem_image.mpr ⟨x,mem_filter.mpr ⟨by simpa [appendEmpty] using he1,he2⟩,rfl⟩
      | inr z => have hfalse : u∈(∅:Finset V):=he2.1; simp at hfalse
    · intro he
      obtain ⟨x,hx,rfl⟩:=mem_image.mp he
      obtain ⟨hx1,hx2⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨x,hx1,rfl⟩),hx2⟩
  unfold weightedCodegree
  rw [he,sum_image Sum.inl_injective.injOn]
  rfl

omit [DecidableEq V] in
theorem append_mass (H : IndexedHypergraph V E) (M:ℕ) (w:E→ℚ) :
    padMass (appendEmpty H) (appendWeight H M w)=9*(M:ℚ) := by
  unfold padMass
  change ∑ e∈insert (Sum.inr ()) (H.edges.image Sum.inl),_ = _
  rw [sum_insert (by simp),sum_image Sum.inl_injective.injOn]
  change ((M:ℚ)-padMass H w/9)*((9-0:ℕ):ℚ)+padMass H w=_
  norm_num
  ring

abbrev completeGraph (H : IndexedHypergraph V E) (M:ℕ) :=
    padGraph (appendEmpty H) M

abbrev completeWeight (H : IndexedHypergraph V E) (M:ℕ) (w:E→ℚ) :=
    padWeight M (appendWeight H M w)

/-- Complete a rational exact-load hypergraph of rank at most nine to
a uniform rank-nine exact-load hypergraph by cyclic nine-pool padding
and a single empty base occurrence (which becomes all-dummy edges). -/
theorem complete_degree (H : IndexedHypergraph V E) (M:ℕ) (hM:0<M) (w:E→ℚ)
    (hdeg:∀v∈H.vertices,weightedDegree H w v=1) (v:PV V M)
    (hv:v∈(completeGraph H M).vertices) :
    weightedDegree (completeGraph H M) (completeWeight H M w) v=1 := by
  cases v with
  | inl x =>
    rw [pad_degree_left _ _ hM,append_degree]
    exact hdeg x (by simpa [completeGraph,padGraph,appendEmpty] using hv)
  | inr x =>
    rw [pad_degree_right _ _ hM,append_mass]
    field_simp

theorem complete_uniform (H : IndexedHypergraph V E) (M:ℕ)
    (h:∀e∈H.edges,(H.edge e).card≤9) : (completeGraph H M).IsUniform 9 :=
    pad_uniform _ _ (append_rank H h)

omit [DecidableEq V] [DecidableEq E] in
theorem complete_nonneg (H : IndexedHypergraph V E) (M:ℕ) (w:E→ℚ)
    (hw:∀e,0≤w e) (hP:padMass H w≤9*(M:ℚ)) (p:PE (E⊕Unit) M) :
    0≤completeWeight H M w p := padWeight_nonneg M _ (append_nonneg H M w hw hP) p

theorem complete_pair_old (H : IndexedHypergraph V E) (M:ℕ) (hM:0<M) (w:E→ℚ) (u v:V) :
    weightedCodegree (completeGraph H M) (completeWeight H M w) (Sum.inl u) (Sum.inl v)=
      weightedCodegree H w u v := by rw [pad_codegree_left _ _ hM,append_codegree]

theorem complete_pair_cross (H : IndexedHypergraph V E) (M:ℕ) (hM:0<M) (w:E→ℚ)
    (hw:∀e,0≤w e) (hP:padMass H w≤9*(M:ℚ))
    (v:V) (hdeg:weightedDegree H w v=1) (x:Dummy M) :
    weightedCodegree (completeGraph H M) (completeWeight H M w) (Sum.inl v) (Sum.inr x)≤1/(M:ℚ) := by
  have he := pad_codegree_cross (appendEmpty H) M hM (appendWeight H M w) (append_nonneg H M w hw hP) v x
  rwa [append_degree,hdeg] at he

theorem complete_pair_dummy (H : IndexedHypergraph V E) (M:ℕ) (hM:0<M) (w:E→ℚ)
    (hw:∀e,0≤w e) (hP:padMass H w≤9*(M:ℚ))
    (x y:Dummy M) (hxy:x≠y) :
    weightedCodegree (completeGraph H M) (completeWeight H M w) (Sum.inr x) (Sum.inr y)≤1/(M:ℚ) := by
  have he := pad_codegree_right (appendEmpty H) M hM (appendWeight H M w) (append_nonneg H M w hw hP) x y hxy
  rw [append_mass] at he
  have hEq : (9*(M:ℚ))/(9*(M:ℚ)^2)=1/(M:ℚ):=by field_simp
  simpa [hEq] using he

theorem complete_vertex_card (H : IndexedHypergraph V E) (M:ℕ) :
    (completeGraph H M).vertices.card=H.vertices.card+9*M := by
  change (H.vertices.image (Sum.inl:V→PV V M) ∪ (univ:Finset (Dummy M)).image Sum.inr).card=_
  have hd : Disjoint (H.vertices.image (Sum.inl:V→PV V M)) ((univ:Finset (Dummy M)).image Sum.inr) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    simp at hv'
  rw [card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective]
  simp [Fintype.card_prod,ZMod.card]

#print axioms append_nonneg
#print axioms append_rank
#print axioms append_degree
#print axioms append_codegree
#print axioms append_mass
#print axioms complete_degree
#print axioms complete_uniform
#print axioms complete_nonneg
#print axioms complete_pair_old
#print axioms complete_pair_cross
#print axioms complete_pair_dummy
#print axioms complete_vertex_card
end DummyCompletion
