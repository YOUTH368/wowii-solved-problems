/- SPDX-License-Identifier: MIT -/
import DummyCompletion

namespace CompleteMatchingProject
open Finset HadwigerLean HadwigerLean.Theorem2 RationalMultiedges RationalNearPerfect RationalPadding DummyCompletion NinePoolPadding
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def projectOriginal {M:ℕ} (F:Finset (PE (E⊕Unit) M)) : Finset E :=
    F.biUnion (fun p=>match p.1 with | .inl e=>{e} | .inr _=>∅)

theorem mem_project {M:ℕ} (F:Finset (PE (E⊕Unit) M)) (e:E) :
    e∈projectOriginal F ↔ ∃ c:Config M,(Sum.inl e,c)∈F := by
  constructor
  · intro h
    obtain ⟨⟨p,c⟩,hp,he⟩:=mem_biUnion.mp h
    cases p with
    | inl x =>
      change e∈({x}:Finset E) at he
      have hx:e=x:=mem_singleton.mp he
      subst x
      exact ⟨c,hp⟩
    | inr z => exact False.elim (notMem_empty e he)
  · rintro ⟨c,hc⟩
    exact mem_biUnion.mpr ⟨(Sum.inl e,c),hc,mem_singleton_self _⟩

theorem projected_matching (H:IndexedHypergraph V E) (M:ℕ)
    (F:Finset (PE (E⊕Unit) M)) (hF:(completeGraph H M).IsMatching F) :
    H.IsMatching (projectOriginal F) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨c,hc⟩:=(mem_project F e).mp he
    have hm:Sum.inl e∈(appendEmpty H).edges:=(mem_product.mp (hF.1 hc)).1
    simpa [appendEmpty] using hm
  · intro e he f hf hne
    obtain ⟨c,hc⟩:=(mem_project F e).mp he
    obtain ⟨d,hd⟩:=(mem_project F f).mp hf
    have hne' : ((Sum.inl e,c):PE (E⊕Unit) M)≠(Sum.inl f,d) := by intro heq;exact hne (Sum.inl_injective (congrArg Prod.fst heq))
    have hD:=hF.2 hc hd hne'
    rw [disjoint_left]
    intro v hv hu
    have h1 : Sum.inl v∈(completeGraph H M).edge (Sum.inl e,c):=(pad_mem_left _ _ _ _).mpr hv
    have h2 : Sum.inl v∈(completeGraph H M).edge (Sum.inl f,d):=(pad_mem_left _ _ _ _).mpr hu
    exact (disjoint_left.mp hD) h1 h2

theorem projected_covered (H:IndexedHypergraph V E) (M:ℕ) (F:Finset (PE (E⊕Unit) M)) (v:V) :
    v∈H.covered (projectOriginal F) ↔ Sum.inl v∈(completeGraph H M).covered F := by
  constructor
  · intro hv
    obtain ⟨e,he,hv'⟩:=mem_biUnion.mp hv
    obtain ⟨c,hc⟩:=(mem_project F e).mp he
    exact mem_biUnion.mpr ⟨(Sum.inl e,c),hc,(pad_mem_left _ _ _ _).mpr hv'⟩
  · intro hv
    obtain ⟨⟨p,c⟩,hp,hv'⟩:=mem_biUnion.mp hv
    have ha: v∈(appendEmpty H).edge p := (pad_mem_left _ _ _ _).mp hv'
    cases p with
    | inl e => exact mem_biUnion.mpr ⟨e,(mem_project F e).mpr ⟨c,hp⟩,ha⟩
    | inr z => exact False.elim (notMem_empty v ha)

theorem projected_missed_le (H:IndexedHypergraph V E) (M:ℕ) (F:Finset (PE (E⊕Unit) M)) :
    (H.vertices \ H.covered (projectOriginal F)).card≤
      ((completeGraph H M).vertices \ (completeGraph H M).covered F).card := by
  have hs : (H.vertices \ H.covered (projectOriginal F)).image (Sum.inl:V→PV V M) ⊆
      (completeGraph H M).vertices \ (completeGraph H M).covered F := by
    intro v hv
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    obtain ⟨hx1,hx2⟩:=mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · exact mem_union_left _ (mem_image.mpr ⟨x,hx1,rfl⟩)
    · exact fun h=>hx2 ((projected_covered H M F x).mpr h)
  rw [←card_image_of_injective _ (Sum.inl_injective : Function.Injective (Sum.inl : V→PV V M))]
  exact card_le_card hs

omit [DecidableEq E] in
theorem weighted_codegree_comm (H:IndexedHypergraph V E) (w:E→ℚ) (u v:V) :
    weightedCodegree H w u v=weightedCodegree H w v u := by
  unfold weightedCodegree
  simp [and_comm]

theorem rat_inv_bound (q:ℚ) (M:ℕ) (h:q≤1/(M:ℚ)) : (q:ℝ)≤1/(M:ℝ) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hh

variable [Fintype V] [Fintype E]

/-- A rank-at-most-nine finite rational weighted system with exact unit
loads, bounded total padding mass, and sufficiently small pair loads
has a matching missing at most ξ(|V|+9M) original vertices. Dummy-only
edges and padding are removed without changing original coverage. -/
theorem exact_load_nearPerfect (H:IndexedHypergraph V E) (w:E→ℚ) (M:ℕ) (hM:0<M)
    {ξ:ℝ} (hξ:0<ξ) (hξ1:ξ≤1)
    (hw:∀ e,0≤w e) (hrank:∀e∈H.edges,(H.edge e).card≤9)
    (hdeg:∀v∈H.vertices,weightedDegree H w v=1)
    (hP:padMass H w≤9*(M:ℚ))
    (hcode:∀u∈H.vertices,∀v∈H.vertices,u≠v→
      (weightedCodegree H w u v:ℝ)≤matchingMu 9 ξ)
    (hInv:1/(M:ℝ)≤matchingMu 9 ξ) :
    ∃ N:Finset E,H.IsMatching N ∧
      ((H.vertices \ H.covered N).card:ℝ)≤ξ*((H.vertices.card:ℝ)+9*(M:ℝ)) := by
  let K:=completeGraph H M
  let z:=completeWeight H M w
  have hz:∀ e,0≤z e:=complete_nonneg H M w hw hP
  have hdegK:∀v∈K.vertices,1-matchingMu 9 ξ≤(weightedDegree K z v:ℝ) ∧ (weightedDegree K z v:ℝ)≤1 := by
    intro v hv
    have h:=complete_degree H M hM w hdeg v hv
    have he : (weightedDegree K z v:ℝ)=1:=by exact_mod_cast h
    rw [he]
    have hμ:0≤matchingMu 9 ξ:=by unfold matchingMu;positivity
    exact ⟨by linarith,le_rfl⟩
  have hcodeK:∀u∈K.vertices,∀v∈K.vertices,u≠v→
      (weightedCodegree K z u v:ℝ)≤matchingMu 9 ξ := by
    intro u hu v hv hn
    cases u with
    | inl a =>
      have ha:a∈H.vertices:=by simpa [K,completeGraph,padGraph,appendEmpty] using hu
      cases v with
      | inl b =>
        have hb:b∈H.vertices:=by simpa [K,completeGraph,padGraph,appendEmpty] using hv
        have he:=complete_pair_old H M hM w a b
        have he' : (weightedCodegree K z (Sum.inl a) (Sum.inl b):ℝ)=(weightedCodegree H w a b:ℝ):=by exact_mod_cast he
        rw [he']
        exact hcode a ha b hb (fun h=>hn (congrArg Sum.inl h))
      | inr b =>
        have he:=complete_pair_cross H M hM w hw hP a (hdeg a ha) b
        exact (rat_inv_bound _ _ he).trans hInv
    | inr a =>
      cases v with
      | inl b =>
        have hb:b∈H.vertices:=by simpa [K,completeGraph,padGraph,appendEmpty] using hv
        rw [weighted_codegree_comm K z]
        have he:=complete_pair_cross H M hM w hw hP b (hdeg b hb) a
        exact (rat_inv_bound _ _ he).trans hInv
      | inr b =>
        have he:=complete_pair_dummy H M hM w hw hP a b (fun h=>hn (congrArg Sum.inr h))
        exact (rat_inv_bound _ _ he).trans hInv
  obtain ⟨F,hF,hcov⟩:=weighted_nearPerfect K z hz (by decide:2≤9) hξ hξ1
    (complete_uniform H M hrank) hdegK hcodeK
  refine ⟨projectOriginal F,projected_matching H M F hF,?_⟩
  have hm := projected_missed_le H M F
  have hsub := K.covered_subset_vertices hF.1
  have hc : (K.vertices \ K.covered F).card=K.vertices.card-(K.covered F).card:=card_sdiff_of_subset hsub
  have hcast : ((K.vertices \ K.covered F).card:ℝ)=(K.vertices.card:ℝ)-(K.covered F).card := by
    rw [hc,Nat.cast_sub (card_le_card hsub)]
  have hKcard : K.vertices.card=H.vertices.card+9*M := complete_vertex_card H M
  calc
    _ ≤ ((K.vertices \ K.covered F).card:ℝ) := by exact_mod_cast hm
    _ = _ := hcast
    _ ≤ ξ*(K.vertices.card:ℝ) := by nlinarith
    _ = _ := by rw [hKcard];push_cast;rfl

#print axioms mem_project
#print axioms projected_matching
#print axioms projected_covered
#print axioms projected_missed_le
#print axioms weighted_codegree_comm
#print axioms exact_load_nearPerfect
end CompleteMatchingProject
