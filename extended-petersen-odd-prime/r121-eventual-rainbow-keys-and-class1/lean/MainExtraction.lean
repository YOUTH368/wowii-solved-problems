/- SPDX-License-Identifier: MIT -/
import MainHypergraph
import PadMassBudget
import ReserveCompletion

namespace MainExtraction
open Finset HadwigerLean RationalMultiedges RationalPadding MainHypergraph MainTranslationWeights TranslationDegrees

variable {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

def coveredTags (U : T→Finset G) (R : Finset G) (M : Finset (Edge T G)) : Finset T :=
  univ.filter (fun t=>Sum.inl t∈(H U R).covered M)

theorem coveredTag_mem (U : T→Finset G) (R : Finset G) (M : Finset (Edge T G)) (t : T) :
    t∈coveredTags U R M ↔ ∃ g,Sum.inl (t,g)∈M := by
  constructor
  · intro ht
    obtain ⟨e,he,hv⟩:=mem_biUnion.mp (mem_filter.mp ht).2
    cases e with
    | inl p =>
      obtain ⟨u,g⟩:=p
      have htu: t=u := (H_tag_mem U R t u g).mp hv
      exact ⟨g,htu.symm ▸ he⟩
    | inr x =>
      exact False.elim (H_filler_tag_mem U R t x hv)
  · rintro ⟨g,hg⟩
    exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨_,hg,(H_tag_mem U R t t g).mpr rfl⟩⟩

theorem missingTags_card_le (U : T→Finset G) (R : Finset G) (M : Finset (Edge T G)) :
    ((coveredTags U R M)ᶜ).card≤((H U R).vertices\(H U R).covered M).card := by
  let B:=(coveredTags U R M)ᶜ
  have hsub : B.image (Sum.inl : T→Vertex T G)⊆(H U R).vertices\(H U R).covered M := by
    intro v hv
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hv
    have hnot : t∉coveredTags U R M := mem_compl.mp ht
    exact mem_sdiff.mpr ⟨mem_univ _,fun he=>hnot (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
  have h:=card_le_card hsub
  rwa [card_image_of_injective _ Sum.inl_injective] at h

/-- Throw away singleton filler copies. Every remaining covered tag gives
one legal main translate, and these are simultaneously vertex-disjoint. -/
theorem extract_partial (U : T→Finset G) (R : Finset G) (M : Finset (Edge T G))
    (hM : (H U R).IsMatching M) :
    ∃ f : T→G, (∀ t∈coveredTags U R M,Sum.inl (t,f t)∈M) ∧
      (∀ t∈coveredTags U R M,Disjoint R (shifted (U t) (f t))) ∧
      ∀ i∈coveredTags U R M,∀ j∈coveredTags U R M,i≠j→
        Disjoint (shifted (U i) (f i)) (shifted (U j) (f j)) := by
  classical
  let f : T→G := fun t=>if ht : t∈coveredTags U R M then Classical.choose ((coveredTag_mem U R M t).mp ht) else 0
  have hf (t : T) (ht : t∈coveredTags U R M) : Sum.inl (t,f t)∈M := by
    unfold f
    rw [dif_pos ht]
    exact Classical.choose_spec ((coveredTag_mem U R M t).mp ht)
  refine ⟨f,hf,fun t ht=>main_avoids U R t (f t) (hM.1 (hf t ht)),?_⟩
  intro i hi j hj hne
  have he : (Sum.inl (i,f i):Edge T G)≠Sum.inl (j,f j) :=
    fun h=>hne (congrArg Prod.fst (Sum.inl.inj h))
  have hdisj := hM.2 (hf i hi) (hf j hj) he
  rw [disjoint_left]
  intro x hxi hxj
  exact (disjoint_left.mp hdisj) ((H_point_mem U R x (f i) i).mpr hxi)
    ((H_point_mem U R x (f j) j).mpr hxj)

theorem complete_from_matching (U : T→Finset G) (R : Finset G) (M : Finset (Edge T G))
    (hM : (H U R).IsMatching M) (hU : ∀ t,(U t).card≤8)
    (hCount : ∀ t,ReserveExistence.c0*Fintype.card G≤
      ((univ.filter (fun a=>shifted (U t) a⊆R)).card:ℝ))
    (hMissing : 64*((((H U R).vertices\(H U R).covered M).card):ℝ)<
      ReserveExistence.c0*Fintype.card G) :
    ∃ f : T→G,∀ i j,i≠j→Disjoint (shifted (U i) (f i)) (shifted (U j) (f j)) := by
  obtain ⟨f,_,hf,hfd⟩:=extract_partial U R M hM
  let A:=coveredTags U R M
  let B:=Aᶜ
  have hAB : Disjoint A B := disjoint_compl_right
  have hmiss : (B.card:ℝ)≤((H U R).vertices\(H U R).covered M).card := by
    exact_mod_cast missingTags_card_le U R M
  have hLeft : 64*(B.card:ℝ)<ReserveExistence.c0*Fintype.card G := by linarith
  have hCount' (i : T) (_hi : i∈B) : ReserveExistence.c0*Fintype.card G≤
      ((univ.filter (fun a=>ReserveRepair.shifted a (U i)⊆R)).card:ℝ) := hCount i
  obtain ⟨g,_,_,hg⟩:=ReserveCompletion.complete_with_reserve A B hAB U f R hf hfd
    (fun i _=>hU i) hCount' hLeft
  refine ⟨g,?_⟩
  intro i j hne
  have hUnion : A∪B=univ := union_compl _
  exact hg i (by rw [hUnion];exact mem_univ _) j (by rw [hUnion];exact mem_univ _) hne

theorem main_pad_budget (U : T→Finset G) (R : Finset G)
    (hn : 0<Fintype.card G) (hU : ∀ t,(U t).card≤8)
    (hR : 32*R.card≤Fintype.card G) (hSum : 2*(∑ t,(U t).card)≤Fintype.card G)
    (hT : Fintype.card T≤Fintype.card G) :
    padMass (H U R) (W U R)≤9*(2*(Fintype.card G:ℚ)) := by
  have hb:=PadMassBudget.padMass_le_vertices (H U R) (W U R)
    (fun e _=>W_nonneg U R hn hU hR hSum e)
    (fun e _=>(edge_card_bounds U hU e).1)
    (fun v _=>degree_exact U R hn hU hR v)
  have hcard : (H U R).vertices.card≤2*Fintype.card G := by
    change (univ : Finset (Vertex T G)).card≤_
    simp only [card_univ,Fintype.card_sum]
    omega
  have hc : ((H U R).vertices.card:ℚ)≤2*Fintype.card G := by exact_mod_cast hcard
  linarith

#print axioms coveredTag_mem
#print axioms missingTags_card_le
#print axioms extract_partial
#print axioms complete_from_matching
#print axioms main_pad_budget
end MainExtraction
