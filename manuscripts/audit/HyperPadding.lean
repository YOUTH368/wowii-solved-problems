/- Generic padding and renaming lemmas adapted from YOUTH368.
MIT License

Copyright (c) 2026 the contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import HyperPaths
noncomputable section
namespace HyperPadding



open Finset
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Hyper (α : Type*) := Finset (Finset α)

def degree {α : Type*} [DecidableEq α] (H : Hyper α) (v : α) : ℕ :=
  (H.filter (v ∈ ·)).card

def Uniform {α : Type*} (k : ℕ) (H : Hyper α) : Prop :=
  ∀ e ∈ H, e.card = k

def padEdge (e : Finset α) : Finset (α ⊕ β) :=
  e.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ univ.map ⟨Sum.inr, Sum.inr_injective⟩

def stripEdge (e : Finset (α ⊕ β)) : Finset α :=
  univ.filter (fun v => Sum.inl v ∈ e)

omit [Fintype α] in
@[simp] lemma inl_mem_padEdge (a : α) (e : Finset α) :
    Sum.inl a ∈ (padEdge e : Finset (α ⊕ β)) ↔ a ∈ e := by
  simp [padEdge]

omit [Fintype α] in
@[simp] lemma inr_mem_padEdge (b : β) (e : Finset α) :
    Sum.inr b ∈ (padEdge e : Finset (α ⊕ β)) := by
  simp [padEdge]

@[simp] lemma strip_pad (e : Finset α) : stripEdge (padEdge (β := β) e) = e := by
  ext a
  simp [stripEdge]

lemma pad_strip (e : Finset (α ⊕ β)) (h : ∀ b, Sum.inr b ∈ e) :
    padEdge (stripEdge e) = e := by
  ext x
  cases x with
  | inl a => simp [stripEdge]
  | inr b => simp [h b]

lemma padEdge_injective : Function.Injective (padEdge : Finset α → Finset (α ⊕ β)) := by
  intro e f h
  simpa using congrArg stripEdge h

omit [Fintype α] in
@[simp] lemma padEdge_card (e : Finset α) :
    (padEdge (β := β) e).card = e.card + Fintype.card β := by
  rw [padEdge, card_union_of_disjoint]
  · simp
  · apply disjoint_left.mpr
    simp

def pad (H : Hyper α) : Hyper (α ⊕ β) := H.image padEdge
def strip (H : Hyper (α ⊕ β)) : Hyper α := H.image stripEdge

@[simp] lemma pad_card (H : Hyper α) : (pad (β := β) H).card = H.card :=
  card_image_of_injective _ padEdge_injective

omit [Fintype α] in
lemma pad_uniform {H : Hyper α} {k : ℕ} (h : Uniform k H) :
    Uniform (k + Fintype.card β) (pad (β := β) H) := by
  intro e he
  obtain ⟨f, hf, hfe⟩ := mem_image.mp he
  rw [← hfe, padEdge_card, h f hf]

lemma pad_degree_left (H : Hyper α) (a : α) :
    degree (pad (β := β) H) (Sum.inl a) = degree H a := by
  have h : (pad H).filter ((Sum.inl a : α ⊕ β) ∈ ·) = pad (H.filter (a ∈ ·)) := by
    ext e
    simp only [pad, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨f,hf,rfl⟩,hm⟩
      exact ⟨f,⟨hf,(inl_mem_padEdge _ _).mp hm⟩,rfl⟩
    · rintro ⟨f,⟨hf,ha⟩,rfl⟩
      exact ⟨⟨f,hf,rfl⟩,(inl_mem_padEdge _ _).mpr ha⟩
  rw [degree, h, pad_card]
  rfl

lemma pad_degree_right (H : Hyper α) (b : β) :
    degree (pad H) (Sum.inr b) = H.card := by
  rw [degree, filter_true_of_mem (fun _ he => ?_), pad_card]
  obtain ⟨e, _, rfl⟩ := mem_image.mp he
  exact inr_mem_padEdge _ _

lemma sum_degrees {γ : Type*} [Fintype γ] [DecidableEq γ] (H : Hyper γ) :
    (∑ v : γ, degree H v) = ∑ e ∈ H, e.card := by
  calc
    _ = ∑ v : γ, ∑ e ∈ H, (if v ∈ e then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter]
      simp [degree]
    _ = ∑ e ∈ H, ∑ v : γ, (if v ∈ e then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      simp

lemma card_of_degrees {γ : Type*} [Fintype γ] [DecidableEq γ] {H K : Hyper γ} {k : ℕ}
    (hk : 0 < k) (hH : Uniform k H) (hK : Uniform k K)
    (hd : ∀ v, degree H v = degree K v) : H.card = K.card := by
  have he : (∑ e ∈ H, e.card) = ∑ e ∈ K, e.card := by
    rw [← sum_degrees, ← sum_degrees]
    simp [hd]
  have hs (F : Hyper γ) (hF : Uniform k F) : (∑ e ∈ F, e.card) = F.card * k := by
    rw [sum_congr rfl (fun e he => hF e he)]
    simp
  rw [hs H hH, hs K hK] at he
  exact Nat.eq_of_mul_eq_mul_right hk he

lemma universal_of_degree {γ : Type*} [DecidableEq γ] {H : Hyper γ} {v : γ}
    (h : degree H v = H.card) (e : Finset γ) (he : e ∈ H) : v ∈ e := by
  have heq : H.filter (v ∈ ·) = H :=
    eq_of_subset_of_card_le (filter_subset _ _) h.ge
  have hh : e ∈ H.filter (v ∈ ·) := heq.symm ▸ he
  exact (mem_filter.mp hh).2

lemma pad_strip_hyper (H : Hyper (α ⊕ β)) (h : ∀ e ∈ H, ∀ b, Sum.inr b ∈ e) :
    pad (strip H) = H := by
  ext e
  simp only [pad, strip, mem_image]
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    simpa only [pad_strip _ (h _ hf)] using hf
  · intro he
    exact ⟨stripEdge e, ⟨e,he,rfl⟩, pad_strip _ (h _ he)⟩

@[simp] lemma strip_pad_hyper (H : Hyper α) : strip (pad (β := β) H) = H := by
  ext e
  simp only [strip, pad, mem_image]
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,he⟩
    rw [strip_pad] at he
    exact he ▸ hf
  · intro he
    exact ⟨padEdge e,⟨e,he,rfl⟩,strip_pad e⟩

lemma pad_difference (F H : Hyper α) :
    (pad (β := β) F \ pad (β := β) H).card = (F \ H).card := by
  change (F.image (padEdge (β := β)) \ H.image padEdge).card = _
  rw [← image_sdiff _ _ padEdge_injective, card_image_of_injective _ padEdge_injective]

theorem padded_fiber {F : Hyper α} (hF : Uniform 3 F) {H : Hyper (α ⊕ β)}
    (hH : Uniform (3 + Fintype.card β) H)
    (hd : ∀ v, degree H v = degree (pad F) v) :
    pad (strip H) = H ∧ Uniform 3 (strip H) ∧ ∀ v, degree (strip H) v = degree F v := by
  have hc := card_of_degrees (by omega) hH (pad_uniform hF) hd
  rw [pad_card] at hc
  have hu : ∀ e ∈ H, ∀ b : β, Sum.inr b ∈ e := by
    intro e he b
    apply universal_of_degree _ _ he
    rw [hd, pad_degree_right, hc]
  have heq := pad_strip_hyper H hu
  refine ⟨heq, ?_, ?_⟩
  · intro e he
    have hm : padEdge e ∈ H := heq ▸ mem_image_of_mem padEdge he
    have hk := hH _ hm
    rw [padEdge_card] at hk
    omega
  · intro v
    have hv := hd (Sum.inl v)
    rw [← heq, pad_degree_left, pad_degree_left] at hv
    exact hv



open Finset

section Relabel
variable {γ : Type*} [DecidableEq γ]

def renameEdge (p : γ ≃ γ) (e : Finset γ) : Finset γ := e.map p.toEmbedding

omit [DecidableEq γ] in
theorem mem_renameEdge (p : γ ≃ γ) {e : Finset γ} {v : γ} :
    v ∈ renameEdge p e ↔ p.symm v ∈ e := by
  simp only [renameEdge, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · exact fun h => ⟨_, h, p.apply_symm_apply v⟩

omit [DecidableEq γ] in
theorem renameEdge_inj (p : γ ≃ γ) : Function.Injective (renameEdge p) :=
  Finset.map_injective _

omit [DecidableEq γ] in
theorem renameEdge_comp (p q : γ ≃ γ) (e : Finset γ) :
    renameEdge p (renameEdge q e) = renameEdge (q.trans p) e := by
  ext v
  simp only [mem_renameEdge, Equiv.symm_trans_apply]

omit [DecidableEq γ] in
private theorem renameEdge_symm (p : γ ≃ γ) (e : Finset γ) :
    renameEdge p.symm (renameEdge p e) = e := by
  ext v
  simp only [mem_renameEdge, Equiv.symm_symm, Equiv.symm_apply_apply]

def rename (p : γ ≃ γ) (H : Hyper γ) : Hyper γ :=
  H.map ⟨renameEdge p, renameEdge_inj p⟩

omit [DecidableEq γ] in
theorem mem_rename (p : γ ≃ γ) (H : Hyper γ) (e : Finset γ) :
    e ∈ rename p H ↔ renameEdge p.symm e ∈ H := by
  change e ∈ H.map (⟨renameEdge p, renameEdge_inj p⟩ : Finset γ ↪ Finset γ) ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    simpa only [Function.Embedding.coeFn_mk, renameEdge_symm] using hf
  · exact fun hf => ⟨_,hf,by
      change renameEdge p (renameEdge p.symm e) = e
      simpa only [Equiv.symm_symm] using renameEdge_symm p.symm e⟩

omit [DecidableEq γ] in
theorem rename_comp (p q : γ ≃ γ) (H : Hyper γ) :
    rename p (rename q H) = rename (q.trans p) H := by
  ext e
  simp only [mem_rename, renameEdge_comp, Equiv.symm_trans]

omit [DecidableEq γ] in
@[simp] theorem rename_id (H : Hyper γ) : rename (Equiv.refl γ) H = H := by
  ext e
  have he : renameEdge (Equiv.refl γ).symm e = e := by
    ext v
    simp only [mem_renameEdge, Equiv.symm_symm, Equiv.refl_apply]
  rw [mem_rename,he]

theorem degree_rename (p : γ ≃ γ) (H : Hyper γ) (v : γ) :
    degree (rename p H) v = degree H (p.symm v) := by
  unfold degree
  have he : (rename p H).filter (fun e => v ∈ e) =
      rename p (H.filter (fun e => p.symm v ∈ e)) := by
    ext e
    simp only [mem_filter, mem_rename, mem_renameEdge, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [he]
  exact card_map _


lemma strip_permuted_pad (p : α ⊕ β ≃ α ⊕ β)
    (hp : ∀ a : α, p (Sum.inl a) = Sum.inl a) (F : Hyper α) :
    strip ((pad F).image (fun e => e.map p.toEmbedding)) = F := by
  have h (e : Finset α) : stripEdge ((padEdge (β := β) e).map p.toEmbedding) = e := by
    ext a
    simp only [stripEdge, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w,hw,hwa⟩
      have hh : w = Sum.inl a := p.injective (hwa.trans (hp a).symm)
      exact (inl_mem_padEdge _ _).mp (hh ▸ hw)
    · intro ha
      exact ⟨Sum.inl a, (inl_mem_padEdge _ _).mpr ha, hp a⟩
  ext e
  simp only [strip, pad, mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨f,hf,rfl⟩,rfl⟩,he⟩
    rw [h] at he
    exact he ▸ hf
  · intro he
    exact ⟨_, ⟨padEdge e, ⟨e,he,rfl⟩,rfl⟩,h e⟩



open HyperCycles (Cycles V Bits graph Gred)
variable {n : Cycles}

def lifted (u : ℕ) (x : Bits n) : Hyper (V n ⊕ Fin u) := pad (graph x)

lemma base_uniform (x : Bits n) : Uniform 3 (graph x) := by
  intro e he
  exact (HyperCycles.allEdges_iff_card _).mp (HyperCycles.graph_valid x he)

lemma lifted_uniform (u : ℕ) (x : Bits n) : Uniform (3+u) (lifted u x) := by
  simpa [lifted] using pad_uniform (β := Fin u) (base_uniform x)

lemma lifted_same_degree (u : ℕ) (x z : Bits n) (v : V n ⊕ Fin u) :
    degree (lifted u x) v = degree (lifted u z) v := by
  have h (a : V n) : degree (graph x) a = degree (graph z) a :=
    (HyperCycles.graph_degree x a).trans (HyperCycles.graph_degree z a).symm
  unfold lifted
  cases v with
  | inl a => rw [pad_degree_left,pad_degree_left]; exact h a
  | inr _ => rw [pad_degree_right,pad_degree_right]; exact card_of_degrees (by decide : 0 < 3)
                 (base_uniform x) (base_uniform z) h

theorem lifted_fiber_iff (u : ℕ) (x : Bits n) (H : Hyper (V n ⊕ Fin u)) :
    (Uniform (3+u) H ∧ ∀ v, degree H v = degree (lifted u x) v) ↔ ∃ z : Bits n, H = lifted u z := by
  constructor
  · rintro ⟨hu,hd⟩
    obtain ⟨hp,ht,hv⟩ := padded_fiber (base_uniform x)
      (show Uniform (3 + Fintype.card (Fin u)) H from by simpa using hu) hd
    obtain ⟨z,hz⟩ := (HyperCycles.fiber_iff (n := n) (strip H)).mp ⟨
      (fun e he => (HyperCycles.allEdges_iff_card e).mpr (ht _ he)),
      fun v => (hv v).trans (HyperCycles.graph_degree x v)⟩
    exact ⟨z,by rw [← hp,hz]; rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨lifted_uniform u z,lifted_same_degree u z x⟩

theorem lifted_exact_cost (u : ℕ) (x z : Bits n) :
    (lifted u x \ lifted u z).card = HyperCycles.cost x z := by
  rw [lifted,lifted,pad_difference,HyperCycles.exact_cost]

lemma degree_lt (x : Bits n) (a : V n) : degree (graph x) a < (graph x).card := by
  have dd : Disjoint (HyperCycles.pos n) (HyperCycles.matching x) :=
    HyperCycles.pos_zero_disj.mono_right (HyperCycles.matching_sub x)
  have mc : (HyperCycles.matching x).card = Fintype.card (HyperCycles.I n) := by
    rw [HyperCycles.matching, card_image_of_injective _ (HyperCycles.choiceInj x),card_univ]
  have hh : HyperCycles.degree (HyperCycles.pos n) a ≤ (HyperCycles.pos n).card :=
    card_le_card (filter_subset _ _)
  have hi : 3 ≤ Fintype.card (HyperCycles.I n) := by
    let j := a.2.1
    have ht := Fintype.card_le_of_injective (fun i : Fin (n.r j + 3) =>
      (⟨j,i⟩ : HyperCycles.I n)) (by intro i l h; simpa using h)
    rw [Fintype.card_fin] at ht
    exact le_trans (Nat.le_add_left _ _) ht
  change HyperCycles.degree (graph x) a < _
  rw [HyperCycles.graph,HyperCycles.degree_union dd,HyperCycles.matching_degree,
    card_union_of_disjoint dd,mc]
  omega

lemma lifted_degree_identifies (u : ℕ) (x : Bits n) (a : V n) {w : V n ⊕ Fin u}
    (h : degree (lifted u x) (Sum.inl a) = degree (lifted u x) w) :
    w = Sum.inl a := by
  unfold lifted at h
  cases w with
  | inl b =>
    rw [pad_degree_left, pad_degree_left] at h
    exact congrArg Sum.inl (HyperCycles.graph_distinct_degrees x h).symm
  | inr b =>
    rw [pad_degree_left, pad_degree_right] at h
    exact False.elim ((ne_of_lt (degree_lt x a)) h)

theorem lifted_iso (u : ℕ) (x z : Bits n) (p : V n ⊕ Fin u ≃ V n ⊕ Fin u)
    (he : rename p (lifted u x) = lifted u z) : x = z := by
  have hfix (a : V n) : p (Sum.inl a) = Sum.inl a := by
    have hd := degree_rename p (lifted u x) (p (Sum.inl a))
    rw [he, lifted_same_degree u z x, Equiv.symm_apply_apply] at hd
    exact lifted_degree_identifies u x a hd.symm
  have hh := strip_permuted_pad p hfix (graph x)
  have he' : (pad (graph x)).image (fun e => e.map p.toEmbedding) = pad (graph z) := by
    rw [rename, Finset.map_eq_image] at he
    exact he
  rw [he', strip_pad_hyper] at hh
  exact HyperCycles.graph_inj hh.symm

/-- Isomorphism classes are indexed by bits. Even arbitrary relabelings of the target
realization cannot decrease the switch cost if degrees are preserved pointwise. -/
def isoStep (u b : ℕ) (x z : Bits n) : Prop :=
  ∃ p : V n ⊕ Fin u ≃ V n ⊕ Fin u,
    (∀ a, degree (lifted u x) a = degree (rename p (lifted u z)) a) ∧
    (lifted u x \ rename p (lifted u z)).card ≤ b

theorem isoStep_eq (n : Cycles) (u b : ℕ) :
    @isoStep n u b = @HyperCycles.edgeStep n b := by
  funext x z
  apply propext
  rw [HyperCycles.edgeStep,HyperCycles.exact_cost,← lifted_exact_cost u]
  constructor
  · rintro ⟨p,hd,hc⟩
    have hu : Uniform (3+u) (rename p (lifted u z)) := by
      intro e he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
      change (f.map p.toEmbedding).card = _
      rw [card_map]
      exact lifted_uniform u z _ hf
    obtain ⟨w,hw⟩ := (lifted_fiber_iff u x _).mp ⟨hu,fun a => (hd a).symm⟩
    have hz := lifted_iso u z w p hw
    rwa [hw,← hz] at hc
  · intro hc
    exact ⟨Equiv.refl _,by simpa only [rename_id] using lifted_same_degree u x z,
      by simpa only [rename_id] using hc⟩

theorem lifted_component_criterion (x z : Bits n) (u b : ℕ) :
    Relation.ReflTransGen (isoStep u b) x z ↔
      HyperCycles.heavyPart b x = HyperCycles.heavyPart b z := by
  rw [isoStep_eq,HyperCycles.path_iff]

end Relabel
end HyperPadding


