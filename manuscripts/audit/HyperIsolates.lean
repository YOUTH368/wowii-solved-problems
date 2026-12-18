import HyperPadding
noncomputable section
namespace HyperPadding
open Finset
variable {α : Type} [DecidableEq α] {m : ℕ}

def embedE (m : ℕ) (e : Finset α) : Finset (α ⊕ Fin m) :=
  e.map ⟨Sum.inl,Sum.inl_injective⟩
omit [DecidableEq α] in
lemma embed_inj (m : ℕ) : Function.Injective (@embedE α m) := Finset.map_injective _
def extra (m : ℕ) (F : Hyper α) := F.image (embedE m)
omit [DecidableEq α] in
@[simp] lemma left_mem (a : α) (e : Finset α) : Sum.inl a ∈ embedE m e ↔ a ∈ e := by
  simp [embedE]

lemma extra_left (m : ℕ) (F : Hyper α) (a : α) :
    degree (extra m F) (Sum.inl a) = degree F a := by
  unfold degree extra
  rw [filter_image,card_image_of_injective _ (embed_inj _)]
  simp

lemma extra_right (F : Hyper α) (b : Fin m) : degree (extra m F) (Sum.inr b) = 0 := by
  simp [degree,extra,filter_image,embedE]

lemma extra_uniform {k : ℕ} {F : Hyper α} (h : Uniform k F) : Uniform k (extra m F) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  simpa [embedE] using h f hf

theorem extra_difference (m : ℕ) (F G : Hyper α) :
    (extra m F \ extra m G).card = (F \ G).card := by
  unfold extra
  rw [← image_sdiff _ _ (embed_inj _), card_image_of_injective _ (embed_inj _)]

lemma extra_inj (m : ℕ) : Function.Injective (@extra α _ m) := by
  intro F G h
  ext e
  have t := congrArg (fun H => embedE m e ∈ H) h
  simpa [extra,(embed_inj m).eq_iff] using t

variable [Fintype α]
theorem extra_fiber (F : Hyper α) (H : Hyper (α ⊕ Fin m)) (k : ℕ) :
    (Uniform k H ∧ ∀ v, degree H v = degree (extra m F) v) ↔
    ∃ G : Hyper α, Uniform k G ∧ (∀ v, degree G v = degree F v) ∧ H = extra m G := by
  constructor
  · rintro ⟨hu,hd⟩
    have hi (e) (he : e ∈ H) : embedE m (stripEdge e) = e := by
      ext v
      cases v with
      | inl a => simp [stripEdge]
      | inr b =>
        have hh := hd (Sum.inr b)
        rw [extra_right] at hh
        have hn : Sum.inr b ∉ e := fun hb =>
          (ne_of_gt (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hb⟩⟩)) hh
        simp [embedE,hn]
    have he : H = extra m (strip H) := by
      rw [extra,strip,image_image]
      exact (image_congr (fun e he => hi e he) |>.trans image_id).symm
    refine ⟨strip H,?_,?_,he⟩
    · intro e h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      have ht := congrArg Finset.card (hi f hf)
      simpa [embedE] using ht.trans (hu f hf)
    · intro a
      have h := hd (Sum.inl a)
      rw [he,extra_left,extra_left] at h
      exact h
  · rintro ⟨G,hu,hd,rfl⟩
    refine ⟨extra_uniform hu,?_⟩
    rintro (a|b)
    · rw [extra_left,extra_left,hd]
    · rw [extra_right,extra_right]

theorem extra_isomorphism (F G : Hyper α) (p : α ⊕ Fin m ≃ α ⊕ Fin m)
    (hp : ∀ a, 0 < degree F a) (h : rename p (extra m F) = extra m G) :
    ∃ q : α ≃ α, rename q F = G := by
  have hl (a : α) : ∃ c : α, p (Sum.inl a) = Sum.inl c := by
    have hd := degree_rename p (extra m F) (p (Sum.inl a))
    rw [h,Equiv.symm_apply_apply,extra_left] at hd
    cases he : p (Sum.inl a) with
    | inl c => exact ⟨c,rfl⟩
    | inr b =>
      rw [he,extra_right] at hd
      exact (ne_of_lt (hp a) hd).elim
  choose f hf using hl
  have hin : Function.Injective f := by
    intro a c he
    exact Sum.inl_injective (p.injective (by rw [hf,hf,he]))
  let q := Equiv.ofBijective f (⟨hin,Finite.surjective_of_injective hin⟩)
  refine ⟨q,extra_inj m ?_⟩
  rw [← h]
  simp only [extra,rename,map_eq_image,image_image]
  apply image_congr
  intro e _
  change embedE m (renameEdge q e) = renameEdge p (embedE m e)
  simp [embedE,renameEdge,map_eq_image,image_image,Function.comp_def,hf,q]
  rfl

end HyperPadding
