import HyperBudget
noncomputable section
namespace HyperPadding
open Finset
variable {A : Type} [DecidableEq A]

lemma diff_degree (F G : Hyper A) (a : A) :
    degree (F \ G) a + degree (F ∩ G) a = degree F a := by
  have hd : Disjoint (F \ G) (F ∩ G) :=
    disjoint_left.mpr fun e h g => (mem_sdiff.mp h).2 (mem_inter.mp g).2
  have hu : (F \ G) ∪ (F ∩ G) = F := by ext; simp; tauto
  unfold degree
  conv_rhs => rw [← hu,filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

theorem exchange [Fintype A] {F G : Hyper A} {k : ℕ} (hk : 0 < k)
    (hu : Uniform k F) (hf : feasible k F G) :
    (F \ G).card = (G \ F).card ∧
    (∀ a, degree (F \ G) a = degree (G \ F) a) ∧
    (F \ (F \ G)) ∪ (G \ F) = G := by
  have hd (a : A) : degree (F \ G) a = degree (G \ F) a := by
    have h := diff_degree G F a
    rw [inter_comm,hf.2] at h
    exact Nat.add_right_cancel ((diff_degree F G a).trans h.symm)
  refine ⟨card_of_degrees hk (fun _ h => hu _ (mem_sdiff.mp h).1)
    (fun _ h => hf.1 _ (mem_sdiff.mp h).1) hd,hd,?_⟩
  ext; simp; tauto

abbrev Pattern := Σ n : ℕ, Hyper (Fin n) × Hyper (Fin n)
def size (p : Pattern) := p.2.1.card
def realize (p : Pattern) (F G : Hyper A) : Prop :=
  ∃ f : Fin p.1 ↪ A, (p.2.1.image (fun e => e.map f)) = F \ G ∧
    (p.2.2.image (fun e => e.map f)) = G \ F

theorem size_realized {F G : Hyper A} {p : Pattern} (hp : realize p F G) :
    size p = (F \ G).card := by
  obtain ⟨f,h,_⟩ := hp
  rw [← h,card_image_of_injective _ (map_injective f)]
  rfl

theorem all_patterns [Fintype A] (F G : Hyper A) : ∃ p : Pattern, realize p F G := by
  let f := Fintype.equivFin A
  let enc := fun e : Finset A => e.map f.toEmbedding
  have hh (H : Hyper A) : (H.image enc).image (fun e => e.map f.symm.toEmbedding) = H := by
    rw [image_image]
    have hg : (fun e => Finset.map f.symm.toEmbedding e) ∘ enc = id := by
      funext e
      simp [enc,map_eq_image,image_image,Function.comp_def]
    rw [hg,image_id]
  exact ⟨⟨_,(F \ G).image enc,(G \ F).image enc⟩,f.symm.toEmbedding,hh _,hh _⟩

def works (k : ℕ) (S : Set Pattern) :=
  ∀ (B : Type) [Fintype B] [DecidableEq B], ∀ F G : Hyper B, Uniform k F → feasible k F G →
    Relation.ReflTransGen (fun X Y => feasible k X Y ∧ ∃ p ∈ S, realize p X Y) F G

theorem countable_suffices (k : ℕ) : ∃ S : Set Pattern, S.Countable ∧ works k S := by
  refine ⟨Set.univ,Set.countable_univ,?_⟩
  intro B _ _ F G _ h
  obtain ⟨p,hp⟩ := all_patterns F G
  exact .single ⟨h,p,Set.mem_univ _,hp⟩

theorem finite_impossible (k : ℕ) (hk : 3 ≤ k) (S : Set Pattern) (hS : S.Finite) : ¬ works k S := by
  intro hw
  let b := hS.toFinset.sup size
  let N := k + 3*(b+3)
  have h : universal k N b true := by
    intro B _ _ _ F G hu hf
    have hm : (fun X Y : Hyper B => feasible k X Y ∧ ∃ p ∈ S, realize p X Y) ≤
        move k b true := by
      rintro X Y ⟨hd,p,hp,he⟩
      exact ⟨hd,Or.inl ((size_realized he).symm.le.trans (le_sup (f := size)
        (hS.mem_toFinset.mpr hp)))⟩
    exact Relation.ReflTransGen.mono hm F G (hw B F G hu hf)
  have hl := universal_lower k N b h hk (by unfold N; omega)
  unfold N at hl
  omega

end HyperPadding
