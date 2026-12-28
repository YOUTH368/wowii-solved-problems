/- SPDX-License-Identifier: MIT -/
import MixedFamilyMatching
import TranslationDegrees

namespace MixedFamilyBudget
open Finset BigOperators MixedFamilyIndex MixedFamilyLabels MixedFamilyMatching MixedPoolQuality TranslationDegrees
open MixedEightActualBlock
variable {k : ℕ}

noncomputable def keepValid (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool) :
    Fin (M.card/4)→Bool := by
  classical
  exact fun g=>decide (validGroup M σ χ g)

theorem keepValid_spec (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool) :
    ValidKeep M σ χ (keepValid M σ χ) := by
  classical
  intro g hg
  exact of_decide_eq_true hg

theorem bad_card_eq (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool) :
    Fintype.card (Bad M (keepValid M σ χ))=(badGroups M σ χ).card := by
  classical
  let e : Bad M (keepValid M σ χ)≃(badGroups M σ χ) :=
    { toFun := fun g=>⟨g.val,mem_filter.mpr ⟨mem_univ _,by
          have h : decide (validGroup M σ χ g.val)=false := g.property
          exact of_decide_eq_false h⟩⟩
      invFun := fun g=>⟨g.val,decide_eq_false ((mem_filter.mp g.property).2)⟩
      left_inv := fun g=>Subtype.ext rfl
      right_inv := fun g=>Subtype.ext rfl }
  simpa using Fintype.card_congr e

theorem slot_card_bounds {M : Finset (Fin k)} {keep : Fin (M.card/4)→Bool} (t : Tag M keep) :
    2≤Fintype.card (Slot t) ∧ Fintype.card (Slot t)≤4 := by
  cases t
  · change 2≤Fintype.card (Fin 4) ∧ Fintype.card (Fin 4)≤4; decide
  · change 2≤Fintype.card (Fin 2) ∧ Fintype.card (Fin 2)≤4; decide

theorem tag_card_bound (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (hEven : Even M.card) : Fintype.card (Tag M keep)≤M.card/2 := by
  classical
  have h := familySlot_card M σ keep hEven
  rw [Fintype.card_sigma] at h
  have hh : ∑ _t:Tag M keep,2≤∑ t:Tag M keep,Fintype.card (Slot t) := sum_le_sum (fun t _=>(slot_card_bounds t).1)
  rw [h] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  change Fintype.card (Tag M keep)*2≤M.card at hh
  omega

theorem support_size (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (hkeep : ValidKeep M σ χ keep) (t : Tag M keep) :
    (support M σ keep χ t).card≤8 := by
  rw [support_card M σ keep χ hkeep t]
  have :=(slot_card_bounds t).2
  omega

noncomputable def goodActive (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (δ : V k) : Finset (Good M keep) :=
  univ.filter (fun g=>HasDifference (support M σ keep χ (.inl g)) δ)

theorem goodActive_card (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (hkeep : ValidKeep M σ χ keep) (δ : V k) (_hδ : δ≠0) :
    (goodActive M σ keep χ δ).card≤(diffGroups M σ χ δ).card := by
  classical
  apply card_le_card_of_injOn (fun g:Good M keep=>g.val)
  · intro g hg
    have h := (mem_filter.mp hg).2
    rw [support_good] at h
    obtain ⟨x,hx,y,hy,he⟩:=h
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,⟨hkeep g.val g.property,i,j,he⟩⟩
  · exact Subtype.val_injective.injOn

theorem active_cover (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (δ : V k) :
    active (support M σ keep χ) δ⊆
      (goodActive M σ keep χ δ).image (Sum.inl : Good M keep→Tag M keep) ∪
      (univ : Finset (Bad M keep×Fin 2)).image (fun q=> (Sum.inr (Sum.inl q):Tag M keep)) ∪
      (univ : Finset (Fin (M.card%4/2))).image (fun q=> (Sum.inr (Sum.inr q):Tag M keep)) := by
  intro t ht
  have hh := (mem_filter.mp ht).2
  rcases t with g|⟨g,z⟩|t
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(g,z),mem_univ _,rfl⟩))
  · exact mem_union_right _ (mem_image.mpr ⟨t,mem_univ _,rfl⟩)

theorem large_active_bound (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool)
    (r : ℕ) (hBad : (badGroups M σ χ).card<r)
    (hGood : ∀ δ:V k,δ≠0→(diffGroups M σ χ δ).card<r) (δ : V k) (hδ : δ≠0) :
    (active (support M σ (keepValid M σ χ) χ) δ).card≤3*r := by
  let keep := keepValid M σ χ
  let A := (goodActive M σ keep χ δ).image (Sum.inl : Good M keep→Tag M keep)
  let B := (univ : Finset (Bad M keep×Fin 2)).image (fun q=> (Sum.inr (Sum.inl q):Tag M keep))
  let C := (univ : Finset (Fin (M.card%4/2))).image (fun q=> (Sum.inr (Sum.inr q):Tag M keep))
  have hA : A.card<r := card_image_le.trans_lt ((goodActive_card M σ keep χ (keepValid_spec M σ χ) δ hδ).trans_lt (hGood δ hδ))
  have hB : B.card≤2*(badGroups M σ χ).card := by
    have h := card_image_le (s:=(univ : Finset (Bad M keep×Fin 2))) (f:=fun q=>(Sum.inr (Sum.inl q):Tag M keep))
    rw [card_univ,Fintype.card_prod,Fintype.card_fin] at h
    change B.card≤Fintype.card (Bad M (keepValid M σ χ))*2 at h
    rw [bad_card_eq M σ χ] at h
    omega
  have hC : C.card≤1 := by
    have h := card_image_le (s:=(univ : Finset (Fin (M.card%4/2)))) (f:=fun q=>(Sum.inr (Sum.inr q):Tag M keep))
    rw [card_univ,Fintype.card_fin] at h
    change C.card≤M.card%4/2 at h
    omega
  have hCov : (active (support M σ keep χ) δ).card≤A.card+B.card+C.card := by
    calc
      _ ≤ (A∪B∪C).card := card_le_card (active_cover M σ keep χ δ)
      _ ≤ (A∪B).card+C.card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  change (active (support M σ keep χ) δ).card≤3*r
  omega

/-- Concrete mixed-pool family selection with both small-pool repair and
large-pool sparse-group alternatives. Every nonzero difference is present in
at most 4r+3 supports, and all keep tags are valid. -/
theorem choose_mixed_family (M : Finset (Fin k)) (χ : Fin k→Bool) (hEven : Even M.card)
    (r : ℕ) (hBudget : (4*k+1)*256^r<r.factorial) :
    ∃ (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool),
      ValidKeep M σ χ keep ∧
      (∀ δ : V k,δ≠0→(active (support M σ keep χ) δ).card≤4*r+3) := by
  classical
  by_cases hSmall : M.card<8*r+8
  · let σ : Equiv.Perm M := Equiv.refl _
    let keep : Fin (M.card/4)→Bool := fun _=>false
    refine ⟨σ,keep,?_,?_⟩
    · intro g hg
      contradiction
    · intro δ _
      have h := tag_card_bound M σ keep hEven
      have hc : (active (support M σ keep χ) δ).card≤Fintype.card (Tag M keep) := by
        rw [←card_univ]
        exact card_le_card (subset_univ _)
      exact hc.trans (h.trans (by omega))
  · have hN : 0<M.card := by omega
    have hr : 8*r≤M.card := by omega
    obtain ⟨σ,hBad,hGood,_,_,_,_⟩:=sparse_valid_pool M χ r hN hr hBudget
    refine ⟨σ,keepValid M σ χ,keepValid_spec M σ χ,?_⟩
    intro δ hδ
    exact (large_active_bound M σ χ r hBad hGood δ hδ).trans (by omega)

#print axioms keepValid_spec
#print axioms bad_card_eq
#print axioms tag_card_bound
#print axioms support_size
#print axioms goodActive_card
#print axioms active_cover
#print axioms large_active_bound
#print axioms choose_mixed_family
end MixedFamilyBudget
