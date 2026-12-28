/- SPDX-License-Identifier: MIT -/
import TranslationDegrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

namespace NinePoolPadding
open Finset TranslationDegrees

abbrev Pool := ZMod 9
abbrev Dummy (M : ℕ) := Pool × Fin M
abbrev Pick (M : ℕ) := Pool → Fin M
abbrev Config (M : ℕ) := Pool × Pick M

def poolCut (d : ℕ) : Finset Pool := univ.filter (fun j=>j.val<d)

theorem poolCut_card (d : ℕ) (hd : d≤9) : (poolCut d).card=d := by
  interval_cases d <;> decide

def pools (d : ℕ) (s : Pool) : Finset Pool := shifted (poolCut d) s

theorem pools_card (d : ℕ) (hd:d≤9) (s:Pool) : (pools d s).card=d := by
  unfold pools shifted
  rw [card_image_of_injective _ (add_right_injective s),poolCut_card d hd]

def padding {M : ℕ} (d : ℕ) (c : Config M) : Finset (Dummy M) :=
    (pools d c.1).image (fun j=>(j,c.2 j))

theorem padding_card {M : ℕ} (d : ℕ) (hd:d≤9) (c:Config M) : (padding d c).card=d := by
  unfold padding
  rw [card_image_of_injective _ (fun i j he=>congrArg Prod.fst he),pools_card d hd]

theorem mem_padding {M : ℕ} (d:ℕ) (c:Config M) (j:Pool) (x:Fin M) :
    (j,x)∈padding d c ↔ j∈pools d c.1 ∧ c.2 j=x := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩:=mem_image.mp h
    have hij:=congrArg Prod.fst he
    dsimp at hij
    subst i
    exact ⟨hi,congrArg Prod.snd he⟩
  · rintro ⟨hj,hx⟩
    exact mem_image.mpr ⟨j,hj,Prod.ext rfl hx⟩

def fixedSet {M : ℕ} (J : Finset Pool) (a : Pick M) : Finset (Pick M) :=
    univ.filter (fun f=>∀ j∈J,f j=a j)

/-- Fixing specified coordinates of a function leaves all others free. -/
theorem fixed_card {M : ℕ} (J : Finset Pool) (a : Pick M) :
    (fixedSet J a).card=M^(9-J.card) := by
  classical
  let e : (fixedSet J a) ≃ ({j : Pool // j∉J}→Fin M) :=
    { toFun := fun f j=>f.val j.val
      invFun := fun g=>⟨fun j=>if hj:j∈J then a j else g ⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,by
        intro j hj
        simp [hj]⟩⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext j
        dsimp
        by_cases hj:j∈J
        · simp [hj,((mem_filter.mp f.property).2 j hj)]
        · simp [hj]
      right_inv := by
        intro g
        funext j
        simp [j.property] }
  have hcard : Fintype.card {j : Pool // j∉J}=9-J.card := by
    rw [Fintype.card_subtype_compl]
    simp
  calc
    _ = Fintype.card (fixedSet J a) := by simp
    _ = Fintype.card ({j : Pool // j∉J}→Fin M) := Fintype.card_congr e
    _ = _ := by rw [Fintype.card_fun,Fintype.card_fin,hcard]

theorem eval_card {M : ℕ} (j : Pool) (x : Fin M) :
    ((univ : Finset (Pick M)).filter (fun f=>f j=x)).card=M^8 := by
  have h := fixed_card ({j}:Finset Pool) (fun _=>x)
  simpa [fixedSet] using h

theorem eval_pair_card {M : ℕ} (i j : Pool) (x y : Fin M) (hij:i≠j) :
    ((univ : Finset (Pick M)).filter (fun f=>f i=x ∧ f j=y)).card=M^7 := by
  let a : Pick M := fun p=>if p=i then x else y
  have h := fixed_card ({i,j}:Finset Pool) a
  have he : fixedSet ({i,j}:Finset Pool) a =
      (univ : Finset (Pick M)).filter (fun f=>f i=x ∧ f j=y) := by
    ext f
    simp [fixedSet,a,Ne.symm hij]
  rw [he,card_insert_of_notMem (by simpa using hij),card_singleton] at h
  exact h

theorem config_card (M : ℕ) : Fintype.card (Config M)=9*M^9 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]

def hits {M : ℕ} (d : ℕ) (v : Dummy M) : Finset (Config M) :=
    univ.filter (fun c=>v∈padding d c)

def pairHits {M : ℕ} (d : ℕ) (v u : Dummy M) : Finset (Config M) :=
    univ.filter (fun c=>v∈padding d c ∧ u∈padding d c)

theorem hits_eq_product {M : ℕ} (d:ℕ) (j:Pool) (x:Fin M) :
    hits d (j,x)=hit (poolCut d) j ×ˢ (univ.filter (fun f:Pick M=>f j=x)) := by
  ext c
  rcases c with ⟨s,f⟩
  simp [hits,mem_padding,hit,pools]

theorem hits_card {M : ℕ} (d:ℕ) (hd:d≤9) (j:Pool) (x:Fin M) :
    (hits d (j,x)).card=d*M^8 := by
  rw [hits_eq_product,card_product,hit_card,poolCut_card d hd,eval_card]

theorem pairHits_cross_bound {M : ℕ} (d:ℕ) (hd:d≤9) (i j:Pool) (x y:Fin M) (hij:i≠j) :
    (pairHits d (i,x) (j,y)).card≤d*M^7 := by
  have hsub : pairHits d (i,x) (j,y) ⊆
      hit (poolCut d) i ×ˢ (univ.filter fun f:Pick M=>f i=x ∧ f j=y) := by
    intro c hc
    obtain ⟨hi,hj⟩:=(mem_filter.mp hc).2
    have h1:=(mem_padding d c i x).mp hi
    have h2:=(mem_padding d c j y).mp hj
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1.1⟩,mem_filter.mpr ⟨mem_univ _,h1.2,h2.2⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ = _ := by rw [card_product,hit_card,poolCut_card d hd,eval_pair_card i j x y hij]

theorem pairHits_same_pool_empty {M : ℕ} (d : ℕ) (j : Pool) (x y : Fin M) (hxy:x≠y) :
    pairHits d (j,x) (j,y)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hx,hy⟩:=(mem_filter.mp hc).2
  exact hxy (((mem_padding d c j x).mp hx).2.symm.trans ((mem_padding d c j y).mp hy).2)

#print axioms poolCut_card
#print axioms padding_card
#print axioms mem_padding
#print axioms fixed_card
#print axioms eval_card
#print axioms eval_pair_card
#print axioms config_card
#print axioms hits_card
#print axioms pairHits_cross_bound
#print axioms pairHits_same_pool_empty
end NinePoolPadding
