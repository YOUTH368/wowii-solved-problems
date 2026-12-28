/- SPDX-License-Identifier: MIT -/
import SignedCycleKey

namespace SignedCycleArithmetic
open Finset EPGOrbit SignedCycleKey

def foldCanonical {k : ℕ} (x : V k) : V k :=
  if x∈positiveLengths (4*k+1) then x else -x

theorem fold_mem {k : ℕ} {x : V k} (hx : x≠0) :
    foldCanonical x∈positiveLengths (4*k+1) := by
  unfold foldCanonical
  by_cases h : x∈positiveLengths (4*k+1)
  · rwa [if_pos h]
  · rw [if_neg h]
    exact (positiveLengths_one_orientation (by omega) hx).resolve_left h

theorem fold_class {k : ℕ} (x : V k) : SameFold x (foldCanonical x) := by
  unfold foldCanonical
  split
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

theorem fold_eq_iff {k : ℕ} {x y : V k} (hx : x≠0) (hy : y≠0) :
    foldCanonical x=foldCanonical y ↔ SameFold x y := by
  constructor
  · intro h
    exact fold_trans (fold_class x) (h ▸ fold_symm (fold_class y))
  · intro h
    exact positive_fold_unique (fold_mem hx) (fold_mem hy)
      (fold_trans (fold_symm (fold_class x)) (fold_trans h (fold_class y)))

def cycleRaw {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k) (b : Bool) (i : Fin k) : V k :=
  if b then a i+a (p i) else a i+a i

def cycleLengths {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k) (b : Bool) (i : Fin k) : V k :=
  foldCanonical (cycleRaw a p b i)

/-- Only a nonzero and pairwise signed-distinct test on the 2k raw modular
sums is needed: cardinality forces coverage of every reduced direction. -/
theorem cycle_certificate {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k)
    (hz : ∀ b i,cycleRaw a p b i≠0)
    (hd : ∀ i j : Bool×Fin k, SameFold (cycleRaw a p i.1 i.2) (cycleRaw a p j.1 j.2) → i=j) :
    Function.Injective (fun t : Bool×Fin k=>cycleLengths a p t.1 t.2) ∧
    (∀ b i,cycleLengths a p b i∈positiveLengths (4*k+1)) ∧
    (∀ x∈positiveLengths (4*k+1),∃ b i,cycleLengths a p b i=x) := by
  let f := fun t : Bool×Fin k => cycleLengths a p t.1 t.2
  have hi : Function.Injective f := by
    intro i j h
    exact hd i j ((fold_eq_iff (hz i.1 i.2) (hz j.1 j.2)).mp h)
  have hm (b i) : cycleLengths a p b i∈positiveLengths (4*k+1) := fold_mem (hz b i)
  have hs : (univ.image f)⊆positiveLengths (4*k+1) := by
    intro x hx
    obtain ⟨⟨b,i⟩,_,rfl⟩:=mem_image.mp hx
    exact hm b i
  have hc : (univ.image f).card=(positiveLengths (4*k+1)).card := by
    rw [card_image_of_injective _ hi,card_positiveLengths]
    simp
    omega
  have he := eq_of_subset_of_card_le hs (by omega : (positiveLengths (4*k+1)).card≤(univ.image f).card)
  refine ⟨hi,hm,?_⟩
  intro x hx
  rw [←he] at hx
  obtain ⟨⟨b,i⟩,_,hi⟩ := mem_image.mp hx
  exact ⟨b,i,hi⟩

#print axioms fold_mem
#print axioms fold_class
#print axioms fold_eq_iff
#print axioms cycle_certificate
end SignedCycleArithmetic
