/- SPDX-License-Identifier: MIT -/
import CompositeStrongUniformCount

namespace PrimePackingObstruction
open Finset

/-- General capacity lemma: a marked item cannot be in the reserve, and no
compatible pair has two marked endpoints. Even with arbitrarily many
reserved items, at most half the original set can be marked. -/
theorem packing_capacity (X R A B : Finset ℕ) (P : ℕ→Prop) [DecidablePred P]
    (hR : R⊆X) (hAB : A∪B=X\R) (hdis : Disjoint A B)
    (e : A≃B) (hr : ∀ a∈R,¬P a)
    (hp : ∀ a:A,¬(P a.val ∧ P (e a).val)) :
    (X.filter P).card≤X.card/2 := by
  let Z:=B.filter P
  let W:=A.filter (fun a=>¬P a)
  let f : Z→W := fun z =>
    let b : B := ⟨z.val,(mem_filter.mp z.property).1⟩
    let a : A := e.symm b
    ⟨a.val,mem_filter.mpr ⟨a.property,fun ha=>hp a ⟨ha,by rw [show e a=b from e.apply_symm_apply b]; exact (mem_filter.mp z.property).2⟩⟩⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have h := congrArg Subtype.val he
    have h' : e.symm ⟨x.val,(mem_filter.mp x.property).1⟩ =
        e.symm ⟨y.val,(mem_filter.mp y.property).1⟩ := Subtype.ext h
    exact congrArg (fun z : B=>z.val) (e.symm.injective h')
  have hz : Z.card≤W.card := by
    have := Fintype.card_le_of_injective f hinj
    simpa only [Fintype.card_coe] using this
  have hF : X.filter P = (A.filter P)∪Z := by
    ext a
    simp only [Z,mem_filter,mem_union]
    constructor
    · rintro ⟨ha,hp⟩
      have hN : a∉R := fun hm=>hr a hm hp
      have hM : a∈A∪B := hAB.symm ▸ mem_sdiff.mpr ⟨ha,hN⟩
      exact (mem_union.mp hM).elim (fun h=>Or.inl ⟨h,hp⟩) (fun h=>Or.inr ⟨h,hp⟩)
    · intro h
      have hM : a∈A∪B := mem_union.mpr (h.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1))
      have hX : a∈X := (mem_sdiff.mp (hAB ▸ hM)).1
      exact ⟨hX,h.elim And.right And.right⟩
  have hd : Disjoint (A.filter P) Z := by
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp hdis (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have hsplit : (A.filter P).card+W.card=A.card := card_filter_add_card_filter_not _
  have hce : A.card=B.card := by simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hABc : A.card+B.card=X.card-R.card := by
    rw [←card_union_of_disjoint hdis,hAB,card_sdiff_of_subset hR]
  rw [hF,card_union_of_disjoint hd]
  omega

/-- A divisor p>1 of n gives an unavoidable population constraint for
every decomposition into unit singletons and jointly coprime pairs. -/
theorem prime_packing_capacity (n p : ℕ) (hp : 1<p) (hd : p∣n)
    (X R A B : Finset ℕ) (hR : R⊆X) (hAB : A∪B=X\R) (hdis : Disjoint A B)
    (e : A≃B) (hu : ∀ a∈R,n.Coprime a)
    (hg : ∀ a:A,n.gcd (a.val.gcd (e a).val)=1) :
    (X.filter (fun a=>p∣a)).card≤X.card/2 := by
  apply packing_capacity X R A B (fun a=>p∣a) hR hAB hdis e
  · intro a ha hpa
    have hh := Nat.dvd_gcd hd hpa
    have he : n.gcd a=1 := hu a ha
    rw [he] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro a ⟨h1,h2⟩
    have h := Nat.dvd_gcd hd (Nat.dvd_gcd h1 h2)
    rw [hg a] at h
    have := Nat.dvd_one.mp h
    omega

#print axioms packing_capacity
#print axioms prime_packing_capacity
end PrimePackingObstruction
