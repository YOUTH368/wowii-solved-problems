/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairDefinitions
import Mathlib
namespace PartnerGrouping
open Finset CompositeVariablePairCapacity

theorem grouping_of_partner (n:ℕ) (X R:Finset ℕ) (hR:R⊆X)
    (hc:R.card=X.card%2) (hu:∀a∈R,n.Coprime a) (p:ℕ→ℕ)
    (hp:∀a∈X\R,p a∈X\R ∧ p (p a)=a ∧ p a≠a ∧ n.gcd (a.gcd (p a))=1) :
    CoprimeGrouping n X := by
  classical
  let Y:=X\R
  let A:=Y.filter fun a=>a < p a
  let B:=Y.filter fun a=>p a < a
  have hA (a:ℕ) : a∈A ↔ a∈Y ∧ a < p a := by simp [A]
  have hB (a:ℕ) : a∈B ↔ a∈Y ∧ p a < a := by simp [B]
  have hab : A∪B=Y:=by
    ext a
    simp only [mem_union,hA,hB]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      rcases lt_or_gt_of_ne (hp a h).2.2.1.symm with hh|hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr ⟨h,hh⟩
  have hdis:Disjoint A B:=by
    rw [disjoint_left]
    intro a ha hb
    exact lt_asymm (hA a |>.mp ha).2 (hB a |>.mp hb).2
  let f:A→B:=fun a=>⟨p a,(hB _).mpr ⟨(hp a ((hA _).mp a.prop).1).1,
    by rw [(hp a ((hA _).mp a.prop).1).2.1];exact (hA _ |>.mp a.prop).2⟩⟩
  let g:B→A:=fun a=>⟨p a,(hA _).mpr ⟨(hp a ((hB _).mp a.prop).1).1,
    by rw [(hp a ((hB _).mp a.prop).1).2.1];exact (hB _ |>.mp a.prop).2⟩⟩
  let e:A≃B:=⟨f,g,fun a=>Subtype.ext ((hp a ((hA _).mp a.prop).1).2.1),
    fun a=>Subtype.ext ((hp a ((hB _).mp a.prop).1).2.1)⟩
  exact ⟨R,A,B,hR,hc,hu,hab,hdis,e,fun a=>(hp a ((hA _).mp a.prop).1).2.2.2⟩

#print axioms grouping_of_partner
end PartnerGrouping
