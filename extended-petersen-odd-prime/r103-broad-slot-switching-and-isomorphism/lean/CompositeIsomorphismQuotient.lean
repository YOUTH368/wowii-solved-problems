/- SPDX-License-Identifier: MIT -/
import CompositeMultiplierCandidates

namespace CompositeIsomorphismQuotient
open Finset EPGOrbit EPGGraph CompositeMultiplierCandidates
variable {n : ℕ} [NeZero n]

/-- This proposition is the specific literature premise, not a new Lean
axiom or an asserted proof of graph isomorphism classification. -/
def HRMultiplierProperty (n k : ℕ) [NeZero n] : Prop :=
  ∀ R S : Finset (ZMod n), R⊆positiveLengths n → S⊆positiveLengths n →
    R.card=k → S.card=k → Nonempty (extendedPetersen R ≃g extendedPetersen S) →
    ∃ (u : (ZMod n)ˣ) (b : Bool), S=candidateOf u b R

def isoSetoid (n : ℕ) [NeZero n] : Setoid (Finset (ZMod n)) where
  r R S := Nonempty (extendedPetersen R ≃g extendedPetersen S)
  iseqv := ⟨fun _=>⟨SimpleGraph.Iso.refl⟩,fun ⟨f⟩=>⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩=>⟨g.comp f⟩⟩

noncomputable local instance : DecidableEq (Quotient (isoSetoid n)) := Classical.decEq _

def isoClass (R : Finset (ZMod n)) : Quotient (isoSetoid n) := Quotient.mk (isoSetoid n) R

theorem isoClass_eq_iff (R S : Finset (ZMod n)) :
    isoClass R=isoClass S ↔ Nonempty (extendedPetersen R ≃g extendedPetersen S) :=
  ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound h⟩

theorem class_fiber_bound (h1:1 < n) (hn:n%2=1) (k:ℕ)
    (hr:HRMultiplierProperty n k) (F : Finset (Finset (ZMod n)))
    (hF:∀ R∈F,R⊆positiveLengths n ∧ R.card=k) (q : Quotient (isoSetoid n))
    (hq:q∈F.image isoClass) : (F.filter (fun R=>isoClass R=q)).card≤n.totient := by
  classical
  obtain ⟨R,hR,he⟩ := mem_image.mp hq
  apply le_trans _ (multiplierCandidates_card h1 hn R)
  apply card_le_card
  intro S hS
  obtain ⟨hs,hes⟩ := mem_filter.mp hS
  have hi := (isoClass_eq_iff R S).mp (he.trans hes.symm)
  obtain ⟨u,b,hu⟩ := hr R S (hF R hR).1 (hF S hs).1 (hF R hR).2 (hF S hs).2 hi
  rw [hu]
  exact multiplierCandidates_mem h1 hn R u b

/-- Conditional squarefree multiplier classification yields actual graph
nonisomorphic representatives, with quantitative cardinal lower bound. -/
theorem distinct_iso_representatives (h1:1 < n) (hn:n%2=1) (k:ℕ)
    (hr:HRMultiplierProperty n k) (F : Finset (Finset (ZMod n)))
    (hF:∀ R∈F,R⊆positiveLengths n ∧ R.card=k) :
    ∃ G⊆F, F.card≤n.totient*G.card ∧
      ∀ R∈G,∀ S∈G,R≠S → ¬Nonempty (extendedPetersen R ≃g extendedPetersen S) := by
  classical
  let Q:=F.image isoClass
  have hbound : F.card≤n.totient*Q.card := card_le_mul_card_image F n.totient
    (fun q hq=>class_fiber_bound h1 hn k hr F hF q hq)
  let repr : Quotient (isoSetoid n)→Finset (ZMod n) := fun q=>
    if h:q∈Q then Classical.choose (mem_image.mp h) else ∅
  have hrepr (q) (hq:q∈Q) : repr q∈F ∧ isoClass (repr q)=q := by
    unfold repr
    rw [dif_pos hq]
    exact Classical.choose_spec (mem_image.mp hq)
  let G:=Q.image repr
  have hcard : G.card=Q.card := by
    unfold G
    apply card_image_of_injOn
    intro q hq p hp he
    exact (hrepr q hq).2.symm.trans ((congrArg isoClass he).trans (hrepr p hp).2)
  refine ⟨G,?_,by rwa [hcard],?_⟩
  · intro R hR
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hR
    exact (hrepr q hq).1
  · intro R hR S hS hne hIso
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hR
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hS
    have he := (isoClass_eq_iff _ _).mpr hIso
    rw [(hrepr q hq).2,(hrepr p hp).2] at he
    exact hne (congrArg repr he)

theorem distinct_iso_ceiling (h1:1 < n) (hn:n%2=1) (k:ℕ)
    (hr:HRMultiplierProperty n k) (F : Finset (Finset (ZMod n)))
    (hF:∀ R∈F,R⊆positiveLengths n ∧ R.card=k) :
    ∃ G⊆F, (F.card+n.totient-1)/n.totient ≤ G.card ∧
      ∀ R∈G,∀ S∈G,R≠S → ¬Nonempty (extendedPetersen R ≃g extendedPetersen S) := by
  obtain ⟨G,hG,hc,hiso⟩ := distinct_iso_representatives h1 hn k hr F hF
  refine ⟨G,hG,?_,hiso⟩
  have hp : 0<n.totient := Nat.totient_pos.mpr (by omega)
  apply (Nat.div_le_iff_le_mul hp).mpr
  rw [mul_comm G.card n.totient]
  omega

#print axioms isoClass_eq_iff
#print axioms class_fiber_bound
#print axioms distinct_iso_representatives
#print axioms distinct_iso_ceiling
end CompositeIsomorphismQuotient
