/- SPDX-License-Identifier: MIT -/
import TranslationDegrees

namespace TranslationPacking
open Finset TranslationDegrees
variable {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]

/-- One translated support per tag, disjoint from every other selected
support. The pairs retain all indexed edge occurrences. -/
def APerfect (U : T→Finset G) (M : Finset (T×G)) : Prop :=
  (∀ t,∃! g,(t,g)∈M) ∧
  ∀ p∈M,∀ q∈M,p≠q→Disjoint (shifted (U p.1) p.2) (shifted (U q.1) q.2)

omit [Fintype G] [Fintype T] [DecidableEq T] in
theorem placements_of_aperfect (U : T→Finset G) (M : Finset (T×G))
    (h : APerfect U M) :
    ∃ g:T→G,∀ t u,t≠u→Disjoint (shifted (U t) (g t)) (shifted (U u) (g u)) := by
  classical
  choose g hg using fun t => (h.1 t).exists
  refine ⟨g,?_⟩
  intro t u hne
  exact h.2 (t,g t) (hg t) (u,g u) (hg u) (fun he=>hne (congrArg Prod.fst he))

omit [Fintype G] in
theorem aperfect_of_placements (U : T→Finset G) (g:T→G)
    (h : ∀ t u,t≠u→Disjoint (shifted (U t) (g t)) (shifted (U u) (g u))) :
    ∃ M : Finset (T×G), APerfect U M := by
  classical
  refine ⟨univ.image (fun t=>(t,g t)),?_,?_⟩
  · intro t
    refine ⟨g t,mem_image.mpr ⟨t,mem_univ _,rfl⟩,?_⟩
    intro a ha
    obtain ⟨t',_,he⟩:=mem_image.mp ha
    have ht : t'=t := congrArg Prod.fst he
    subst t'
    exact (congrArg Prod.snd he).symm
  · intro p hp q hq hne
    obtain ⟨t,_,rfl⟩:=mem_image.mp hp
    obtain ⟨u,_,rfl⟩:=mem_image.mp hq
    exact h t u (fun he=>hne (by rw [he]))

#print axioms placements_of_aperfect
#print axioms aperfect_of_placements
end TranslationPacking
