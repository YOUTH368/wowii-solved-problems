/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
namespace LooseGadgetLift
open Finset
variable {R Q:Type*} [DecidableEq R] [DecidableEq Q] [AddGroup R] [AddGroup Q]

def path (a b:R) (i:Fin 3):R := if i=0 then a else if i=1 then a+b else a+b+b

omit [DecidableEq R] [DecidableEq Q] in
theorem path_map (rho:R→+Q) (a b:R) (i:Fin 3) :
    rho (path a b i)=path (rho a) (rho b) i := by
  fin_cases i <;> simp [path]

omit [DecidableEq R] in
theorem path_origin_injective (b:R) (i:Fin 3) : Function.Injective (fun a=>path a b i) := by
  intro a c h
  fin_cases i <;> simp [path] at h ⊢
  all_goals exact h

/-- One shared residue can forbid at most two row lifts; the other two
residues are untouched. This is the local lifting step for a loose tree. -/
theorem lift_one (rho:R→+Q) (b:R) (a:Q)
    (F W:Finset R) (P:Finset Q) (j:Fin 3)
    (hF:∀x∈F,rho x=a) (hcard:3≤F.card)
    (hW:∀x∈W,rho x∈P)
    (hfresh:∀i:Fin 3,i≠j→path a (rho b) i∉P)
    (hsmall:(W.filter fun x=>rho x=path a (rho b) j).card≤2) :
    ∃x∈F,∀i:Fin 3,path x b i∉W := by
  classical
  let bad := F.filter fun x=>path x b j∈W
  have hsub : bad.image (fun x=>path x b j) ⊆ W.filter (fun x=>rho x=path a (rho b) j) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    obtain ⟨hxF,hxW⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨hxW,by rw [path_map,hF x hxF]⟩
  have hb : bad.card≤2 := by
    have he : (bad.image (fun x=>path x b j)).card=bad.card :=
      card_image_of_injective _ (path_origin_injective b j)
    have h := card_le_card hsub
    omega
  have hn : ¬ F⊆bad := by intro h; have := card_le_card h; omega
  obtain ⟨x,hx,hxb⟩ := not_subset.mp hn
  refine ⟨x,hx,?_⟩
  intro i hi
  by_cases he:i=j
  · subst i; exact hxb (mem_filter.mpr ⟨hx,hi⟩)
  · exact hfresh i he (by rw [←hF x hx,←path_map]; exact hW _ hi)

#print axioms path_map
#print axioms path_origin_injective
#print axioms lift_one
end LooseGadgetLift
