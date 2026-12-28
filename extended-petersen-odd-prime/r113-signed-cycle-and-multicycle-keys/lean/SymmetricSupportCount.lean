/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace SymmetricSupportCount
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : Type*} [DecidableEq V]

def endpointCount (P : V → Prop) [DecidablePred P] (m : I × Bool → V) : ℕ :=
  ((univ : Finset (I × Bool)).filter (fun x => P (m x))).card

def sideSet (P : V → Prop) [DecidablePred P] (m : I × Bool → V) (b : Bool) : Finset I :=
  univ.filter (fun i=>P (m (i,b)))

omit [DecidableEq V] in
theorem endpoint_count (P : V → Prop) [DecidablePred P] (m : I × Bool → V) :
    endpointCount P m=(sideSet P m false).card+(sideSet P m true).card := by
  have he : ((univ : Finset (I×Bool)).filter (fun x=>P (m x)))=
      ((sideSet P m false) ×ˢ {false}) ∪ ((sideSet P m true) ×ˢ {true}) := by
    ext ⟨i,b⟩
    cases b <;> simp [sideSet]
  have hd : Disjoint ((sideSet P m false) ×ˢ {false}) ((sideSet P m true) ×ˢ {true}) := by
    apply disjoint_left.mpr
    rintro ⟨i,b⟩ hx hy
    simp only [mem_product,mem_singleton] at hx hy
    exact Bool.false_ne_true (hx.2.symm.trans hy.2)
  rw [endpointCount,he,card_union_of_disjoint hd,card_product,card_product]
  simp

omit [DecidableEq I] in
theorem equal_support_count (P : V → Prop) [DecidablePred P] (m n : I×Bool → V)
    (hm : Function.Injective m) (hn : Function.Injective n)
    (hr : Set.range m=Set.range n) : endpointCount P m=endpointCount P n := by
  have he : (((univ : Finset (I×Bool)).filter (fun x=>P (m x))).image m)=
      (((univ : Finset (I×Bool)).filter (fun x=>P (n x))).image n) := by
    ext v
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh : m x∈Set.range n := hr ▸ ⟨x,rfl⟩
      obtain ⟨y,hy⟩:=hh
      exact ⟨y,hy.symm ▸ hx,hy⟩
    · rintro ⟨x,hx,rfl⟩
      have hh : n x∈Set.range m := hr.symm ▸ ⟨x,rfl⟩
      obtain ⟨y,hy⟩:=hh
      exact ⟨y,hy.symm ▸ hx,hy⟩
  have hec := congrArg Finset.card he
  rw [card_image_of_injective _ hm,card_image_of_injective _ hn] at hec
  exact hec

omit [DecidableEq V] in
/-- A matching covering z vertices of a distinguished subset uses at least
z-|I| edges entirely in that subset, whenever z>|I|. -/
theorem endpoint_count_le (P : V → Prop) [DecidablePred P] (m : I×Bool → V) :
    endpointCount P m≤Fintype.card I+((sideSet P m false)∩(sideSet P m true)).card := by
  rw [endpoint_count]
  have he := card_union_add_card_inter (sideSet P m false) (sideSet P m true)
  have hu : ((sideSet P m false)∪(sideSet P m true)).card≤Fintype.card I := by
    rw [←Finset.card_univ]
    exact card_le_card (subset_univ _)
  omega

/-- For a centered red matching, red edges hit the distinguished subset in
both endpoints or neither. Any blue matching on the same support obeys
2r≤k+t if all its internally covered pairs are counted by T. -/
theorem centered_quota (P : V → Prop) [DecidablePred P] (red blue : I×Bool→V)
    (hr : Function.Injective red) (hb : Function.Injective blue)
    (he : Set.range red=Set.range blue)
    (hc : ∀ i,P (red (i,false))↔P (red (i,true)))
    (T : Finset I) (ht : ∀ i,P (blue (i,false)) → P (blue (i,true)) → i∈T) :
    2*(sideSet P red false).card≤Fintype.card I+T.card := by
  have hS : sideSet P red false=sideSet P red true := by
    ext i
    simpa only [sideSet,mem_filter,mem_univ,true_and] using hc i
  have hC := equal_support_count P red blue hr hb he
  rw [endpoint_count,←hS] at hC
  have hB := endpoint_count_le P blue
  have hT : ((sideSet P blue false)∩(sideSet P blue true)).card≤T.card := by
    apply card_le_card
    intro i hi
    obtain ⟨h₀,h₁⟩:=mem_inter.mp hi
    exact ht i (mem_filter.mp h₀).2 (mem_filter.mp h₁).2
  omega

#print axioms endpoint_count
#print axioms equal_support_count
#print axioms endpoint_count_le
#print axioms centered_quota
end SymmetricSupportCount
