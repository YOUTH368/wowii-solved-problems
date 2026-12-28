/- SPDX-License-Identifier: MIT -/
import ReserveExistence

namespace ReserveCompletion
open Finset ReserveRepair ReserveExistence

variable {G T : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq T]

/-- Finish an almost-perfect main placement, using an independently
constructed reserve that supplies at least c0*n admissible translations
per tag. The old translations are preserved literally. -/
theorem complete_with_reserve (A B : Finset T) (hAB : Disjoint A B)
    (Q : T→Finset G) (f : T→G) (R : Finset G)
    (hMain : ∀ i∈A,Disjoint R (shifted (f i) (Q i)))
    (hf : ∀ i∈A,∀ j∈A,i≠j→Disjoint (shifted (f i) (Q i)) (shifted (f j) (Q j)))
    (hq : ∀ i∈B,(Q i).card≤8)
    (hCount : ∀ i∈B,c0*Fintype.card G≤((univ.filter (fun a=>shifted a (Q i)⊆R)).card:ℝ))
    (hLeft : 64*(B.card:ℝ)<c0*Fintype.card G) :
    ∃ g : T→G, (∀ i∈A,g i=f i) ∧ (∀ i∈B,shifted (g i) (Q i)⊆R) ∧
      ∀ i∈A∪B,∀ j∈A∪B,i≠j→Disjoint (shifted (g i) (Q i)) (shifted (g j) (Q j)) := by
  let C : T→Finset G := fun i=>univ.filter (fun a=>shifted a (Q i)⊆R)
  have hC (i : T) (hi : i∈B) : 64*(B.card-1)<(C i).card := by
    have hcount:=hCount i hi
    have hnat : (64*(B.card-1):ℕ)≤64*B.card := by omega
    have hcast : ((64*(B.card-1):ℕ):ℝ)≤64*(B.card:ℝ) := by exact_mod_cast hnat
    exact_mod_cast hcast.trans_lt (hLeft.trans_le hcount)
  have hr (i : T) (_hi : i∈B) (t : G) (ht : t∈C i) : shifted t (Q i)⊆R :=
    (mem_filter.mp ht).2
  obtain ⟨g,hg,hgR,hd⟩:=reserve_finish A B hAB Q f C R hMain hf hq hC hr
  exact ⟨g,hg,fun i hi=>hr i hi (g i) (hgR i hi),hd⟩

#print axioms complete_with_reserve
end ReserveCompletion
