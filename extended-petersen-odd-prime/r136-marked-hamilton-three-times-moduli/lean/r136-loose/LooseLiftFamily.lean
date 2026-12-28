/- SPDX-License-Identifier: MIT -/
import LooseGadgetLift
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Image
namespace LooseLiftFamily
open Finset LooseGadgetLift
variable {R Q:Type*} [DecidableEq R] [DecidableEq Q]
abbrev G (Q:Type*) := Fin 3→Q

def rows (T:G R) : Finset R := univ.image T
def occupied (L:List (G R)) : Finset R := L.toFinset.biUnion rows

def multiplicity (q:Q) : List (G Q)→ℕ
 | []=>0
 | T::L=> (if q∈rows T then 1 else 0)+multiplicity q L

inductive Growth (q0:Q) : Finset Q→List (G Q)→Prop
 | nil : Growth q0 {q0} []
 | cons {P L} (T:G Q) (j:Fin 3) (prev:Growth q0 P L)
     (old:T j∈P) (fresh:∀i:Fin 3,i≠j→T i∉P) (inj:Function.Injective T) :
     Growth q0 (P∪rows T) (T::L)

theorem mem_growth {q:Q} {P:Finset Q} {L:List (G Q)} (h:Growth q P L) :
    ∀T∈L,∀i,T i∈P := by
  induction h with
  | nil => simp
  | cons T j prev old fresh inj ih =>
    intro U hu i
    rcases List.mem_cons.mp hu with rfl|hu
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · exact mem_union_left _ (ih U hu i)

theorem occ_cons (T:G R) (L:List (G R)) : occupied (T::L)=rows T∪occupied L := by
  simp [occupied,List.toFinset_cons,biUnion_insert]

theorem card_fiber_rows (rho:R→Q) (T:G R) (h:Function.Injective (rho∘T)) (q:Q) :
    ((rows T).filter fun x=>rho x=q).card ≤ if q∈rows (rho∘T) then 1 else 0 := by
  by_cases hm:q∈rows (rho∘T)
  · simp only [hm,if_true]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hqx⟩:=mem_filter.mp hx
    obtain ⟨hy,hqy⟩:=mem_filter.mp hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    exact congrArg T (h (hqx.trans hqy.symm))
  · simp only [hm,if_false,Nat.le_zero,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hq⟩:=mem_filter.mp hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact hm (mem_image.mpr ⟨i,mem_univ _,hq⟩)

theorem fiber_bound (rho:R→Q) (L:List (G R))
    (hinj:∀T∈L,Function.Injective (rho∘T)) (q:Q) :
    ((occupied L).filter fun x=>rho x=q).card≤multiplicity q (L.map (fun T=>rho∘T)) := by
  induction L with
  | nil => simp [occupied,multiplicity]
  | cons T L ih =>
    rw [occ_cons,filter_union,List.map_cons,multiplicity]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_fiber_rows rho T (hinj T (by simp)) q)
      (ih (fun U hu=>hinj U (by simp [hu]))))

#print axioms mem_growth
#print axioms fiber_bound
end LooseLiftFamily
