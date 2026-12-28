/- SPDX-License-Identifier: MIT -/
import FourDirectionCycle

namespace FourDirectionBlock
open Finset EPGOrbit SignedCycleKey FourDirectionCycle
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- The four labels alternate between the two colors. Any signed
representatives satisfying closure work, irrespective of the chosen order. -/
def cycleVertex {k : ℕ} (δ : Bool→Fin 2→V k) : Fin 4→V k :=
  walk (δ false 0) (δ true 0) (δ false 1)

def Closed4 {k : ℕ} (δ : Bool→Fin 2→V k) : Prop :=
  δ false 0+δ true 0+δ false 1+δ true 1=0

theorem cycle_vertex_inj {k : ℕ} (d δ : Bool→Fin 2→V k)
    (hi : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2))
    (hm : ∀ b i,d b i∈positiveLengths (4*k+1))
    (hf : ∀ b i,SameFold (δ b i) (d b i)) (hc : Closed4 δ) :
    Function.Injective (cycleVertex δ) := by
  have hn (b i) : δ b i≠0 := by
    intro he
    have h : SameFold (0:V k) (d b i) := he ▸ hf b i
    have hz : d b i=0 := by
      rcases h with h|h
      · exact h.symm
      · exact neg_eq_zero.mp h.symm
    exact positiveLengths_noOpposite _ (hm b i) (by simpa only [hz,neg_zero] using hm b i)
  have hno (p q : Bool×Fin 2) (hneq : p≠q) :
      δ p.1 p.2+δ q.1 q.2≠0 := by
    intro he
    have h : SameFold (δ p.1 p.2) (δ q.1 q.2) := Or.inr (by
      calc δ p.1 p.2 = (δ p.1 p.2+δ q.1 q.2)-δ q.1 q.2 := by abel
           _= -δ q.1 q.2 := by rw [he,zero_sub])
    exact hneq (hi (positive_fold_unique (hm p.1 p.2) (hm q.1 q.2)
      (fold_trans (fold_symm (hf p.1 p.2)) (fold_trans h (hf q.1 q.2)))))
  exact walk_injective _ _ _ _ hc (hn false 0) (hn true 0) (hn false 1) (hn true 1)
    (hno (false,0) (true,0) (by decide)) (hno (true,0) (false,1) (by decide))

theorem cycle_vertex_step {k : ℕ} (δ : Bool→Fin 2→V k) (hc : Closed4 δ)
    (b : Bool) (i : Fin 2) :
    cycleVertex δ (start b i+1)-cycleVertex δ (start b i)=δ b i := by
  change walk _ _ _ (start b i+1)-walk _ _ _ (start b i)=δ b i
  rw [walk_step _ _ _ _ hc]
  cases b <;> fin_cases i <;> rfl

def block4 {k : ℕ} (δ : Bool→Fin 2→V k) (t : V k) (b : Bool) : Fin 2×Bool→V k :=
  match4 (translate4 (cycleVertex δ) t) b

theorem block4_inj {k : ℕ} (d δ : Bool→Fin 2→V k)
    (hi : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2))
    (hm : ∀ b i,d b i∈positiveLengths (4*k+1))
    (hf : ∀ b i,SameFold (δ b i) (d b i)) (hc : Closed4 δ)
    (t : V k) (b : Bool) : Function.Injective (block4 δ t b) :=
  match4_inj _ (translate4_injective _ (cycle_vertex_inj d δ hi hm hf hc) t) b

theorem block4_support {k : ℕ} (δ : Bool→Fin 2→V k) (t : V k) :
    Set.range (block4 δ t false)=Set.range (block4 δ t true) := by
  unfold block4
  rw [range_match4,range_match4]

theorem block4_edge {k : ℕ} (d δ : Bool→Fin 2→V k)
    (hf : ∀ b i,SameFold (δ b i) (d b i)) (hc : Closed4 δ)
    (t : V k) (b : Bool) (i : Fin 2) :
    s(block4 δ t b (i,false),block4 δ t b (i,true))∈edgeOrbit (d b i) := by
  let f := translate4 (cycleVertex δ) t
  have hstep : f (start b i+1)-f (start b i)=δ b i := by
    unfold f
    rw [translate4_step,cycle_vertex_step δ hc]
  change s(f (start b i+0),f (start b i+1))∈edgeOrbit (d b i)
  rw [add_zero,edgeOrbit_mem_iff]
  rcases hf b i with he|he
  · exact Or.inl (hstep.trans he)
  · right
    calc f (start b i)-f (start b i+1)= -(f (start b i+1)-f (start b i)) := by abel
         _=d b i := by rw [hstep,he,neg_neg]

#print axioms cycle_vertex_inj
#print axioms cycle_vertex_step
#print axioms block4_inj
#print axioms block4_support
#print axioms block4_edge
end FourDirectionBlock
