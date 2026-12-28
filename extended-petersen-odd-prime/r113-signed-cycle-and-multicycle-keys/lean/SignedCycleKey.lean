/- SPDX-License-Identifier: MIT -/
import CyclicLengthCover

namespace SignedCycleKey
open Finset EPGOrbit
abbrev V (k : ℕ) := ZMod (4*k+1)

variable {G : Type*} [AddCommGroup G]
def SameFold (x y : G) : Prop := x=y ∨ x= -y

theorem fold_symm {x y : G} (h : SameFold x y) : SameFold y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,neg_neg])

theorem fold_trans {x y z : G} (h : SameFold x y) (h' : SameFold y z) : SameFold x z := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (by rw [h,h'])
  · exact Or.inl (by rw [h,h',neg_neg])

theorem fold_double {x y : G} (h : SameFold x y) : SameFold (x+x) (y+y) := by
  rcases h with h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h,neg_add])

theorem positive_fold_unique {k : ℕ} {x y : V k} (hx : x∈positiveLengths (4*k+1))
    (hy : y∈positiveLengths (4*k+1)) (h : SameFold x y) : x=y := by
  rcases h with h|h
  · exact h
  · exact False.elim (positiveLengths_noOpposite y hy (h ▸ hx))

def signedEndpoint {k : ℕ} (a : Fin k→V k) (p : Fin k×Bool) : V k :=
  if p.2 then -a p.1 else a p.1

/-- Folded doubled labels in distinct reduced classes force all 2k
signed endpoints to be distinct. -/
theorem signedEndpoint_injective {k : ℕ} (a d : Fin k→V k)
    (hd : Function.Injective d) (hm : ∀ i,d i∈positiveLengths (4*k+1))
    (ha : ∀ i, SameFold (a i+a i) (d i)) :
    Function.Injective (signedEndpoint a) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hfold : SameFold (a i) (a j) := by
    cases b <;> cases c <;> simp [signedEndpoint] at he
    · exact Or.inl he
    · exact Or.inr he
    · exact Or.inr (by rw [←he,neg_neg])
    · exact Or.inl he
  have hij : i=j := hd (positive_fold_unique (hm i) (hm j)
    (fold_trans (fold_symm (ha i)) (fold_trans (fold_double hfold) (ha j))))
  subst j
  have hne : a i≠ -a i := by
    intro h
    have hz : a i+a i=0 := (congrArg (fun z=>z+a i) h).trans (neg_add_cancel _)
    have hz' : d i=0 := by
      rcases ha i with h'|h'
      · exact h'.symm.trans hz
      · have h0 := congrArg Neg.neg (h'.symm.trans hz)
        simpa using h0
    exact positiveLengths_noOpposite (d i) (hm i) (by simpa only [hz',neg_zero] using hm i)
  have hbc : b=c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (hne (by simpa [signedEndpoint] using he))
    · exact False.elim (hne (by simpa [signedEndpoint] using he.symm))
    · rfl
  subst c
  rfl

def shiftPair {k : ℕ} (p : Fin k≃Fin k) : Fin k×Bool≃Fin k×Bool where
  toFun x := (if x.2 then p x.1 else x.1,x.2)
  invFun x := (if x.2 then p.symm x.1 else x.1,x.2)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp

def cycleMatch {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k) (b : Bool) :
    Fin k×Bool→V k :=
  if b then signedEndpoint a ∘ shiftPair p else signedEndpoint a

theorem matching_injective {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k)
    (ha : Function.Injective (signedEndpoint a)) (b : Bool) :
    Function.Injective (cycleMatch a p b) := by
  cases b
  · exact ha
  · exact ha.comp (shiftPair p).injective

theorem matching_range {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k) :
    Set.range (cycleMatch a p false)=Set.range (cycleMatch a p true) := by
  change Set.range (signedEndpoint a)=Set.range (signedEndpoint a ∘ shiftPair p)
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(shiftPair p).symm i,by simp⟩
  · rintro ⟨i,rfl⟩
    exact ⟨shiftPair p i,rfl⟩

theorem signed_edges {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k) (d : Bool→Fin k→V k)
    (hl : ∀ i,SameFold (a i+a i) (d false i))
    (hr : ∀ i,SameFold (a i+a (p i)) (d true i)) :
    ∀ b i,s(cycleMatch a p b (i,false),cycleMatch a p b (i,true))∈edgeOrbit (d b i) := by
  intro b i
  cases b
  · change s(a i,-a i)∈edgeOrbit (d false i)
    rw [edgeOrbit_mem_iff]
    rcases hl i with h|h
    · right
      calc a i- -a i=a i+a i := by abel
           _=d false i := h
    · left
      calc -a i-a i= -(a i+a i) := by abel
           _=d false i := by rw [h,neg_neg]
  · change s(a i,-a (p i))∈edgeOrbit (d true i)
    rw [edgeOrbit_mem_iff]
    rcases hr i with h|h
    · right
      calc a i- -a (p i)=a i+a (p i) := by abel
           _=d true i := h
    · left
      calc -a (p i)-a i= -(a i+a (p i)) := by abel
           _=d true i := by rw [h,neg_neg]

/-- A signed-cycle certificate cannot contain singleton or two-slot cycles:
they would repeat a reduced length across layers or within the right layer. -/
theorem no_short_cycles {k : ℕ} (a : Fin k→V k) (p : Fin k≃Fin k)
    (d : Bool→Fin k→V k) (hi : Function.Injective (fun x : Bool×Fin k=>d x.1 x.2))
    (hm : ∀ b i,d b i∈positiveLengths (4*k+1))
    (hl : ∀ i,SameFold (a i+a i) (d false i))
    (hr : ∀ i,SameFold (a i+a (p i)) (d true i)) :
    (∀ i,p i≠i) ∧ (∀ i,p (p i)≠i) := by
  have hfix (i : Fin k) : p i≠i := by
    intro h
    have h' := hr i
    rw [h] at h'
    have he := positive_fold_unique (hm false i) (hm true i) (fold_trans (fold_symm (hl i)) h')
    exact Bool.false_ne_true (congrArg Prod.fst (hi (a₁:=(false,i)) (a₂:=(true,i)) he))
  refine ⟨hfix,?_⟩
  intro i h
  have h' := hr (p i)
  rw [h] at h'
  have h'' : SameFold (a i+a (p i)) (d true (p i)) := by
    simpa only [add_comm (a (p i)) (a i)] using h'
  have he := positive_fold_unique (hm true i) (hm true (p i)) (fold_trans (fold_symm (hr i)) h'')
  exact hfix i (congrArg Prod.snd (hi (a₁:=(true,i)) (a₂:=(true,p i)) he)).symm

#print axioms fold_symm
#print axioms fold_trans
#print axioms fold_double
#print axioms positive_fold_unique
#print axioms signedEndpoint_injective
#print axioms matching_injective
#print axioms matching_range
#print axioms signed_edges
#print axioms no_short_cycles
end SignedCycleKey
