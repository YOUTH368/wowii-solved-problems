/- SPDX-License-Identifier: MIT -/
import SemiprimeKeyedGraph
import Mathlib.Algebra.Group.Fin.Basic

namespace SquareFlipKey
open Finset EPGOrbit EPGGraph EPGHole EPGGeneral OddEPG
abbrev V (k : ℕ) := ZMod (4*k+1)
abbrev I (k : ℕ) := Fin (2*k)
variable {k : ℕ} [NeZero (2*k)]

/-- A literal cyclic order of 2k distinct labels and every reduced
difference used exactly once. No signed-sum surrogate. -/
def Rainbow (f l : I k→V k) : Prop :=
  Function.Injective f ∧ Function.Injective l ∧
  (∀ i,l i∈positiveLengths (4*k+1)) ∧
  (∀ d∈positiveLengths (4*k+1),∃ i,l i=d) ∧
  ∀ i,s(f i,f (i+1))∈edgeOrbit (l i)

def newMiddle (f : I k→V k) (j : I k) : V k := f (j-1)+f (j+1)-f j
def flipVertex (f : I k→V k) (j : I k) (i : I k) : V k :=
  if i=j then newMiddle f j else f i
def flipLengths (l : I k→V k) (j : I k) : I k→V k := l ∘ Equiv.swap (j-1) j
def step (f : I k→V k) (i : I k) : V k := f (i+1)-f i

theorem pos_size : 1<2*k := by have := NeZero.pos (2*k);omega

theorem pos_one_ne_zero : (1:I k)≠0 := by
  intro he
  have hv := congrArg Fin.val he
  rw [Fin.val_one',Nat.mod_eq_of_lt (pos_size (k:=k)),Fin.val_zero] at hv
  omega

theorem pred_ne (j : I k) : j-1≠j := by
  intro he
  have hh : j=j+1 := sub_eq_iff_eq_add.mp he
  have hh' : j+0=j+1 := by rw [add_zero]; exact hh
  exact pos_one_ne_zero (add_left_cancel hh').symm

theorem succ_ne (j : I k) : j+1≠j := by
  intro he
  have hh : j+1=j+0 := by rw [add_zero]; exact he
  exact pos_one_ne_zero (add_left_cancel hh)

theorem flip_preserves_distinct (f : I k→V k) (j : I k) (hf : Function.Injective f)
    (hfree : ∀ i,newMiddle f j≠f i) : Function.Injective (flipVertex f j) := by
  intro p q h
  by_cases hp : p=j <;> by_cases hq : q=j
  · exact hp.trans hq.symm
  · exact False.elim (hfree q (by simpa [flipVertex,hp,hq] using h))
  · exact False.elim (hfree p (by simpa [flipVertex,hp,hq] using h.symm))
  · exact hf (by simpa [flipVertex,hp,hq] using h)

/-- Exactly exchange the two signed steps at the incident edges. The entire
signed-step multiset is invariant under this local move. -/
theorem flip_step (f : I k→V k) (j i : I k) :
    step (flipVertex f j) i=step f (Equiv.swap (j-1) j i) := by
  by_cases hi : i=j-1
  · subst i
    rw [Equiv.swap_apply_left]
    have h : j-1+1=j := by abel
    change flipVertex f j (j-1+1)-flipVertex f j (j-1)=f (j+1)-f j
    rw [h,flipVertex,if_pos rfl,flipVertex,if_neg (pred_ne j),newMiddle]
    ring
  · by_cases hj : i=j
    · subst i
      rw [Equiv.swap_apply_right]
      have h : j-1+1=j := by abel
      change flipVertex f j (j+1)-flipVertex f j j=f (j-1+1)-f (j-1)
      rw [h,flipVertex,if_neg (succ_ne j),flipVertex,if_pos rfl,newMiddle]
      ring
    · have hn : i+1≠j := by
        intro he
        apply hi
        exact eq_sub_of_add_eq he
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      simp only [step,flipVertex,if_neg hj,if_neg hn]

theorem flip_rainbow (f l : I k→V k) (j : I k) (h : Rainbow f l)
    (hfree : ∀ i,newMiddle f j≠f i) :
    Rainbow (flipVertex f j) (flipLengths l j) := by
  obtain ⟨hf,hl,hm,ho,hkey⟩:=h
  refine ⟨flip_preserves_distinct f j hf hfree,hl.comp (Equiv.swap (j-1) j).injective,
      fun i=>hm _,?_,?_⟩
  · intro d hd
    obtain ⟨i,hi⟩:=ho d hd
    obtain ⟨p,hp⟩:=(Equiv.swap (j-1) j).surjective i
    exact ⟨p,by rw [flipLengths,Function.comp_apply,hp,hi]⟩
  · intro i
    have h := hkey (Equiv.swap (j-1) j i)
    rw [edgeOrbit_mem_iff] at h ⊢
    have he := flip_step f j i
    change flipVertex f j (i+1)-flipVertex f j i=
      f (Equiv.swap (j-1) j i+1)-f (Equiv.swap (j-1) j i) at he
    simp only [flipLengths,Function.comp_apply]
    rw [he,show flipVertex f j i-flipVertex f j (i+1)=-(flipVertex f j (i+1)-flipVertex f j i) by abel,
      he,neg_sub]
    exact h

/-- A local reflection is reversible whenever performed: the old vertex
is unused in the new cyclic order and a second reflection restores it. -/
theorem flip_involutive (f : I k→V k) (j : I k) : flipVertex (flipVertex f j) j=f := by
  funext i
  by_cases h : i=j
  · subst i
    rw [flipVertex,if_pos rfl,newMiddle,flipVertex,if_neg (pred_ne j),flipVertex,if_neg (succ_ne j),flipVertex,if_pos rfl,newMiddle]
    ring
  · simp [flipVertex,h]

theorem flip_old_unused (f : I k→V k) (j : I k) (hf : Function.Injective f)
    (hfree : ∀ i,newMiddle f j≠f i) : ∀ i,f j≠flipVertex f j i := by
  intro i
  by_cases h : i=j
  · subst i
    rw [flipVertex,if_pos rfl]
    exact (hfree j).symm
  · simp only [flipVertex,if_neg h]
    exact fun he=>h (hf he).symm

#print axioms flip_preserves_distinct
#print axioms flip_step
#print axioms flip_rainbow
#print axioms flip_involutive
#print axioms flip_old_unused
end SquareFlipKey
