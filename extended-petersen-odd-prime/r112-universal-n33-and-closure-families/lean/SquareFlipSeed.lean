/- SPDX-License-Identifier: MIT -/
import SquareFlipGraph

namespace SquareFlipSeed
open Finset EPGOrbit EPGGraph EPGHole EPGGeneral OddEPG
open CompositeAbstractKeyedEPG SquareFlipKey SquareFlipGraph
abbrev V (k : ℕ) := ZMod (4*k+1)
abbrev I (k : ℕ) := Fin (2*k)

noncomputable def rawLength (k : ℕ) (d : Bool→Fin k→V k) (p : I k) : V k :=
  let i := (Equiv.ofBijective (@edgePos k) ⟨edgePos_injective k,edgePos_surjective k⟩).symm p
  d i.1 i.2

@[simp] theorem rawLength_pos (k : ℕ) (d : Bool→Fin k→V k) (b : Bool) (i : Fin k) :
    rawLength k d (edgePos (b,i))=d b i := by
  let e : Bool×Fin k≃I k := Equiv.ofBijective (@edgePos k)
    ⟨edgePos_injective k,edgePos_surjective k⟩
  change d (e.symm (e (b,i))).1 (e.symm (e (b,i))).2=d b i
  rw [e.symm_apply_apply]

variable {k : ℕ} [NeZero (2*k)]

theorem rainbow_from_slots (d : Bool→Fin k→V k) (f : I k→V k)
    (hf : Function.Injective f)
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    Rainbow f (rawLength k d) := by
  refine ⟨hf,?_,?_,?_,?_⟩
  · exact hi.comp (Equiv.ofBijective (@edgePos k) ⟨edgePos_injective k,edgePos_surjective k⟩).symm.injective
  · intro p
    obtain ⟨⟨b,i⟩,rfl⟩:=edgePos_surjective k p
    rw [rawLength_pos]
    exact hmem b i
  · intro x hx
    obtain ⟨b,i,hi⟩:=honto x hx
    exact ⟨edgePos (b,i),by rw [rawLength_pos,hi]⟩
  · intro p
    obtain ⟨⟨b,i⟩,rfl⟩:=edgePos_surjective k p
    rw [rawLength_pos]
    cases b
    · change s(f (evenPos i),f (evenPos i+1))∈edgeOrbit (d false i)
      rw [even_succ]
      exact hkey false i
    · change s(f (oddPos i),f (oddPos i+1))∈edgeOrbit (d true i)
      rw [odd_succ]
      exact hkey true i

omit [NeZero (2*k)] in
theorem partitionLeft_raw (d : Bool→Fin k→V k) :
    partitionLeft (rawLength k d)=slotLengthSet (d false) := by
  unfold partitionLeft
  congr 1
  funext i
  exact rawLength_pos k d false i

/-- The left partition update when a selected vertex belongs to the even
position class and its predecessor belongs to the odd class. -/
theorem flip_left_exchange (l : I k→V k) (hl : Function.Injective l) (j : I k)
    (hj : ∃ i : Fin k,evenPos i=j)
    (hp : ∀ i : Fin k,evenPos i≠j-1) :
    partitionLeft (flipLengths l j)=insert (l (j-1)) (partitionLeft l\{l j}) := by
  classical
  ext a
  unfold partitionLeft slotLengthSet slotDiffs
  simp only [mem_image,mem_univ,true_and,mem_insert,mem_sdiff,mem_singleton]
  constructor
  · rintro ⟨i,he⟩
    change l (Equiv.swap (j-1) j (evenPos i))=a at he
    by_cases h : evenPos i=j
    · rw [h,Equiv.swap_apply_right] at he
      exact Or.inl he.symm
    · rw [Equiv.swap_apply_of_ne_of_ne (hp i) h] at he
      exact Or.inr ⟨⟨i,he⟩,fun hh=>h (hl (he.trans hh))⟩
  · rintro (ha|⟨⟨i,hi⟩,hn⟩)
    · obtain ⟨i,hi⟩:=hj
      refine ⟨i,?_⟩
      change l (Equiv.swap (j-1) j (evenPos i))=a
      rw [hi,Equiv.swap_apply_right,ha]
    · refine ⟨i,?_⟩
      change l (Equiv.swap (j-1) j (evenPos i))=a
      rw [Equiv.swap_apply_of_ne_of_ne (hp i) (fun he=>hn (hi.symm.trans (congrArg l he)))]
      exact hi

#print axioms rawLength_pos
#print axioms rainbow_from_slots
#print axioms partitionLeft_raw
#print axioms flip_left_exchange
end SquareFlipSeed
