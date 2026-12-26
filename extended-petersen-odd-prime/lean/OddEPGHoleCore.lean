/- SPDX-License-Identifier: MIT -/
import OddEPGCanonicalKey
set_option warningAsError true
namespace OddEPG
open Set EPGHole EPGOrbit

/-- The endpoint in the un-oriented pair indexed by slot and endpoint bit. -/
def sidePos {k : ℕ} (b : Bool) (p : Fin k × Bool) : Fin (2*k) :=
  if b then (if p.2 then nextEvenPos p.1 else oddPos p.1)
  else (if p.2 then oddPos p.1 else evenPos p.1)

theorem left_positions_ne {k : ℕ} (i : Fin k) :
    evenPos i ≠ oddPos i := by
  intro h
  have hh := congrArg Fin.val h
  change 2*i.val=2*i.val+1 at hh
  omega

theorem right_positions_ne {k : ℕ} (i : Fin k) :
    oddPos i ≠ nextEvenPos i := by
  intro h
  have hh := congrArg Fin.val h
  change 2*i.val+1=(if i.val+1=k then 0 else 2*i.val+2) at hh
  split at hh <;> omega

theorem sidePos_injective {k : ℕ} (b : Bool) : Function.Injective (@sidePos k b) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ h
  cases b
  · have h₁ : evenPos i=sidePos false (i,t) ∨ oddPos i=sidePos false (i,t) := by
      cases t <;> simp [sidePos]
    have h₂ : evenPos j=sidePos false (i,t) ∨ oddPos j=sidePos false (i,t) := by
      rw [h]
      cases s <;> simp [sidePos]
    have hi := (left_cover _ _).mp h₁
    have hj := (left_cover _ _).mp h₂
    have he : i=j := hi.trans hj.symm
    rw [←he] at h ⊢
    cases t <;> cases s
    · rfl
    · exact False.elim (left_positions_ne i h)
    · exact False.elim (left_positions_ne i h.symm)
    · rfl
  · have h₁ : oddPos i=sidePos true (i,t) ∨ nextEvenPos i=sidePos true (i,t) := by
      cases t <;> simp [sidePos]
    have h₂ : oddPos j=sidePos true (i,t) ∨ nextEvenPos j=sidePos true (i,t) := by
      rw [h]
      cases s <;> simp [sidePos]
    have hi := (right_cover _ _).mp h₁
    have hj := (right_cover _ _).mp h₂
    have he : i=j := hi.trans hj.symm
    rw [←he] at h ⊢
    cases t <;> cases s
    · rfl
    · exact False.elim (right_positions_ne i h)
    · exact False.elim (right_positions_ne i h.symm)
    · rfl

theorem sidePos_surjective {k : ℕ} (b : Bool) : Function.Surjective (@sidePos k b) := by
  intro p
  cases b
  · rcases (left_cover p (leftIndex p)).mpr rfl with h|h
    · exact ⟨(leftIndex p,false),h⟩
    · exact ⟨(leftIndex p,true),h⟩
  · rcases (right_cover p (rightIndex p)).mpr rfl with h|h
    · exact ⟨(rightIndex p,false),h⟩
    · exact ⟨(rightIndex p,true),h⟩

/-- Flip the endpoint bit for precisely those edges whose orientation is reversed. -/
def swapBit {k : ℕ} (flip : Fin k → Bool) (p : Fin k × Bool) : Fin k × Bool :=
  (p.1, if flip p.1 then !p.2 else p.2)

theorem swapBit_involutive {k : ℕ} (flip : Fin k → Bool) :
    Function.Involutive (swapBit flip) := by
  rintro ⟨i,t⟩
  unfold swapBit
  cases flip i <;> cases t <;> rfl

theorem swapBit_bijective {k : ℕ} (flip : Fin k → Bool) :
    Function.Bijective (swapBit flip) :=
  ⟨(swapBit_involutive flip).injective,(swapBit_involutive flip).surjective⟩

def flipForSlot (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (i : Fin k) : Bool :=
  decide ((pairForSide f b i).2-(pairForSide f b i).1 ≠ slotDiff k order sw b i)

def orientedSidePos (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) : Fin k × Bool → Fin (2*k) :=
  sidePos b ∘ swapBit (flipForSlot k order sw f b)

theorem orientedSidePos_bijective (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) :
    Function.Bijective (orientedSidePos k order sw f b) :=
  (show Function.Bijective (sidePos b) from ⟨sidePos_injective b,sidePos_surjective b⟩).comp
    (swapBit_bijective _)

def keyHoleMap (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (p : Fin k × Bool) :
    { v : ZMod (4*k+1) // v∈range f } :=
  ⟨f (orientedSidePos k order sw f b p),⟨orientedSidePos k order sw f b p,rfl⟩⟩

theorem keyHoleMap_bijective (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    Function.Bijective (keyHoleMap k order sw f b) := by
  have h := orientedSidePos_bijective k order sw f b
  constructor
  · intro p q he
    apply h.injective
    apply hf
    exact congrArg Subtype.val he
  · rintro ⟨v,hv⟩
    obtain ⟨p,hp⟩ := hv
    obtain ⟨q,hq⟩ := h.surjective p
    exact ⟨q,Subtype.ext (by change f (orientedSidePos k order sw f b q)=v; rw [hq,hp])⟩

noncomputable def holeEquiv (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    Fin k × Bool ≃ { v : ZMod (4*k+1) // v∈range f } :=
  Equiv.ofBijective (keyHoleMap k order sw f b) (keyHoleMap_bijective k order sw f hf b)


#print axioms sidePos_injective
#print axioms sidePos_surjective
#print axioms orientedSidePos_bijective
#print axioms keyHoleMap_bijective
end OddEPG
