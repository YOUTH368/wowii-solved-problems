/- SPDX-License-Identifier: MIT -/
import OddDefaultFlip

namespace OddDefaultNonTransversal
open Finset EPGOrbit EPGGraph EPGHole EPGGeneral OddEPG
open CompositeAbstractKeyedEPG SquareFlipKey SquareFlipGraph SquareFlipSeed OddDefaultFresh OddDefaultFlip
abbrev V (k : ℕ) := ZMod (4*k+1)
abbrev I (k : ℕ) := Fin (2*k)

variable {k : ℕ} [NeZero (2*k)]

/-- A first-vertex flip of any unswitched consecutive-pair seed on a
permuted list of at least two pairs puts both members of the last pair
in the left layer. This is genuinely outside the entire adjacent-pair
transversal family. -/
theorem flip_has_full_adjacent_pair (hk : 2≤k) (order : ℤ→ℤ)
    (ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ))) :
    ∃ a : ℤ, a∈Set.Icc 1 (k:ℤ) ∧
      ((2*a-1:ℤ):V k)∈partitionLeft (flipLengths (rawLength k (slotDiff k order noSwitch)) 0) ∧
      ((2*a:ℤ):V k)∈partitionLeft (flipLengths (rawLength k (slotDiff k order noSwitch)) 0) := by
  classical
  let i : Fin k := ⟨k-1,by omega⟩
  let j : Fin k := ⟨0,by omega⟩
  let l := rawLength k (slotDiff k order noSwitch)
  have hi : edgePos (true,i)=(0:I k)-1 := by
    apply Fin.ext
    rw [zero_pred_val]
    change 2*(k-1)+1=2*k-1
    omega
  have hj : edgePos (false,j)=(0:I k) := rfl
  have hinj : Function.Injective l :=
    (slotDiff_inj noSwitch ord).comp
      (Equiv.ofBijective (@edgePos k) ⟨edgePos_injective k,edgePos_surjective k⟩).symm.injective
  have hp : ∀ t : Fin k,evenPos t≠(0:I k)-1 := by
    intro t h
    have he := congrArg Fin.val h
    rw [zero_pred_val] at he
    change 2*t.val=2*k-1 at he
    omega
  have hchange := flip_left_exchange l hinj 0 ⟨j,hj⟩ hp
  have hlast : l ((0:I k)-1)=slotDiff k order noSwitch true i := by
    rw [←hi]
    exact rawLength_pos k _ true i
  have hfirst : l 0=slotDiff k order noSwitch false j := by
    rw [←hj]
    exact rawLength_pos k _ false j
  have hmem : slotDiff k order noSwitch false i∈partitionLeft l := by
    rw [show l=rawLength k (slotDiff k order noSwitch) by rfl,partitionLeft_raw]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hne : slotDiff k order noSwitch false i≠l 0 := by
    rw [hfirst]
    intro h
    have he := congrArg Prod.snd (slotDiff_inj noSwitch ord (a₁:=(false,i)) (a₂:=(false,j)) h)
    have hv:=congrArg Fin.val he
    change k-1=0 at hv
    omega
  have hl : slotDiff k order noSwitch false i∈partitionLeft (flipLengths l 0) := by
    rw [hchange]
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hmem,by intro ha; exact hne (mem_singleton.mp ha)⟩))
  have hr : slotDiff k order noSwitch true i∈partitionLeft (flipLengths l 0) := by
    rw [hchange,hlast]
    exact mem_insert_self _ _
  refine ⟨order (slot i),ord.mapsTo (slot_mem i),?_,?_⟩
  · simpa [slotDiff,lrLength,leftLength,noSwitch] using hl
  · simpa [slotDiff,lrLength,rightLength,noSwitch] using hr

#print axioms flip_has_full_adjacent_pair
end OddDefaultNonTransversal
