/- SPDX-License-Identifier: MIT -/
import LowBlockPacking

namespace LowLayerCount
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open MultiQuartetCore MultiQuartetMulticycle IntegerSlotTransfer LowBlockPacking
abbrev V (h : ℕ) := ZMod (4*(2*h)+1)

def coreSet (h m : ℕ) : Finset (V h) :=
  (univ : Finset (Fin (2*h-2*m))).image (fun i=>((coreLength h m false i.val:ℤ):V h))

def lowCast (h m : ℕ) (i : Fin (2*(2*m))) : V h := (((i.val:ℤ)+2:ℤ):V h)

def lowLayer (h m : ℕ) (S : Finset (Fin (2*(2*m)))) : Finset (V h) :=
  coreSet h m ∪ S.image (lowCast h m)

theorem lowCast_range (h m : ℕ) (hh : 3*m+1 ≤ h) (i : Fin (2*(2*m))) :
    (i.val:ℤ)+2∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := by
  have hi:=i.isLt
  constructor
  · omega
  · push_cast
    omega

theorem lowCast_inj (h m : ℕ) (hh : 3*m+1 ≤ h) : Function.Injective (lowCast h m) := by
  intro i j he
  have h := intLength_cast_inj (lowCast_range h m hh i) (lowCast_range h m hh j) he
  exact Fin.ext (by omega)

theorem lowCast_not_core (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (i : Fin (2*(2*m))) :
    lowCast h m i∉coreSet h m := by
  intro hx
  obtain ⟨j,_,he⟩:=mem_image.mp hx
  have hm' : 1 ≤ (m:ℤ) := by exact_mod_cast hm
  have hh' : 3*(m:ℤ)+1 ≤ h := by exact_mod_cast hh
  have hj : (j.val:ℤ)<2*(h:ℤ)-2*(m:ℤ) := by have := j.isLt;omega
  have hB:=coreLength_bounds h m j.val hm' hh' (by positivity) hj false
  have hB' : coreLength h m false j.val∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) :=
    ⟨hB.1.1,by push_cast;have := hB.1.2;omega⟩
  have he' := intLength_cast_inj hB' (lowCast_range h m hh i) he
  have hL : (i.val:ℤ)+2∈Set.Icc 2 (4*(m:ℤ)+1) := by
    have := i.isLt
    exact ⟨by omega,by omega⟩
  exact hB.2 (he'.symm ▸ hL)

theorem low_recovery (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (S : Finset (Fin (2*(2*m)))) (i : Fin (2*(2*m))) :
    lowCast h m i∈lowLayer h m S ↔ i∈S := by
  unfold lowLayer
  rw [mem_union]
  constructor
  · rintro (hC|hS)
    · exact False.elim (lowCast_not_core h m hm hh i hC)
    · obtain ⟨j,hj,he⟩:=mem_image.mp hS
      exact (lowCast_inj h m hh he) ▸ hj
  · intro hi
    exact Or.inr (mem_image.mpr ⟨i,hi,rfl⟩)

theorem lowLayer_inj (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) :
    Function.Injective (lowLayer h m) := by
  intro S T he
  ext i
  rw [←low_recovery h m hm hh S i,he,low_recovery h m hm hh T i]

def lowFamily (h m : ℕ) : Finset (Finset (V h)) :=
  (univ : Finset (Fin (2*(2*m)))).powersetCard (2*m) |>.image (lowLayer h m)

theorem lowFamily_card (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) :
    (lowFamily h m).card=Nat.choose (4*m) (2*m) := by
  unfold lowFamily
  rw [card_image_of_injective _ (lowLayer_inj h m hm hh),card_powersetCard,card_univ,Fintype.card_fin,show 2*(2*m)=4*m by omega]

/-- Any supplied low-block data with precisely the prescribed low red
directions gives the same literal left layer, independent of its placement
or its adjacent-pair grouping. -/
theorem layer_eq_lowLayer (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (S : Finset (Fin (2*(2*m)))) (L : ℤ→Fin 4→ℤ) (hL : LenBounds m L)
    (hrec : ∀ a : ℤ, 2≤a → a≤4*(m:ℤ)+1 →
      ((∃ j : ℤ,0≤j ∧ j<2*(h:ℤ) ∧ dLenBlocks h m L false j=a) ↔
       ∃ i∈S,(i.val:ℤ)+2=a)) :
    IntegerSlotTransfer.layer (2*h) (dLenBlocks h m L)=lowLayer h m S := by
  have hm' : 1 ≤ (m:ℤ) := by exact_mod_cast hm
  have hh' : 3*(m:ℤ)+1 ≤ h := by exact_mod_cast hh
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    have hi : (i.val:ℤ)<2*(h:ℤ) := by have := i.isLt;omega
    by_cases hcore : (i.val:ℤ)<2*(h:ℤ)-2*(m:ℤ)
    · let j : Fin (2*h-2*m) := ⟨i.val,by omega⟩
      apply mem_union.mpr
      left
      exact mem_image.mpr ⟨j,mem_univ _,by
        change ((coreLength h m false i.val:ℤ):V h)=((dLenBlocks h m L false i.val:ℤ):V h)
        rw [dLenBlocks,if_pos hcore]⟩
    · have hband:=block_bounds h m i.val (by omega) hi
      have hb := hL (block h m i.val) hband.1 hband.2 (SmallQuartet.qPos false (qIndex h m i.val))
      have hlow : 2≤dLenBlocks h m L false i.val ∧ dLenBlocks h m L false i.val≤4*(m:ℤ)+1 := by
        rw [dLenBlocks,if_neg hcore]
        exact hb
      obtain ⟨a,ha,he⟩:=(hrec _ hlow.1 hlow.2).mp ⟨i.val,by positivity,hi,rfl⟩
      apply mem_union.mpr
      right
      exact mem_image.mpr ⟨a,ha,by
        change (((a.val:ℤ)+2:ℤ):V h)=((dLenBlocks h m L false i.val:ℤ):V h)
        rw [he]⟩
  · intro hx
    rcases mem_union.mp hx with hC|hS
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hC
      let i : Fin (2*h) := ⟨j.val,by have:=j.isLt;omega⟩
      have hj : (j.val:ℤ)<2*(h:ℤ)-2*(m:ℤ) := by have := j.isLt;omega
      refine mem_image.mpr ⟨i,mem_univ _,?_⟩
      change ((dLenBlocks h m L false j.val:ℤ):V h)=((coreLength h m false j.val:ℤ):V h)
      rw [dLenBlocks,if_pos hj]
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp hS
      have ha' : (a.val:ℤ)+2≤4*(m:ℤ)+1 := by have := a.isLt;omega
      obtain ⟨j,hj,hjk,he⟩:=(hrec ((a.val:ℤ)+2) (by omega) ha').mpr ⟨a,ha,rfl⟩
      let i : Fin (2*h) := ⟨j.toNat,by omega⟩
      refine mem_image.mpr ⟨i,mem_univ _,?_⟩
      change ((dLenBlocks h m L false (i.val:ℤ)):V h)=(((a.val:ℤ)+2:ℤ):V h)
      have hi : (i.val:ℤ)=j := by dsimp [i];omega
      rw [hi,he]

#print axioms lowCast_range
#print axioms lowCast_inj
#print axioms lowCast_not_core
#print axioms low_recovery
#print axioms lowLayer_inj
#print axioms lowFamily_card
#print axioms layer_eq_lowLayer
end LowLayerCount
