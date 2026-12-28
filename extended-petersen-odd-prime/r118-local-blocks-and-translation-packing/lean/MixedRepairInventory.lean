/- SPDX-License-Identifier: MIT -/
import MixedPairRepair

namespace MixedRepairInventory
open Finset AdjPairPartition MixedEightInventory MixedEightActualBlock MixedPairRepair

def pairRole (g i : Fin 2) : Fin 4 := ⟨2*g.val+i.val,by have :=g.isLt;have :=i.isLt;omega⟩
def repairRole (sw : Fin 2→Bool) (g i : Fin 2) : Fin 4 :=
  pairRole g (if sw g then i+1 else i)

def repairIndex (sw : Fin 2→Bool) (c : Fin 4→Bool) (p : Fin 2×(Bool×Fin 2)) : Fin 4×Bool :=
  (repairRole sw p.1 p.2.2,if p.2.1 then c (repairRole sw p.1 p.2.2) else !(c (repairRole sw p.1 p.2.2)))

theorem repairIndex_bij : ∀ sw c,Function.Bijective (repairIndex sw c) := by decide

def sorting {k : ℕ} (a : Fin 4→Fin k) (g : Fin 2) : Bool :=
  decide (a (pairRole g 1)<a (pairRole g 0))

theorem sorted_roles {k : ℕ} (a : Fin 4→Fin k) (ha : Function.Injective a) (g : Fin 2) :
    a (repairRole (sorting a) g 0)<a (repairRole (sorting a) g 1) := by
  have hn : a (pairRole g 1)≠a (pairRole g 0) := by
    intro h
    have he := ha h
    have hV:=congrArg Fin.val he
    dsimp [pairRole] at hV
    omega
  unfold repairRole sorting
  by_cases h : a (pairRole g 1)<a (pairRole g 0)
  · simp [h]
  · simp [h]
    exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)

def repairedLabel {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool)
    (p : Fin 2×(Bool×Fin 2)) : Fin (2*k) :=
  label (a (repairIndex (sorting a) c p).1) (repairIndex (sorting a) c p).2

/-- The two C4 replacement blocks collectively retain exactly the original
C8 inventory. This does not require the original C8 vertices to be distinct. -/
theorem repaired_inventory {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool) :
    univ.image (repairedLabel a c)=univ.image (labelAt a c) := by
  rw [labelAt_inventory]
  ext z
  constructor
  · intro hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨repairIndex (sorting a) c p,mem_univ _,rfl⟩
  · intro hz
    obtain ⟨p,_,rfl⟩:=mem_image.mp hz
    obtain ⟨q,hq⟩:=(repairIndex_bij (sorting a) c).surjective p
    exact mem_image.mpr ⟨q,mem_univ _,by unfold repairedLabel; rw [hq]⟩

theorem repaired_inj {k : ℕ} (a : Fin 4→Fin k) (ha : Function.Injective a) (c : Fin 4→Bool) :
    Function.Injective (repairedLabel a c) := by
  intro p q he
  obtain ⟨h1,h2⟩:=label_inj _ _ _ _ he
  exact (repairIndex_bij (sorting a) c).injective (Prod.ext (ha h1) h2)

theorem repaired_label2 {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool) (g : Fin 2) (b : Bool) (i : Fin 2) :
    repairedLabel a c (g,(b,i))=
      label2 (a (repairRole (sorting a) g 0)) (a (repairRole (sorting a) g 1))
        (fun i=>c (repairRole (sorting a) g i)) b i := by
  fin_cases i <;> rfl

/-- Each of the new two blocks has exactly its prescribed color selection. -/
theorem repaired_color {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool) (S : Finset (Fin (2*k)))
    (hc : ∀ r,c r=colorOf S (a r) false)
    (hm : ∀ r,colorOf S (a r) true= !(c r)) (g : Fin 2) (b : Bool) (i : Fin 2) :
    repairedLabel a c (g,(b,i))∈S ↔ b=false := by
  rw [repaired_label2]
  apply label2_color _ _ S _
  · intro i
    fin_cases i <;> exact hc _
  · intro i
    fin_cases i <;> exact hm _

#print axioms repairIndex_bij
#print axioms sorted_roles
#print axioms repaired_inventory
#print axioms repaired_inj
#print axioms repaired_label2
#print axioms repaired_color
end MixedRepairInventory
