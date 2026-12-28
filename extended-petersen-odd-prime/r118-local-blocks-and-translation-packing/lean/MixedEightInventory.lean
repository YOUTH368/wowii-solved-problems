/- SPDX-License-Identifier: MIT -/
import MixedEightActualBlock
import AdjPairPartition
import AdjacentPairBlock

namespace MixedEightInventory
open Finset AdjPairPartition MixedEightWindows MixedEightActualBlock

def labelAt {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) : Fin (2*k) :=
  label (a (role j)) (!(lower c j))

theorem labelAt_val {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) :
    (labelAt a c j).val+1=natLength k a c j := by
  unfold labelAt label natLength
  cases lower c j <;> simp

theorem role_lower_surj : ∀ c : Fin 4→Bool,Function.Surjective (fun j:Fin 8=>(role j,lower c j)) := by decide

theorem labelAt_inventory {k : ℕ} (a : Fin 4→Fin k) (c : Fin 4→Bool) :
    univ.image (labelAt a c)=(univ : Finset (Fin 4×Bool)).image (fun p=>label (a p.1) p.2) := by
  ext z
  constructor
  · intro hz
    obtain ⟨j,_,rfl⟩:=mem_image.mp hz
    exact mem_image.mpr ⟨(role j,!(lower c j)),mem_univ _,rfl⟩
  · intro hz
    obtain ⟨⟨r,b⟩,_,rfl⟩:=mem_image.mp hz
    obtain ⟨j,hj⟩:=role_lower_surj c (r,!b)
    have hr : role j=r := congrArg Prod.fst hj
    have hb : lower c j= !b := congrArg Prod.snd hj
    exact mem_image.mpr ⟨j,mem_univ _,by simp [labelAt,hr,hb]⟩

theorem labelAt_inj {k : ℕ} (a : Fin 4→Fin k) (ha : Function.Injective a) (c : Fin 4→Bool) :
    Function.Injective (labelAt a c) := by
  intro i j he
  apply length_inj k a ha c
  rw [←labelAt_val,←labelAt_val,he]

/-- For four mixed adjacent pairs, the red edge is selected by the lower
membership bit and the blue edge by its complement. -/
theorem labelAt_color {k : ℕ} (a : Fin 4→Fin k) (S : Finset (Fin (2*k))) (c : Fin 4→Bool)
    (hc : ∀ r,c r=colorOf S (a r) false)
    (hm : ∀ r,colorOf S (a r) true= !(c r)) (j : Fin 8) :
    labelAt a c j∈S ↔ red j=true := by
  have he : colorOf S (a (role j)) (!(lower c j))=red j := by
    have hc' := hc (role j)
    have hm' := hm (role j)
    unfold lower
    cases hr : red j <;> cases hC : c (role j) <;> simp_all
  unfold colorOf at he
  change label (a (role j)) (!(lower c j))∈S ↔ red j=true
  rw [←he]
  simp

/-- The inventory of directions of a mixed C8 does not depend on the
vertex support, hence it remains available for replacing a failed walk. -/
theorem label_set_color_count {k : ℕ} (a : Fin 4→Fin k) (ha : Function.Injective a)
    (S : Finset (Fin (2*k))) (c : Fin 4→Bool)
    (hc : ∀ r,c r=colorOf S (a r) false)
    (hm : ∀ r,colorOf S (a r) true= !(c r)) :
    ((univ.image (labelAt a c)).filter (·∈S)).card=4 := by
  have he : ((univ.image (labelAt a c)).filter (·∈S))=
      ((univ : Finset (Fin 8)).filter (fun j=>red j=true)).image (labelAt a c) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hI,hS⟩:=mem_filter.mp hz
      obtain ⟨j,_,rfl⟩:=mem_image.mp hI
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(labelAt_color a S c hc hm j).mp hS⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hz
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,(labelAt_color a S c hc hm j).mpr (mem_filter.mp hj).2⟩
  rw [he,card_image_of_injective _ (labelAt_inj a ha c)]
  decide

#print axioms labelAt_val
#print axioms role_lower_surj
#print axioms labelAt_inventory
#print axioms labelAt_inj
#print axioms labelAt_color
#print axioms label_set_color_count
end MixedEightInventory
