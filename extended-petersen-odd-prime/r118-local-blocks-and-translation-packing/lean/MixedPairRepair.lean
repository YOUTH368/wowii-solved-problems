/- SPDX-License-Identifier: MIT -/
import MixedEightInventory

namespace MixedPairRepair
open Finset AdjPairPartition AdjacentPairBlock FourDirectionBlock EPGOrbit

def role2 {k : ℕ} (x y : Fin k) (i : Fin 2) : Fin k := if i=0 then x else y
def bit2 (c : Fin 2→Bool) (b : Bool) (i : Fin 2) : Bool := if b then c i else !(c i)
def label2 {k : ℕ} (x y : Fin k) (c : Fin 2→Bool) (b : Bool) (i : Fin 2) : Fin (2*k) :=
  label (role2 x y i) (bit2 c b i)

def length2 {k : ℕ} (x y : Fin k) (c : Fin 2→Bool) (b : Bool) (i : Fin 2) : ℕ :=
  (label2 x y c b i).val+1

theorem role2_inj {k : ℕ} (x y : Fin k) (h : x≠y) : Function.Injective (role2 x y) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp [role2] at he ⊢ <;> first | exact False.elim (h he) | exact False.elim (h he.symm)

theorem bit2_inj (c : Fin 2→Bool) (i : Fin 2) : Function.Injective (fun b=>bit2 c b i) := by
  intro b d he
  cases b <;> cases d <;> cases h : c i <;> simp [bit2,h] at he ⊢

theorem label2_inj {k : ℕ} (x y : Fin k) (h : x≠y) (c : Fin 2→Bool) :
    Function.Injective (fun p : Bool×Fin 2=>label2 x y c p.1 p.2) := by
  intro p q he
  obtain ⟨hi,hb⟩ := label_inj _ _ _ _ he
  have hI := role2_inj x y h hi
  rw [hI] at hb
  exact Prod.ext (bit2_inj c _ hb) hI

theorem length2_inj {k : ℕ} (x y : Fin k) (h : x≠y) (c : Fin 2→Bool) :
    Function.Injective (fun p : Bool×Fin 2=>length2 x y c p.1 p.2) := by
  intro p q he
  apply label2_inj x y h c
  apply Fin.ext
  change (label2 x y c p.1 p.2).val+1=(label2 x y c q.1 q.2).val+1 at he
  exact Nat.add_right_cancel he

theorem pair_image {k : ℕ} (x y : Fin k) (c : Fin 2→Bool) :
    univ.image (fun p : Bool×Fin 2=>length2 x y c p.1 p.2)=pairSet (2*x.val+1) (2*y.val+1) := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp hz
    fin_cases i <;> cases b <;> cases h : c 0 <;> cases h' : c 1 <;>
      simp [length2,label2,role2,bit2,label,pairSet,h,h']
  · intro hz
    simp only [pairSet,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨(!(c 0),0),mem_univ _,by cases h:c 0 <;> simp [length2,label2,role2,bit2,label,h]⟩
    · exact mem_image.mpr ⟨(c 0,0),mem_univ _,by cases h:c 0 <;> simp [length2,label2,role2,bit2,label,h]⟩
    · exact mem_image.mpr ⟨(!(c 1),1),mem_univ _,by cases h:c 1 <;> simp [length2,label2,role2,bit2,label,h]⟩
    · exact mem_image.mpr ⟨(c 1,1),mem_univ _,by cases h:c 1 <;> simp [length2,label2,role2,bit2,label,h]⟩

theorem label2_color {k : ℕ} (x y : Fin k) (S : Finset (Fin (2*k))) (c : Fin 2→Bool)
    (hc : ∀ i,c i=colorOf S (role2 x y i) false)
    (hm : ∀ i,colorOf S (role2 x y i) true= !(c i)) (b : Bool) (i : Fin 2) :
    label2 x y c b i∈S ↔ b=false := by
  have h0:=hc i
  have h1:=hm i
  have he : colorOf S (role2 x y i) (bit2 c b i)= !b := by
    cases b <;> cases h : c i <;> simp_all [bit2]
  unfold colorOf at he
  change label (role2 x y i) (bit2 c b i)∈S ↔ _
  cases b <;> simp_all

/-- Every two distinct mixed adjacent pairs yield an actual C4 replacement
using the same four folded labels, in the original colors. -/
theorem repair_two (k : ℕ) (x y : Fin k) (hxy : x<y) (c : Fin 2→Bool) (t : AdjacentPairBlock.V k) :
    (∀ b,Function.Injective (block4 (signedDirections k (2*x.val+1) (2*y.val+1) (length2 x y c)) t b)) ∧
    Set.range (block4 (signedDirections k (2*x.val+1) (2*y.val+1) (length2 x y c)) t false)=
    Set.range (block4 (signedDirections k (2*x.val+1) (2*y.val+1) (length2 x y c)) t true) ∧
    ∀ b i,s(block4 (signedDirections k (2*x.val+1) (2*y.val+1) (length2 x y c)) t b (i,false),
      block4 (signedDirections k (2*x.val+1) (2*y.val+1) (length2 x y c)) t b (i,true))∈edgeOrbit (lengthCast k (length2 x y c) b i) := by
  have hv : x.val<y.val := hxy
  exact adjacent_block k _ _ (by omega) (by omega) (by have := y.isLt; omega) _
    (pair_image x y c) (length2_inj x y (ne_of_lt hxy) c) t

#print axioms label2_inj
#print axioms length2_inj
#print axioms pair_image
#print axioms label2_color
#print axioms repair_two
end MixedPairRepair
