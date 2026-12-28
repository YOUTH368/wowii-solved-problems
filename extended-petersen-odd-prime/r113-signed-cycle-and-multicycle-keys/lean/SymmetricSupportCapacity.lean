/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

namespace SymmetricSupportCapacity
open Finset

def endpoint {V : Type*} {k : ℕ} (f : Fin k→V×V) (p : Fin k×Bool) : V :=
  if p.2 then (f p.1).2 else (f p.1).1

/-- A rainbow matching with all but B-labelled edges meeting A obeys the
simple endpoint-plus-label inventory bound. No graph connectivity premise. -/
theorem matching_capacity {V L : Type*} [DecidableEq V] [DecidableEq L] {k : ℕ}
    (f : Fin k→V×V) (lab : Fin k→L) (A : Finset V) (B : Finset L)
    (hf : Function.Injective (endpoint f)) (hl : Function.Injective lab)
    (hb : ∀ i, (f i).1∉A → (f i).2∉A → lab i∈B) : k≤A.card+B.card := by
  classical
  let pred := fun i : Fin k=> (f i).1∈A ∨ (f i).2∈A
  let G : Finset (Fin k) := univ.filter pred
  let D : Finset (Fin k) := univ.filter (fun i=>¬pred i)
  let p := fun i : Fin k => (i,if (f i).1∈A then false else true)
  let pick := fun i : Fin k => endpoint f (p i)
  have hpi : Function.Injective pick := by
    intro i j he
    exact congrArg Prod.fst (hf he)
  have hG : G.image pick⊆A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have hm := (mem_filter.mp hi).2
    by_cases h : (f i).1∈A
    · simp [pick,p,endpoint,h]
    · have hh : (f i).2∈A := hm.resolve_left h
      simpa [pick,p,endpoint,h] using hh
  have hgc := card_le_card hG
  rw [card_image_of_injective _ hpi] at hgc
  have hD : D.image lab⊆B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have hh := (mem_filter.mp hi).2
    exact hb i (fun h=>hh (Or.inl h)) (fun h=>hh (Or.inr h))
  have hdc := card_le_card hD
  rw [card_image_of_injective _ hl] at hdc
  have hsum := card_filter_add_card_filter_not (s:=(univ : Finset (Fin k))) pred
  change G.card+D.card= (univ : Finset (Fin k)).card at hsum
  rw [card_univ,Fintype.card_fin] at hsum
  omega

def dist (n : ℕ) (x y : Fin n) : ℕ := let r := (y.val+n-x.val)%n; min r (n-r)

def H21 : Finset (Fin 21) := {1,2,8,9,10,11,12,13,19,20}
def A21 : Finset (Fin 21) := {1,2,19,20}
def T21 : Finset ℕ := Icc 6 10

def H33 : Finset (Fin 33) := {1,2,3,12,13,14,15,16,17,18,19,20,21,30,31,32}
def A33 : Finset (Fin 33) := {1,2,3,30,31,32}
def T33 : Finset ℕ := {8,10,11,12,13,14,15,16}

/-- Literal finite support corresponds to ±s/2 for consecutive S=1..5. -/
theorem centered_H21 : H21=(Icc 1 5 : Finset ℕ).biUnion (fun s=>{(⟨(s*11)%21,Nat.mod_lt _ (by decide)⟩:Fin 21),⟨(21-(s*11)%21)%21,Nat.mod_lt _ (by decide)⟩}) := by decide
/-- Literal finite support corresponds to ±s/2 for S=1..7 ∪ {9}. -/
theorem centered_H33 : H33=({1,2,3,4,5,6,7,9}:Finset ℕ).biUnion (fun s=>{(⟨(s*17)%33,Nat.mod_lt _ (by decide)⟩:Fin 33),⟨(33-(s*17)%33)%33,Nat.mod_lt _ (by decide)⟩}) := by decide

theorem centered21_cross : ∀ x y : Fin 21, x∈H21 → y∈H21 → dist 21 x y∈T21 → x∈A21 ∨ y∈A21 := by decide

theorem centered33_only_eight : ∀ x y : Fin 33, x∈H33 → y∈H33 → dist 33 x y∈T33 → x∉A33 → y∉A33 → dist 33 x y=8 := by decide

/-- This centered-support rainbow matching cannot exist even though the
actual EPG at n=21 is Class 1 via a different support. -/
theorem no_centered_match21 (f : Fin 5→Fin 21×Fin 21)
    (hf : Function.Injective (endpoint f))
    (hH : ∀ i,(f i).1∈H21 ∧ (f i).2∈H21)
    (hT : ∀ i,dist 21 (f i).1 (f i).2∈T21)
    (hl : Function.Injective (fun i=>dist 21 (f i).1 (f i).2)) : False := by
  have hc := matching_capacity f (fun i=>dist 21 (f i).1 (f i).2) A21 (∅ : Finset ℕ) hf hl
    (fun i h1 h2=>((centered21_cross _ _ (hH i).1 (hH i).2 (hT i)).elim h1 h2).elim)
  have hcard : A21.card=4 := by decide
  rw [hcard,card_empty] at hc
  omega

/-- For the centered support at n=33, the only T label available between
vertices outside A is 8, so the six A vertices plus one such label cannot
supply the eight required edges. -/
theorem no_centered_match33 (f : Fin 8→Fin 33×Fin 33)
    (hf : Function.Injective (endpoint f))
    (hH : ∀ i,(f i).1∈H33 ∧ (f i).2∈H33)
    (hT : ∀ i,dist 33 (f i).1 (f i).2∈T33)
    (hl : Function.Injective (fun i=>dist 33 (f i).1 (f i).2)) : False := by
  have hc := matching_capacity f (fun i=>dist 33 (f i).1 (f i).2) A33 ({8}:Finset ℕ) hf hl
    (fun i h1 h2=>mem_singleton.mpr (centered33_only_eight _ _ (hH i).1 (hH i).2 (hT i) h1 h2))
  have hcard : A33.card=6 := by decide
  rw [hcard,card_singleton] at hc
  omega

#print axioms matching_capacity
#print axioms centered_H21
#print axioms centered_H33
#print axioms centered21_cross
#print axioms centered33_only_eight
#print axioms no_centered_match21
#print axioms no_centered_match33
end SymmetricSupportCapacity
