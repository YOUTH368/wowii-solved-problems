/- SPDX-License-Identifier: MIT -/
import FiniteKeyArithmetic21
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.FinRange

namespace FiniteKeyIndexed21
open FiniteKeyArithmetic21 Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def fN (P : List ℕ) (i : Fin 10) : ℕ := P[i.val]!
def epos (b : Bool) (i : Fin 5) : Fin 10 := ⟨2*i.val+(if b then 1 else 0),by cases b <;> simp <;> omega⟩
def dN (P : List ℕ) (b : Bool) (i : Fin 5) : ℕ :=
  let j := epos b i
  folded (fN P j) (fN P (j+1))
def sideN (P : List ℕ) : Finset ℕ := univ.image (dN P false)
def allD (P : List ℕ) : List ℕ := List.ofFn (dN P false) ++ List.ofFn (dN P true)
def GoodIndexed (P : List ℕ) : Prop :=
  (List.ofFn (fN P)).Nodup ∧ (List.ofFn (fN P)).all (·<21)=true ∧
  (allD P).Nodup ∧ (allD P).all (fun d=>0<d && d≤10)=true
instance (P : List ℕ) : Decidable (GoodIndexed P) := by unfold GoodIndexed; infer_instance

theorem checked_indexed : certs.all (fun P=>decide (GoodIndexed P))=true := by decide

def sideCode (S : Finset ℕ) : ℕ := S.sum (fun d=>2^(d-1))

theorem checked_codes : certs.map (fun P=>sideCode (sideN P)) =
  (List.range 1024).filter (fun m=>pop m==5) := by decide

theorem checked_side_sizes : certs.all (fun P=>decide (sideN P⊆Icc 1 10 ∧ (sideN P).card=5))=true := by decide

theorem side_image_cover : (certs.map sideN).toFinset = (Icc 1 10).powersetCard 5 := by
  have hnd : (List.map sideCode (certs.map sideN)).Nodup := by
    rw [List.map_map]
    change (certs.map (fun P=>sideCode (sideN P))).Nodup
    rw [checked_codes]
    exact (List.nodup_range).filter _
  have hcard : (certs.map sideN).toFinset.card=252 := by
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd),List.length_map]
    decide
  have hp : ((Icc 1 10 : Finset ℕ).powersetCard 5).card=252 := by rw [card_powersetCard]; decide
  apply eq_of_subset_of_card_le _ (by omega : ((Icc 1 10 : Finset ℕ).powersetCard 5).card≤(certs.map sideN).toFinset.card)
  intro X hX
  obtain ⟨P,hP,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hX)
  exact mem_powersetCard.mpr (of_decide_eq_true (List.all_eq_true.mp checked_side_sizes P hP))

theorem all_sets_indexed (S : Finset ℕ) (hS : S⊆Icc 1 10) (hc : S.card=5) :
    ∃ P, GoodIndexed P ∧ sideN P=S := by
  have hm : S∈(Icc 1 10).powersetCard 5 := mem_powersetCard.mpr ⟨hS,hc⟩
  rw [←side_image_cover] at hm
  obtain ⟨P,hP,hEq⟩:=List.mem_map.mp (List.mem_toFinset.mp hm)
  exact ⟨P,of_decide_eq_true (List.all_eq_true.mp checked_indexed P hP),hEq⟩

#print axioms checked_indexed
#print axioms checked_codes
#print axioms checked_side_sizes
#print axioms side_image_cover
#print axioms all_sets_indexed
end FiniteKeyIndexed21
