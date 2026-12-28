/- SPDX-License-Identifier: MIT -/
import FourDirectionBlock
import Mathlib.Algebra.BigOperators.Fin

namespace AdjacentPairBlock
open Finset EPGOrbit SignedCycleKey FourDirectionBlock
open scoped BigOperators
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Fix signs before choosing the alternating order. Arbitrary two adjacent
pairs, not necessarily four consecutive integers, have signed sum zero. -/
def signInt (a b l : ℕ) : ℤ := if l=a ∨ l=b+1 then l else -(l:ℤ)

theorem adjacent_sign_sum (a b : ℕ) (hab : a+1 < b) :
    ∑ l∈({a,a+1,b,b+1}:Finset ℕ),signInt a b l=0 := by
  have h1 : a∉({a+1,b,b+1}:Finset ℕ) := by simp;omega
  have h2 : a+1∉({b,b+1}:Finset ℕ) := by simp;omega
  have h3 : b∉({b+1}:Finset ℕ) := by simp
  rw [sum_insert h1,sum_insert h2,sum_insert h3,sum_singleton]
  simp [signInt,show a≠b by omega,show b≠a by omega,show b+1≠a by omega]

def pairSet (a b : ℕ) : Finset ℕ := {a,a+1,b,b+1}

def lengthCast (k : ℕ) (d : Bool → Fin 2 → ℕ) (c : Bool) (i : Fin 2) : V k := d c i

def signedDirections (k a b : ℕ) (d : Bool → Fin 2 → ℕ) (c : Bool) (i : Fin 2) : V k :=
  signInt a b (d c i)

theorem direction_bounds (k a b : ℕ) (ha : 1 ≤ a) (hab : a+1<b) (hb : b+1 ≤ 2*k)
    (d : Bool → Fin 2 → ℕ) (hc : (univ.image (fun p : Bool×Fin 2=>d p.1 p.2))=pairSet a b)
    (c : Bool) (i : Fin 2) : 1 ≤ d c i ∧ d c i ≤ 2*k := by
  have hm : d c i∈pairSet a b := by
    rw [←hc]
    exact mem_image.mpr ⟨(c,i),mem_univ _,rfl⟩
  simp only [pairSet,mem_insert,mem_singleton] at hm
  rcases hm with h|h|h|h <;> omega

theorem cast_positive (k a b : ℕ) (ha : 1 ≤ a) (hab : a+1<b) (hb : b+1 ≤ 2*k)
    (d : Bool → Fin 2 → ℕ) (hc : (univ.image (fun p : Bool×Fin 2=>d p.1 p.2))=pairSet a b)
    (c : Bool) (i : Fin 2) : lengthCast k d c i∈positiveLengths (4*k+1) := by
  have hh:=direction_bounds k a b ha hab hb d hc c i
  apply (mem_positiveLengths_iff _).mpr
  unfold lengthCast
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

theorem cast_injective (k a b : ℕ) (ha : 1 ≤ a) (hab : a+1<b) (hb : b+1 ≤ 2*k)
    (d : Bool → Fin 2 → ℕ) (hc : (univ.image (fun p : Bool×Fin 2=>d p.1 p.2))=pairSet a b)
    (hi : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2)) :
    Function.Injective (fun p : Bool×Fin 2=>lengthCast k d p.1 p.2) := by
  intro p q he
  have hp:=direction_bounds k a b ha hab hb d hc p.1 p.2
  have hq:=direction_bounds k a b ha hab hb d hc q.1 q.2
  have hv:=congrArg ZMod.val he
  change ((d p.1 p.2:V k)).val=((d q.1 q.2:V k)).val at hv
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  exact hi hv

theorem signed_class (k a b : ℕ) (d : Bool → Fin 2 → ℕ) (c : Bool) (i : Fin 2) :
    SameFold (signedDirections k a b d c i) (lengthCast k d c i) := by
  unfold signedDirections signInt lengthCast
  split
  · exact Or.inl (Int.cast_natCast _)
  · exact Or.inr (by push_cast; rfl)

theorem signed_sum_integer (a b : ℕ) (hab : a+1 < b)
    (d : Bool  →  Fin 2  →  ℕ) (hc : (univ.image (fun p : Bool×Fin 2=>d p.1 p.2))=pairSet a b)
    (hi : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2)) :
    signInt a b (d false 0)+signInt a b (d true 0)+signInt a b (d false 1)+signInt a b (d true 1)=0 := by
  have hsum:=adjacent_sign_sum a b hab
  change (∑ l∈pairSet a b,signInt a b l)=0 at hsum
  rw [←hc,sum_image hi.injOn] at hsum
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fintype.sum_bool,Fin.sum_univ_two] at hsum
  linarith

theorem signed_closed (k a b : ℕ) (hab : a+1 < b)
    (d : Bool  →  Fin 2  →  ℕ) (hc : (univ.image (fun p : Bool×Fin 2=>d p.1 p.2))=pairSet a b)
    (hi : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2)) :
    Closed4 (signedDirections k a b d) := by
  have hsum:=signed_sum_integer a b hab d hc hi
  have he:=congrArg (fun x:ℤ=>(x:V k)) hsum
  push_cast at he
  exact he

/-- Each balanced partition of the four adjacent-pair lengths gives
an actual translated common-support rainbow C4 block. -/
theorem adjacent_block (k a b : ℕ) (ha : 1 ≤ a) (hab : a+1<b) (hb : b+1 ≤ 2*k)
    (d : Bool → Fin 2 → ℕ) (hc : (univ.image (fun p : Bool×Fin 2=>d p.1 p.2))=pairSet a b)
    (hi : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2)) (t : V k) :
    (∀ c,Function.Injective (block4 (signedDirections k a b d) t c)) ∧
    Set.range (block4 (signedDirections k a b d) t false)=Set.range (block4 (signedDirections k a b d) t true) ∧
    ∀ c i,s(block4 (signedDirections k a b d) t c (i,false),block4 (signedDirections k a b d) t c (i,true))∈
      edgeOrbit (lengthCast k d c i) := by
  have hi':=cast_injective k a b ha hab hb d hc hi
  have hm:=cast_positive k a b ha hab hb d hc
  have hf:=signed_class k a b d
  have hcl:=signed_closed k a b hab d hc hi
  exact ⟨block4_inj _ _ hi' hm hf hcl t,block4_support _ t,block4_edge _ _ hf hcl t⟩

#print axioms adjacent_sign_sum
#print axioms direction_bounds
#print axioms cast_positive
#print axioms cast_injective
#print axioms signed_class
#print axioms signed_sum_integer
#print axioms signed_closed
#print axioms adjacent_block
end AdjacentPairBlock
