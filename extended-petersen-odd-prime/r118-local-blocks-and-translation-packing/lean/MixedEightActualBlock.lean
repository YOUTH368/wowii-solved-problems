/- SPDX-License-Identifier: MIT -/
import MixedEightPartialSums
import FourDirectionBlock

namespace MixedEightActualBlock
open Finset EPGOrbit SignedCycleKey MixedEightWindows MixedEightAntiConcentration MixedEightPartialSums
abbrev V (k : ℕ) := ZMod (4*k+1)

def start8 (b : Bool) (i : Fin 4) : Fin 8 :=
  ⟨2*i.val+(if b then 1 else 0),by cases b <;> simp <;> omega⟩
def end8 (b : Bool) (p : Fin 4×Bool) : Fin 8 :=
  start8 b p.1+(if p.2 then 1 else 0)

theorem start8_inj : Function.Injective (fun p : Bool×Fin 4=>start8 p.1 p.2) := by decide
theorem start8_surj : Function.Surjective (fun p : Bool×Fin 4=>start8 p.1 p.2) := by decide
theorem end8_inj : ∀ b,Function.Injective (end8 b) := by decide
theorem end8_surj : ∀ b,Function.Surjective (end8 b) := by decide
theorem role_red_inj : Function.Injective (fun j : Fin 8=>(role j,red j)) := by decide

def natLength (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) : ℕ :=
  2*(a (role j)).val+1+(if lower c j then 0 else 1)

def direction (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) : V k :=
  natLength k a c j

def base (k : ℕ) (a : Fin 4→Fin k) : Fin 4→V k :=
  fun r=>((2*(a r).val+1:ℕ):V k)

theorem length_bounds (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) :
    1≤natLength k a c j ∧ natLength k a c j≤2*k := by
  have h := (a (role j)).isLt
  unfold natLength
  split <;> omega

theorem length_inj (k : ℕ) (a : Fin 4→Fin k) (ha : Function.Injective a) (c : Fin 4→Bool) :
    Function.Injective (natLength k a c) := by
  intro i j he
  have h1 : (a (role i)).val=(a (role j)).val := by
    unfold natLength at he
    split at he <;> split at he <;> omega
  have hR : role i=role j := ha (Fin.ext h1)
  have hL : lower c i=lower c j := by
    unfold natLength at he
    rw [h1] at he
    cases hi : lower c i <;> cases hj : lower c j <;> simp [hi,hj] at he ⊢
  have hC : red i=red j := by
    unfold lower at hL
    rw [hR] at hL
    cases hc : c (role j) <;> cases hi : red i <;> cases hj : red j <;> simp [hc,hi,hj] at hL ⊢
  exact role_red_inj (Prod.ext hR hC)

theorem direction_inj (k : ℕ) (a : Fin 4→Fin k) (ha : Function.Injective a) (c : Fin 4→Bool) :
    Function.Injective (direction k a c) := by
  intro i j he
  have hi := (length_bounds k a c i).2
  have hj := (length_bounds k a c j).2
  have h := congrArg ZMod.val he
  change (↑(natLength k a c i):V k).val=(↑(natLength k a c j):V k).val at h
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
  exact length_inj k a ha c h

theorem direction_mem (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) :
    direction k a c j∈positiveLengths (4*k+1) := by
  have h := length_bounds k a c j
  rw [mem_positiveLengths_iff,direction,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem interval_one : ∀ j : Fin 8,window j 1={j} := by decide

theorem vertex_step (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) :
    vertex c (base k a) (j+1)-vertex c (base k a) j=step c (base k a) j := by
  rw [←interval_vertex c (base k a) j 1,intervalSum,interval_one,sum_singleton]

theorem step_fold (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (j : Fin 8) :
    SameFold (step c (base k a) j) (direction k a c j) := by
  unfold step base direction natLength offset sign
  cases hp : positive c j <;> cases hl : lower c j
  · right
    simp [Nat.cast_add,Nat.cast_mul]
  · right
    simp [Nat.cast_add,Nat.cast_mul]
  · left
    simp [Nat.cast_add,Nat.cast_mul]
  · left
    simp [Nat.cast_add,Nat.cast_mul]

def match8 (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (t : V k)
    (b : Bool) (p : Fin 4×Bool) : V k :=
  t+vertex c (base k a) (end8 b p)

theorem match8_inj (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (t : V k)
    (h : ∀ s l : Fin 8,l≠0→intervalSum c (base k a) s l≠0) (b : Bool) :
    Function.Injective (match8 k a c t b) := by
  intro p q he
  exact end8_inj b (((vertex_inj_iff c (base k a)).mpr h) (add_left_cancel he))

theorem match8_range (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (t : V k) (b : Bool) :
    Set.range (match8 k a c t b)=Set.range (fun j:Fin 8=>t+vertex c (base k a) j) := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨end8 b p,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨p,hp⟩:=end8_surj b j
    exact ⟨p,by unfold match8; rw [hp]⟩

theorem match8_edge (k : ℕ) (a : Fin 4→Fin k) (c : Fin 4→Bool) (t : V k)
    (b : Bool) (i : Fin 4) :
    s(match8 k a c t b (i,false),match8 k a c t b (i,true))∈edgeOrbit (direction k a c (start8 b i)) := by
  have hstep := vertex_step k a c (start8 b i)
  change s(t+vertex c (base k a) (start8 b i+0),t+vertex c (base k a) (start8 b i+1))∈_
  rw [add_zero,edgeOrbit_mem_iff]
  rcases step_fold k a c (start8 b i) with he|he
  · left; rw [←he,←hstep]; abel
  · right
    calc t+vertex c (base k a) (start8 b i) - (t+vertex c (base k a) (start8 b i+1)) = -(vertex c (base k a) (start8 b i+1)-vertex c (base k a) (start8 b i)) := by abel
         _ = direction k a c (start8 b i) := by rw [hstep,he,neg_neg]

/-- A zero-window-free mixed group of four adjacent pairs gives two actual
rainbow matchings of size four on the same translated support. -/
theorem block8_certificate (k : ℕ) (a : Fin 4→Fin k) (ha : Function.Injective a)
    (c : Fin 4→Bool) (t : V k) (h : ∀ s l : Fin 8,l≠0→intervalSum c (base k a) s l≠0) :
    Function.Injective (fun p : Bool×Fin 4=>direction k a c (start8 p.1 p.2)) ∧
    (∀ b i,direction k a c (start8 b i)∈positiveLengths (4*k+1)) ∧
    (∀ b,Function.Injective (match8 k a c t b)) ∧
    Set.range (match8 k a c t false)=Set.range (match8 k a c t true) ∧
    ∀ b i,s(match8 k a c t b (i,false),match8 k a c t b (i,true))∈edgeOrbit (direction k a c (start8 b i)) := by
  refine ⟨(direction_inj k a ha c).comp start8_inj,fun b i=>direction_mem k a c _,match8_inj k a c t h,?_,match8_edge k a c t⟩
  rw [match8_range,match8_range]

#print axioms direction_inj
#print axioms direction_mem
#print axioms vertex_step
#print axioms step_fold
#print axioms match8_inj
#print axioms match8_range
#print axioms block8_certificate
end MixedEightActualBlock
