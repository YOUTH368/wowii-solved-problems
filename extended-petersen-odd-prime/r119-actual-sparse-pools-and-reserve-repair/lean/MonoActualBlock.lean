/- SPDX-License-Identifier: MIT -/
import MonoDifferenceInventory
import ActivePoolActual

namespace MonoActualBlock
open Finset EPGOrbit DifferenceBudget TranslationDegrees
open AdjPairPartition
abbrev V (k : ℕ) := ZMod (4*k+1)

def lower {k:ℕ} (i:Fin k) : ℕ := 2*i.val+1
def labels {k:ℕ} (i j:Fin k) (b:Bool) (a:Fin 2) : Fin (2*k) :=
  label (if b then j else i) (decide (a.val=1))
def coord (a b:ℕ) (c:Bool) (p:Fin 2×Bool) : ℕ :=
  if p.1.val=0 then (if p.2 then (if c then b else a) else 0)
  else (if p.2 then a+b+1 else (if c then a else b))
def matching {k:ℕ} (i j:Fin k) (c:Bool) (p:Fin 2×Bool) : V k :=
  (coord (lower i) (lower j) c p:ℕ)

theorem lower_bounds {k:ℕ} (i:Fin k) : 1≤lower i ∧ lower i+1≤2*k := by
  unfold lower
  have :=i.isLt
  omega

theorem coord_inj (a b:ℕ) (ha:0<a) (hb:0<b) (hab:a≠b) (c:Bool) :
    Function.Injective (coord a b c) := by
  intro p q hp
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> cases x <;> cases y <;> cases c <;>
    simp [coord] at hp ⊢ <;> omega

theorem coord_bound {k:ℕ} (i j:Fin k) (c:Bool) (p:Fin 2×Bool) : coord (lower i) (lower j) c p<4*k+1 := by
  have ha:=lower_bounds i
  have hb:=lower_bounds j
  unfold coord
  cases c <;> cases p.2 <;> simp <;> split <;> omega

theorem matching_inj {k:ℕ} (i j:Fin k) (hij:i≠j) (c:Bool) :
    Function.Injective (matching i j c) := by
  intro p q hp
  have hv:=congrArg ZMod.val hp
  unfold matching at hv
  rw [ZMod.val_natCast_of_lt (coord_bound i j c p),ZMod.val_natCast_of_lt (coord_bound i j c q)] at hv
  have hn : lower i≠lower j := by
    intro h
    apply hij
    apply Fin.ext
    unfold lower at h
    omega
  exact coord_inj _ _ (lower_bounds i).1 (lower_bounds j).1 hn c hv

theorem matching_support {k:ℕ} (i j:Fin k) (c:Bool) :
    Set.range (matching i j c)=(monoSupport (lower i:V k) (lower j:V k) 1 : Set (V k)) := by
  ext x
  change (∃ p,matching i j c p=x) ↔ x∈monoSupport (lower i:V k) (lower j:V k) 1
  simp only [monoSupport,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    fin_cases a <;> cases b <;> cases c <;> simp [matching,coord,Nat.cast_add]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨(0,false),by simp [matching,coord]⟩
    · cases c
      · exact ⟨(0,true),by simp [matching,coord]⟩
      · exact ⟨(1,false),by simp [matching,coord]⟩
    · exact ⟨(1,true),by simp [matching,coord,Nat.cast_add]⟩
    · cases c
      · exact ⟨(1,false),by simp [matching,coord]⟩
      · exact ⟨(0,true),by simp [matching,coord]⟩

theorem matching_edge {k:ℕ} (i j:Fin k) (c:Bool) (a:Fin 2) :
    s(matching i j c (a,false),matching i j c (a,true))∈edgeOrbit
      ((((labels i j c a).val+1:ℕ)):V k) := by
  rw [edgeOrbit_mem_iff]
  left
  fin_cases a <;> cases c <;>
    simp [matching,coord,labels,label,lower,Nat.cast_add] <;> ring

#print axioms lower_bounds
#print axioms coord_inj
#print axioms matching_inj
#print axioms matching_support
#print axioms matching_edge
end MonoActualBlock
