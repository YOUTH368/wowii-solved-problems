/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic

namespace MultiQuartetPacking

def shift (h m i : ℤ) : ℤ := 2*h-2*m+1+4*i*(i+1)

/-- The reserved quartet interval lies strictly between low and high core
vertex bands. Offset v is measured on the local quartet template. -/
theorem shift_bounds (h m i v : ℤ) (hm : 1≤m) (_hh : 3*m+1≤h)
    (hp : 4*m*(m+1)≤4*h-1) (hi : 0 ≤ i) (him : i < m) (hv : 0≤v) (hv' : v≤8*i+7) :
    2*h-2*m<shift h m i+v ∧ shift h m i+v<6*h-2*m := by
  have hi1 : i+1 ≤ m := by omega
  have hi2 : i+2≤m+1 := by omega
  have hmul : (i+1)*(i+2)≤m*(m+1) :=
    mul_le_mul hi1 hi2 (by omega) (by omega)
  have hn : 0 ≤ i*(i+1) := mul_nonneg hi (by omega)
  unfold shift
  constructor <;> nlinarith

/-- Different quartet blocks, ordered by i, have disjoint vertex intervals. -/
theorem shift_order (h m i j v w : ℤ) (hi : 0 ≤ i) (hij : i < j)
    (_hv : 0≤v) (hv' : v≤8*i+7) (hw : 0≤w) (_hw' : w≤8*j+7) :
    shift h m i+v<shift h m j+w := by
  have hi1 : i+1 ≤ j := by omega
  have hi2 : i+2≤j+1 := by omega
  have hmul : (i+1)*(i+2)≤j*(j+1) :=
    mul_le_mul hi1 hi2 (by omega) (by omega)
  unfold shift
  nlinarith

def blockIndex (h m j : ℤ) : ℤ := (j-(2*h-2*m))/2
def localIndex (h m j : ℤ) : ℤ := (j-(2*h-2*m))%2

theorem block_index_bounds (h m j : ℤ) (hj : 2*h-2*m≤j) (hjk : j<2*h) :
    0≤blockIndex h m j ∧ blockIndex h m j<m := by
  unfold blockIndex
  omega

theorem local_index_bounds (h m j : ℤ) : 0≤localIndex h m j ∧ localIndex h m j<2 := by
  unfold localIndex
  omega

theorem slot_reconstruct (h m j : ℤ) :
    j=2*h-2*m+2*blockIndex h m j+localIndex h m j := by
  unfold blockIndex localIndex
  omega

theorem block_local_inj (h m j l : ℤ)
    (hb : blockIndex h m j=blockIndex h m l) (hi : localIndex h m j=localIndex h m l) : j=l := by
  rw [slot_reconstruct h m j,hb,hi,←slot_reconstruct h m l]

theorem slot_from_block (h m i s : ℤ) (hs : 0≤s) (hs' : s<2) :
    blockIndex h m (2*h-2*m+2*i+s)=i ∧ localIndex h m (2*h-2*m+2*i+s)=s := by
  unfold blockIndex localIndex
  omega

/-- The two slots of each quartet exchange with each other. -/
def slotNext (h m j : ℤ) : ℤ := if localIndex h m j=0 then j+1 else j-1

theorem slot_next_block (h m j : ℤ) :
    blockIndex h m (slotNext h m j)=blockIndex h m j := by
  have hl := local_index_bounds h m j
  have hr := slot_reconstruct h m j
  unfold slotNext
  split <;> unfold blockIndex localIndex at * <;> omega

theorem slot_next_local (h m j : ℤ) :
    localIndex h m (slotNext h m j)=1-localIndex h m j := by
  have hl := local_index_bounds h m j
  have hr := slot_reconstruct h m j
  unfold slotNext
  split <;> unfold blockIndex localIndex at * <;> omega

theorem slot_next_bounds (h m j : ℤ) (hj : 2*h-2*m≤j) (hjk : j<2*h) :
    2*h-2*m≤slotNext h m j ∧ slotNext h m j<2*h := by
  have hb := block_index_bounds h m j hj hjk
  have hl := local_index_bounds h m j
  have hr := slot_reconstruct h m (slotNext h m j)
  rw [slot_next_block,slot_next_local] at hr
  omega

theorem slot_next_involutive (h m j : ℤ) : slotNext h m (slotNext h m j)=j := by
  apply block_local_inj h m
  · rw [slot_next_block,slot_next_block]
  · rw [slot_next_local,slot_next_local]
    omega

#print axioms shift_bounds
#print axioms shift_order
#print axioms block_index_bounds
#print axioms local_index_bounds
#print axioms slot_reconstruct
#print axioms block_local_inj
#print axioms slot_from_block
#print axioms slot_next_block
#print axioms slot_next_local
#print axioms slot_next_bounds
#print axioms slot_next_involutive
end MultiQuartetPacking
