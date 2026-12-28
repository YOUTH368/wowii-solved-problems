/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace PacketPath

def band (d i:ℕ) := d-2-2*((i-3)/6)
def midVal (d i r:ℕ) : ℕ :=
  match r with
  | 0 => band d i
  | 1 => d+band d i
  | 2 => 2*d+band d i
  | 3 => 2*d+band d i-1
  | 4 => d+band d i-1
  | _ => band d i-1
def path (d i:ℕ) : ℕ :=
  if i=0 then 0 else if i=1 then d else if i=2 then d-1
  else if i=3*d-2 then 2*d-1 else if i=3*d-1 then 3*d-1
  else midVal d i ((i-3)%6)

-- Explicit inverse on the three residue bands.
def inv (d x:ℕ) : ℕ :=
  if x=0 then 0 else if x=d then 1 else if x=d-1 then 2
  else if x=2*d-1 then 3*d-2 else if x=3*d-1 then 3*d-1 else
    if x < d then
      if x%2=1 then 3+3*(d-2-x) else 8+3*(d-3-x)
    else if x < 2*d then
      if (x-d)%2=1 then 4+3*(d-2-(x-d)) else 7+3*(d-3-(x-d))
    else
      if (x-2*d)%2=1 then 5+3*(d-2-(x-2*d)) else 6+3*(d-3-(x-2*d))

theorem path_start (d:ℕ) : path d 0=0:=by simp [path]
theorem path_one (d:ℕ) : path d 1=d:=by simp [path]
theorem path_two (d:ℕ) : path d 2=d-1:=by simp [path]
theorem path_tail (d:ℕ) (hd:3 ≤ d) : path d (3*d-2)=2*d-1 := by
  unfold path
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
theorem path_end (d:ℕ) (hd:3 ≤ d) : path d (3*d-1)=3*d-1 := by
  unfold path
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
theorem path_mid (d i:ℕ) (hm:3 ≤ i) (hi:i<3*d-2) :
    path d i=midVal d i ((i-3)%6) := by
  unfold path
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
theorem modCases (i:ℕ):
    (i-3)%6=0 ∨ (i-3)%6=1 ∨ (i-3)%6=2 ∨ (i-3)%6=3 ∨ (i-3)%6=4 ∨ (i-3)%6=5 := by omega

set_option maxHeartbeats 2000000 in
theorem path_bounds (d i:ℕ) (hd:3 ≤ d) (_ho:d%2=1) (hi:i<3*d) :
    path d i<3*d := by
  by_cases h0:i=0
  · rw [h0,path_start];omega
  by_cases h1:i=1
  · rw [h1,path_one];omega
  by_cases h2:i=2
  · rw [h2,path_two];omega
  by_cases h3:i=3*d-2
  · rw [h3,path_tail d hd];omega
  by_cases h4:i=3*d-1
  · rw [h4,path_end d hd];omega
  rw [path_mid d i (by omega) (by omega)]
  rcases modCases i with h|h|h|h|h|h <;> rw [h] <;> simp only [midVal,band] <;> omega

#print axioms path_bounds
set_option maxHeartbeats 2000000 in
theorem inverse_path (d i:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hi:i<3*d) :
    inv d (path d i)=i := by
  by_cases h0:i=0
  · rw [h0,path_start];simp [inv]
  by_cases h1:i=1
  · rw [h1,path_one]
    unfold inv
    rw [if_neg (by omega),if_pos rfl]
  by_cases h2:i=2
  · rw [h2,path_two]
    unfold inv
    rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
  by_cases h3:i=3*d-2
  · rw [h3,path_tail d hd]
    unfold inv
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  by_cases h4:i=3*d-1
  · rw [h4,path_end d hd]
    unfold inv
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  rw [path_mid d i (by omega) (by omega)]
  rcases modCases i with h|h|h|h|h|h <;> rw [h] <;> simp only [midVal,band] <;>
    unfold inv
  all_goals rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · rw [if_pos (by omega),if_pos (by omega)]
    omega
  · rw [if_neg (by omega),if_pos (by omega),if_pos (by omega)]
    omega
  · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    omega
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    omega
  · rw [if_neg (by omega),if_pos (by omega),if_neg (by omega)]
    omega
  · rw [if_pos (by omega),if_neg (by omega)]
    omega

#print axioms inverse_path
theorem path_inj (d i j:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hi:i < 3*d) (hj:j < 3*d)
    (he:path d i=path d j) : i=j := by
  rw [←inverse_path d i hd ho hi,he,inverse_path d j hd ho hj]

def unitCut (d x:ℕ) : Prop :=
  (x < d-1 ∧ x%2=0) ∨ (d ≤ x ∧ x < 2*d-1) ∨ (2*d ≤ x ∧ x < 3*d-1 ∧ (x-2*d)%2=1)

def vertCut (d x:ℕ) : Prop := x < d-1 ∨ (d+1 ≤ x ∧ x < 2*d)

def good (d x y:ℕ) : Prop :=
  (y=x+1 ∧ ¬unitCut d x) ∨ (x=y+1 ∧ ¬unitCut d y) ∨
  (y=x+d ∧ vertCut d x) ∨ (x=y+d ∧ vertCut d y)

set_option maxHeartbeats 5000000 in
theorem path_edge (d i:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hi:i+1<3*d) :
    good d (path d i) (path d (i+1)) := by
  by_cases h0:i=0
  · rw [h0,show 0+1=1 by rfl,path_start,path_one]
    unfold good unitCut vertCut
    omega
  by_cases h1:i=1
  · rw [h1,show 1+1=2 by rfl,path_one,path_two]
    unfold good unitCut vertCut
    omega
  by_cases h2:i=2
  · rw [h2,show 2+1=3 by rfl,path_two,path_mid d 3 (by omega) (by omega)]
    simp only [midVal,band,show (3-3)%6=0 by rfl,show (3-3)/6=0 by rfl,Nat.mul_zero,Nat.sub_zero]
    unfold good unitCut vertCut
    omega
  by_cases h3:i=3*d-3
  · rw [path_mid d i (by omega) (by omega),show i+1=3*d-2 by omega,path_tail d hd]
    have hm:(i-3)%6=3:=by omega
    rw [hm]
    simp only [midVal,band]
    unfold good unitCut vertCut
    omega
  by_cases h4:i=3*d-2
  · rw [h4,show 3*d-2+1=3*d-1 by omega,path_tail d hd,path_end d hd]
    unfold good unitCut vertCut
    omega
  rw [path_mid d i (by omega) (by omega),path_mid d (i+1) (by omega) (by omega)]
  rcases modCases i with h|h|h|h|h|h
  · rw [h,show (i+1-3)%6=1 by omega]
    simp only [midVal,band]
    unfold good unitCut vertCut
    omega
  · rw [h,show (i+1-3)%6=2 by omega]
    simp only [midVal,band]
    unfold good unitCut vertCut
    omega
  · rw [h,show (i+1-3)%6=3 by omega]
    simp only [midVal,band]
    unfold good unitCut vertCut
    omega
  · rw [h,show (i+1-3)%6=4 by omega]
    simp only [midVal,band]
    unfold good unitCut vertCut
    omega
  · rw [h,show (i+1-3)%6=5 by omega]
    simp only [midVal,band]
    unfold good unitCut vertCut
    omega
  · rw [h,show (i+1-3)%6=0 by omega]
    simp only [midVal,band]
    unfold good unitCut vertCut
    omega

#print axioms path_start
#print axioms path_end
#print axioms path_inj
#print axioms path_edge
end PacketPath
