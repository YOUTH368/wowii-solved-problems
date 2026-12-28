/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace PacketSnake

def col (d q i:ℕ) : ℕ := if i < d then i else d-1-(i-d)/(q-1)
def rowAt (q c r:ℕ) : ℕ :=
  if c%2=0 then (if r=0 then 0 else q-r)
  else (if r=q-2 then 0 else r+2)
def row (d q i:ℕ) : ℕ := if i < d then 1 else rowAt q (col d q i) ((i-d)%(q-1))
def index (d q i:ℕ) : ℕ := col d q i+d*row d q i

theorem jq_bound (d q i:ℕ) (hq:3 ≤ q) (hi:i < d*q) (h:d ≤ i) :
    (i-d)/(q-1) < d := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem col_bound (d q i:ℕ) (hd:0 < d) (_hi:i < d*q) : col d q i < d := by
  unfold col
  split
  · assumption
  · exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)

theorem rowAt_bounds (q c r:ℕ) (hq:3 ≤ q) (hr:r < q-1) :
    rowAt q c r < q ∧ rowAt q c r≠1 := by
  unfold rowAt
  repeat' first | split | omega

theorem rowAt_inj (q c r s:ℕ) (hq:3 ≤ q) (hr:r < q-1) (hs:s < q-1)
    (he:rowAt q c r=rowAt q c s) : r=s := by
  unfold rowAt at he
  by_cases hc:c%2=0
  · simp only [if_pos hc] at he
    split at he <;> split at he <;> omega
  · simp only [if_neg hc] at he
    split at he <;> split at he <;> omega

theorem row_bound (d q i:ℕ) (hq:3 ≤ q) : row d q i < q := by
  unfold row
  split
  · omega
  · exact (rowAt_bounds q _ _ hq (Nat.mod_lt _ (by omega))).1

theorem coordinate_inj (d q i j:ℕ) (_hd:0 < d) (hq:3 ≤ q) (hi:i < d*q) (hj:j < d*q)
    (hc:col d q i=col d q j) (hr:row d q i=row d q j) : i=j := by
  by_cases hi':i < d <;> by_cases hj':j < d
  · simpa [col,hi',hj'] using hc
  · simp only [row,if_pos hi',if_neg hj'] at hr
    have hh:=rowAt_bounds q (col d q j) ((j-d)%(q-1)) hq (Nat.mod_lt _ (by omega))
    omega
  · simp only [row,if_neg hi',if_pos hj'] at hr
    have hh:=rowAt_bounds q (col d q i) ((i-d)%(q-1)) hq (Nat.mod_lt _ (by omega))
    omega
  · have hqi:=jq_bound d q i hq hi (by omega)
    have hqj:=jq_bound d q j hq hj (by omega)
    have hdiv:(i-d)/(q-1)=(j-d)/(q-1):=by
      simp only [col,if_neg hi',if_neg hj'] at hc
      omega
    simp only [row,if_neg hi',if_neg hj',hc] at hr
    have hmod:=rowAt_inj q (col d q j) ((i-d)%(q-1)) ((j-d)%(q-1)) hq
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hr
    have hi'':=Nat.mod_add_div (i-d) (q-1)
    have hj'':=Nat.mod_add_div (j-d) (q-1)
    rw [hmod,hdiv] at hi''
    omega

theorem index_bound (d q i:ℕ) (hd:0 < d) (hq:3 ≤ q) (hi:i < d*q) :
    index d q i < d*q := by
  have hc:=col_bound d q i hd hi
  have hr:=row_bound d q i hq
  have hm:=Nat.mul_le_mul_left d (show row d q i+1 ≤ q by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  unfold index
  omega

theorem index_inj (d q i j:ℕ) (hd:0 < d) (hq:3 ≤ q) (hi:i < d*q) (hj:j < d*q)
    (he:index d q i=index d q j) : i=j := by
  have hci:=col_bound d q i hd hi
  have hcj:=col_bound d q j hd hj
  have hc := congrArg (fun x:ℕ=>x%d) he
  have hr := congrArg (fun x:ℕ=>x/d) he
  simp only [index,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hci,Nat.mod_eq_of_lt hcj] at hc
  simp only [index,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hci,Nat.div_eq_of_lt hcj,Nat.zero_add] at hr
  exact coordinate_inj d q i j hd hq hi hj hc hr

-- Switch coordinates in a given packet, for the unit or vertical directions.
def horizontalCut (d c r:ℕ) : Prop :=
  c < d-1 ∧ (r=1 ∨ (r=0 ∧ c%2=0) ∨ (r=2 ∧ c%2=1))
def verticalCut (d c r:ℕ) : Prop :=
  (r=0 ∧ c < d-1) ∨ (r=1 ∧ 0 < c ∧ c < d)

def stepRow (q r:ℕ) : ℕ := if r+1=q then 0 else r+1

def Good (d q c r c' r':ℕ) : Prop :=
  (c'=c+1 ∧ r'=r ∧ horizontalCut d c r) ∨
  (c=c'+1 ∧ r'=r ∧ horizontalCut d c' r') ∨
  (c'=c ∧ r'=stepRow q r ∧ ¬verticalCut d c r) ∨
  (c'=c ∧ r=stepRow q r' ∧ ¬verticalCut d c' r')

theorem start_coordinate (d q:ℕ) (hd:0 < d) : col d q 0=0 ∧ row d q 0=1 := by simp [col,row,hd]

theorem coordinates_block (d q j r:ℕ) (_hq:3 ≤ q) (hr:r < q-1) :
    col d q (d+(q-1)*j+r)=d-1-j ∧
    row d q (d+(q-1)*j+r)=rowAt q (d-1-j) r := by
  have he:d+(q-1)*j+r-d=r+(q-1)*j:=by omega
  have hh:¬d+(q-1)*j+r < d:=by omega
  simp only [col,row,if_neg hh,he,Nat.add_mul_div_left _ _ (by omega : 0 < q-1),
    Nat.div_eq_of_lt hr,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,true_and]

set_option maxHeartbeats 2000000 in
theorem row_internal (d q c r:ℕ) (hq:3 ≤ q) (hc:c < d) (hr:r+1 < q-1) :
    Good d q c (rowAt q c r) c (rowAt q c (r+1)) := by
  unfold rowAt Good stepRow horizontalCut verticalCut
  repeat' first | split | omega

theorem row_bridge (d q c:ℕ) (hq:3 ≤ q) (hc:0 < c) (hcd:c < d) :
    Good d q c (rowAt q c (q-2)) (c-1) (rowAt q (c-1) 0) := by
  by_cases he:c%2=0
  · have hodd:(c-1)%2≠0:=by omega
    have h1:rowAt q c (q-2)=2:=by simp [rowAt,he,show q-2≠0 by omega];omega
    have h2:rowAt q (c-1) 0=2:=by simp [rowAt,hodd,show 0≠q-2 by omega]
    rw [h1,h2]
    exact Or.inr (Or.inl ⟨by omega,rfl,by unfold horizontalCut;omega⟩)
  · have heven:(c-1)%2=0:=by omega
    have h1:rowAt q c (q-2)=0:=by simp [rowAt,he]
    have h2:rowAt q (c-1) 0=0:=by simp [rowAt,heven]
    rw [h1,h2]
    exact Or.inr (Or.inl ⟨by omega,rfl,by unfold horizontalCut;omega⟩)

theorem start_bridge (d q:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hq:3 ≤ q) :
    Good d q (d-1) 1 (d-1) (rowAt q (d-1) 0) := by
  unfold rowAt Good stepRow horizontalCut verticalCut
  repeat' first | split | omega

theorem last_bridge (d q:ℕ) (hd:3 ≤ d) (hq:3 ≤ q) :
    Good d q 0 (rowAt q 0 (q-2)) 0 1 := by
  unfold rowAt Good stepRow horizontalCut verticalCut
  repeat' first | split | omega

#print axioms coordinate_inj
#print axioms index_bound
#print axioms index_inj
#print axioms coordinates_block
#print axioms row_internal
#print axioms row_bridge
#print axioms start_bridge
#print axioms last_bridge
end PacketSnake
