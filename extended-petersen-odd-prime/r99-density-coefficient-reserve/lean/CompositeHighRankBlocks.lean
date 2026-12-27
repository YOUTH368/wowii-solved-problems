/- SPDX-License-Identifier: MIT -/
import CompositeScalarReserveFamily

namespace CompositeHighRankBlocks
open Finset

/-- Whole radical-period blocks in the high rank band, leaving one block
of boundary slack to guarantee strict high-rank inequalities. -/
def blockCount (D k : ℕ) : ℕ := k/(8*D)-1

def blockRank (D k : ℕ) (jr : ℕ×ℕ) : ℕ :=
  D*(k/D-blockCount D k+jr.1)+jr.2

def blockRanks (D k : ℕ) (R : Finset ℕ) : Finset ℕ :=
  ((range (blockCount D k)) ×ˢ R).image (blockRank D k)

theorem block_rank_inj (D k : ℕ) (_hD : 0<D) (R : Finset ℕ)
    (hR : ∀ r∈R,1≤r ∧ r≤D) :
    Set.InjOn (blockRank D k) ↑((range (blockCount D k)) ×ˢ R) := by
  rintro ⟨j,r⟩ hj ⟨l,s⟩ hl he
  have hr := hR r (mem_product.mp hj).2
  have hs := hR s (mem_product.mp hl).2
  change D*(k/D-blockCount D k+j)+r=D*(k/D-blockCount D k+l)+s at he
  have hje : j=l := by
    by_contra! hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh : (k/D-blockCount D k+j)+1≤k/D-blockCount D k+l := by omega
      have hm := Nat.mul_le_mul_left D hh
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · have hh : (k/D-blockCount D k+l)+1≤k/D-blockCount D k+j := by omega
      have hm := Nat.mul_le_mul_left D hh
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  subst l
  have hre : r=s := by omega
  subst s
  rfl

theorem blockRanks_card (D k : ℕ) (hD : 0<D) (R : Finset ℕ)
    (hR : ∀ r∈R,1≤r ∧ r≤D) :
    (blockRanks D k R).card=blockCount D k*R.card := by
  unfold blockRanks
  rw [card_image_of_injOn (block_rank_inj D k hD R hR),card_product,card_range]

theorem blockRank_high (D k j r : ℕ) (hD : 0<D) (hj : j<blockCount D k)
    (hr1 : 1≤r) (hr2 : r≤D) :
    1≤blockRank D k (j,r) ∧ blockRank D k (j,r)≤k ∧
      7*k<8*blockRank D k (j,r) := by
  let Q := k/D
  let L := blockCount D k
  have hL : L+1=k/(8*D) := by
    change j<L at hj
    unfold L blockCount
    unfold L blockCount at hj
    omega
  have hLQ : L≤Q := by
    unfold Q
    have h := Nat.div_le_div_left (a:=k) (by omega : D≤8*D) hD
    omega
  have hq : D*Q≤k := by simpa [Q,mul_comm] using Nat.div_mul_le_self k D
  have hq' : k<D*Q+D := by
    have hh := Nat.mod_add_div k D
    have hr := Nat.mod_lt k hD
    dsimp [Q]
    omega
  have hDL : 8*(D*L+D)≤k := by
    have h := Nat.div_mul_le_self k (8*D)
    rw [←hL,mul_comm (L+1),Nat.mul_add,Nat.mul_one] at h
    nlinarith
  have hI : Q-L+j+1≤Q := by omega
  have hm := Nat.mul_le_mul_left D hI
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hm
  have hsplit : D*(Q-L)+D*L=D*Q := by rw [←Nat.mul_add,Nat.sub_add_cancel hLQ]
  change 1 ≤ D*(Q-L+j)+r ∧ D*(Q-L+j)+r≤k ∧ 7*k<8*(D*(Q-L+j)+r)
  rw [Nat.mul_add]
  omega

#print axioms block_rank_inj
#print axioms blockRanks_card
#print axioms blockRank_high
end CompositeHighRankBlocks
