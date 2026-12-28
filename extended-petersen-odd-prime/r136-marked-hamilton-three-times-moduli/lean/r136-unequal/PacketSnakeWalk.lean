/- SPDX-License-Identifier: MIT -/
import PacketSnake
namespace PacketSnake
def nxt (d q i:ℕ) : ℕ := if i+1=d*q then 0 else i+1

theorem snake_good (d q i:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hq:3 ≤ q) (hi:i<d*q) :
    Good d q (col d q i) (row d q i) (col d q (nxt d q i)) (row d q (nxt d q i)) := by
  have hdq : d<d*q:=by
    have :=Nat.mul_le_mul_left d (show 2≤q by omega)
    omega
  by_cases h:i<d
  · by_cases h':i+1<d
    · have hn : nxt d q i=i+1:=if_neg (by omega)
      rw [hn]
      simp only [col,row,if_pos h,if_pos h']
      unfold Good horizontalCut
      omega
    · have hi':i=d-1:=by omega
      have hn : nxt d q i=d:=by unfold nxt; rw [if_neg (by omega)];omega
      have hc:=coordinates_block d q 0 0 hq (by omega)
      simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero] at hc
      rw [hn,hc.1,hc.2]
      have hcol:col d q i=i:=if_pos h
      have hrow:row d q i=1:=if_pos h
      rw [hcol,hrow,hi']
      exact start_bridge d q hd ho hq
  · let j:ℕ:=(i-d)/(q-1)
    let r:ℕ:=(i-d)%(q-1)
    have hj:j<d:=jq_bound d q i hq hi (by omega)
    have hr:r<q-1:=Nat.mod_lt _ (by omega)
    have hrep : i=d+(q-1)*j+r:=by
      have hh:=Nat.mod_add_div (i-d) (q-1)
      change r+(q-1)*j=i-d at hh
      omega
    have hco:=coordinates_block d q j r hq hr
    rw [←hrep] at hco
    rw [hco.1,hco.2]
    by_cases hr':r+1<q-1
    · have hnext : i+1=d+(q-1)*j+(r+1):=by omega
      have hl : i+1<d*q:=by
        have hmul:=Nat.mul_le_mul_left (q-1) (show j+1≤d by omega)
        rw [Nat.mul_add,Nat.mul_one] at hmul
        have hprod:(q-1)*d=d*q-d:=by rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_one]
        omega
      rw [nxt,if_neg (by omega),hnext]
      have hh:=coordinates_block d q j (r+1) hq hr'
      rw [hh.1,hh.2]
      exact row_internal d q (d-1-j) r hq (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) hr'
    · have hre:r=q-2:=by omega
      by_cases hj':j+1<d
      · have hnext : i+1=d+(q-1)*(j+1)+0:=by
          rw [Nat.mul_add,Nat.mul_one]
          omega
        have hl : i+1<d*q:=by
          have hm:=Nat.mul_le_mul_left (q-1) (show j+2≤d by omega)
          rw [Nat.mul_add] at hm
          have hm' : (q-1)*2=2*(q-1):=Nat.mul_comm _ _
          rw [hm'] at hm
          have hp:(q-1)*d=d*q-d:=by rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_one]
          omega
        rw [nxt,if_neg (by omega),hnext]
        have hh:=coordinates_block d q (j+1) 0 hq (by omega)
        rw [hh.1,hh.2,hre,show d-1-(j+1)=d-1-j-1 by omega]
        exact row_bridge d q (d-1-j) hq (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) (by omega))
      · have hje:j=d-1:=by omega
        have hl : i+1=d*q:=by
          have hm:(q-1)*j+(q-1)=(q-1)*d:=by
            rw [←Nat.mul_succ]
            change (q-1)*(j+1)=(q-1)*d
            rw [show j+1=d by omega]
          have hp:(q-1)*d=d*q-d:=by rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_one]
          omega
        rw [nxt,if_pos hl,(start_coordinate d q (by omega)).1,(start_coordinate d q (by omega)).2,
          hre,show d-1-j=0 by omega]
        exact last_bridge d q hd hq

#print axioms snake_good
end PacketSnake
