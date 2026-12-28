/- SPDX-License-Identifier: MIT -/
import PrimaryCounts
import PrimarySelectionCapacity
import PrimarySelectedPools
namespace PrimaryAssemblyCounts
open Finset ThreeMClassCount PrimaryInventory PrimarySelected PrimaryRemaining PrimarySelectedPools PrimaryCounts

theorem nofive {r m:ℕ} (h:¬5∣m) : ¬5∣3^r*m := by
  intro hd
  have he:Nat.Prime 5:=by decide
  rcases he.dvd_mul.mp hd with hd|hd
  · exact (by decide : ¬5∣3) (he.dvd_of_dvd_pow hd)
  · exact h hd

theorem mixed_units {r m k:ℕ} {X:Finset ℕ}
    (hm:1<m) (ho:Odd m) (h3:¬3∣m)
    (hn:3*(3^r*m)=4*k+1)
    (hQ:4*(3^r*m)+4*Q (3^r*m)≤5*(3^r*m.totient)+4)
    (hX:X⊆host (n (3^r*m))) (hcard:X.card=k)
    (l g:ℕ) (hl:2*l+1≤Q (3^r*m))
    (hg:2*g≤(C (3^r*m) m).card+Q (3^r*m)) :
    l+g≤(U' (3^r*m) X).card := by
  let t:=3^r*m
  let H:=3^r*m.totient
  have hB:=B_count (r:=r) (by omega) ho h3
  have hC:=C_count (r:=r) hm ho
  have hB':(B' t X).card≤(B t).card:=card_le_card inter_subset_right
  have hD':(D' t X).card≤(D t).card:=card_le_card inter_subset_right
  have hc:=pool_cards hX
  rw [hcard] at hc
  have hD:=ThreeMInventory.div3_card t
  change (D t).card=t/2 at hD
  change (B t).card+H=t at hB
  change 2*(C t m).card+H+1=t at hC
  change 4*t+4*Q t≤5*H+4 at hQ
  change 3*t=4*k+1 at hn
  change l+g≤(U' t X).card
  change 2*l+1≤Q t at hl
  change 2*g≤(C t m).card+Q t at hg
  change (D' t X).card+(B' t X).card+(U' t X).card=k at hc
  omega

theorem mixed_residualB {r m k:ℕ} {X R:Finset ℕ}
    (hm:1<m) (ho:Odd m) (h3:¬3∣m)
    (hn:3*(3^r*m)=4*k+1)
    (hQ:4*(3^r*m)+4*Q (3^r*m)≤5*(3^r*m.totient)+4)
    (hX:X⊆host (n (3^r*m))) (hcard:X.card=k)
    (l g:ℕ) (hl:2*l+1≤Q (3^r*m)) (hR:R.card=2*l)
    (hg:g=cost (JC (3^r*m) m) (rem (3^r*m) X R)) (hU:l+g≤(U' (3^r*m) X).card) :
    (B' (3^r*m) X).card≤((JA (3^r*m) m).biUnion (rem (3^r*m) X R)).card+
        ((U' (3^r*m) X).card-l-g) := by
  let t:=3^r*m
  let H:=3^r*m.totient
  have hB:=B_count (r:=r) (by omega) ho h3
  have hC:=C_count (r:=r) hm ho
  have hB':(B' t X).card≤(B t).card:=card_le_card inter_subset_right
  have hC':(C' t m X).card≤(C t m).card:=card_le_card inter_subset_right
  have hc:=pool_cards hX
  rw [hcard] at hc
  have hlow:=rem_card_lower (m:=m) (t:=t) (Nat.mul_pos (Nat.pow_pos (by decide :0<3)) (by omega)) X R
  have hgC:=rem_C_cost_le (t:=t) (m:=m) X R
  change g=cost (JC t m) (rem t X R) at hg
  rw [←hg] at hgC
  change (B t).card+H=t at hB
  change 2*(C t m).card+H+1=t at hC
  change 4*t+4*Q t≤5*H+4 at hQ
  change 3*t=4*k+1 at hn
  change 2*l+1≤Q t at hl
  change l+g≤(U' t X).card at hU
  change (D' t X).card+(B' t X).card+(U' t X).card=k at hc
  change (B' t X).card≤((JA t m).biUnion (rem t X R)).card+((U' t X).card-l-g)
  omega

theorem pure_B_empty (r:ℕ):B (3^r*1)=∅:=by
  apply card_eq_zero.mp
  have h:=B_count (r:=r) (m:=1) (by decide) (by decide) (by decide)
  simp only [Nat.totient_one,Nat.mul_one] at h
  have he: (B (3^r*1)).card=(B (3^r)).card:=by simp
  omega

theorem pure_C_empty (r:ℕ):C (3^r*1) 1=∅:=by
  have he:JC (3^r*1) 1=∅:=by ext x;simp [JC]
  rw [C,he];simp

#print axioms mixed_units
#print axioms mixed_residualB
#print axioms pure_B_empty
#print axioms pure_C_empty
end PrimaryAssemblyCounts
