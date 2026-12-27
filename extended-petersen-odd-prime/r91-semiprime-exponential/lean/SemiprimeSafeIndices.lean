/- SPDX-License-Identifier: MIT -/
import CompositePowerSafeIndices
import CompositeOddPowerSafeIndices

namespace SemiprimeSafeIndices
open Finset
open CompositeOddPowerSafeIndices CompositePowerSafeIndices

/-- Candidate rectangular ranks. We discard at most two residues in each row
to avoid divisibility by the second prime. -/
def rectangle (p q : ℕ) : Finset (ℕ×ℕ) :=
  (range (q/200)) ×ˢ (Icc 1 (p/2))

def qBad (p q d : ℕ) : Finset (ℕ×ℕ) :=
  (rectangle p q).filter fun jr => q ∣ (2*oddPowerSafeIndex p q jr.1 jr.2-d)

def goodPairs (p q : ℕ) : Finset (ℕ×ℕ) :=
  rectangle p q \ (qBad p q 0 ∪ qBad p q 1)

def safeRanks (p q : ℕ) : Finset ℕ :=
  (goodPairs p q).image fun jr => oddPowerSafeIndex p q jr.1 jr.2

/-- At most one rank in the entire row has either adjacent length
divisible by q, since the combined interval of lengths is shorter than q. -/
theorem bad_row_union_unique (p q j r s d e : ℕ) (hpq : p<q)
    (hd : d≤1) (he : e≤1)
    (hr : r∈Icc 1 (p/2)) (hs : s∈Icc 1 (p/2))
    (hqr : q ∣ (2*oddPowerSafeIndex p q j r-d))
    (hqs : q ∣ (2*oddPowerSafeIndex p q j s-e)) : r=s := by
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
  obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs
  unfold oddPowerSafeIndex at hqr hqs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hdiv := Nat.dvd_sub hqs hqr
    have hpos : 0<(2*(p*(q/5+j)+s)-e)-(2*(p*(q/5+j)+r)-d) := by omega
    have hltq : (2*(p*(q/5+j)+s)-e)-(2*(p*(q/5+j)+r)-d)<q := by omega
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hdiv)) hltq
  · have hdiv := Nat.dvd_sub hqr hqs
    have hpos : 0<(2*(p*(q/5+j)+r)-d)-(2*(p*(q/5+j)+s)-e) := by omega
    have hltq : (2*(p*(q/5+j)+r)-d)-(2*(p*(q/5+j)+s)-e)<q := by omega
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hdiv)) hltq

theorem card_qBad_union_le (p q : ℕ) (hpq : p<q) :
    (qBad p q 0 ∪ qBad p q 1).card≤q/200 := by
  rw [←card_range (q/200)]
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_product.mp (mem_filter.mp h).1).1
    · exact (mem_product.mp (mem_filter.mp h).1).1
  · rintro ⟨j,r⟩ hr ⟨j',s⟩ hs he
    change j=j' at he
    subst j'
    rcases mem_union.mp hr with h1|h1 <;> rcases mem_union.mp hs with h2|h2 <;>
      exact Prod.ext rfl (bad_row_union_unique p q j r s _ _ hpq (by omega) (by omega)
        (mem_product.mp (mem_filter.mp h1).1).2 (mem_product.mp (mem_filter.mp h2).1).2
        (mem_filter.mp h1).2 (mem_filter.mp h2).2)

theorem card_goodPairs_sharp_lower (p q : ℕ) (hpq : p<q) :
    (q/200)*(p/2-1) ≤ (goodPairs p q).card := by
  have hsub : qBad p q 0 ∪ qBad p q 1 ⊆ rectangle p q := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hsum := card_sdiff_add_card_eq_card hsub
  have hbad := card_qBad_union_le p q hpq
  have hrect : (rectangle p q).card=(q/200)*(p/2) := by
    simp [rectangle,card_product,Nat.card_Icc]
  change (goodPairs p q).card+(qBad p q 0 ∪ qBad p q 1).card=(rectangle p q).card at hsum
  rw [hrect] at hsum
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

theorem card_safeRanks_sharp_lower (p q : ℕ) (hp : 0<p) (hpq : p<q) :
    (q/200)*(p/2-1) ≤ (safeRanks p q).card := by
  unfold safeRanks
  rw [card_image_of_injOn]
  · exact card_goodPairs_sharp_lower p q hpq
  · intro x hx y hy
    have hx' := (mem_Icc.mp (mem_product.mp (mem_sdiff.mp hx).1).2).2
    have hy' := (mem_Icc.mp (mem_product.mp (mem_sdiff.mp hy).1).2).2
    exact odd_power_safe_index_injective p q hp (show x.2<p by omega) (show y.2<p by omega)

theorem safeRanks_middle (p q j r : ℕ) (hp : 7≤p) (hq : 200≤q)
    (hj : j<q/200) (hr0 : 1≤r) (hr : r≤p/2) :
    let i := oddPowerSafeIndex p q j r
    5*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11) := by
  dsimp only
  let i := oddPowerSafeIndex p q j r
  let b := q/5+j
  change 5*q<2*(2*i-1) ∧ 2*(2*i)<p*(q-11)
  have hi : i=p*b+r := rfl
  have hqp : 200*p≤p*q := by simpa [mul_comm] using Nat.mul_le_mul_left p hq
  have hpq : 7*q≤p*q := Nat.mul_le_mul_right q hp
  have hlo : q≤5*b+4 := by dsimp [b]; omega
  have hhi : 200*b≤41*q := by dsimp [b]; omega
  have h1 := Nat.mul_le_mul_left p hlo
  have h2 := Nat.mul_le_mul_left p hhi
  have hLow : p*q≤5*i+4*p := by
    calc
      _≤p*(5*b+4) := h1
      _=5*(p*b)+4*p := by ring
      _≤5*i+4*p := by rw [hi]; omega
  have hHigh : 200*i≤41*(p*q)+100*p := by
    have hm : 200*(p*b)≤41*(p*q) := by
      calc
        _=p*(200*b) := by ring
        _≤p*(41*q) := h2
        _=41*(p*q) := by ring
    rw [hi]; omega
  have hmulsub : p*(q-11)=p*q-11*p := by rw [Nat.mul_sub_left_distrib]; congr 1; ring
  rw [hmulsub]
  omega

/-- Every retained rank avoids both prime factors and the low and high
partner bands. The admissibility lemma for the odd key is inherited. -/
theorem safeRanks_arithmetic (p q k : ℕ) (hp : 7≤p) (hq : 200≤q)
    (hodd : p%2=1) (hkodd : k%2=1) (hn : 4*k+1=p*q)
    (i : ℕ) (hi : i∈safeRanks p q) :
    1 ≤ i ∧ i ≤ k ∧ OddEPG.oddAllowed k (i:ℤ) ∧
    ¬ (p ∣ (2*i-1)) ∧ ¬ (p ∣ 2*i) ∧ ¬ (q ∣ (2*i-1)) ∧ ¬ (q ∣ 2*i) ∧
    5*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11) := by
  obtain ⟨⟨j,r⟩,hgood,rfl⟩ := mem_image.mp hi
  obtain ⟨hrect,hbad⟩ := mem_sdiff.mp hgood
  obtain ⟨hj,hr⟩ := mem_product.mp hrect
  have hR := mem_Icc.mp hr
  have h0 := odd_power_safe_index_arithmetic p q k j r (by omega) hq hodd hkodd hn (mem_range.mp hj) hR.1 hR.2
  have hm := safeRanks_middle p q j r hp hq (mem_range.mp hj) hR.1 hR.2
  obtain ⟨hA,hB,hC,hD,hE,_⟩ := h0
  refine ⟨hA,hB,hC,hD,hE,?_,?_,hm⟩
  · intro h
    apply hbad
    apply mem_union.mpr
    exact Or.inr (mem_filter.mpr ⟨hrect,h⟩)
  · intro h
    apply hbad
    apply mem_union.mpr
    exact Or.inl (mem_filter.mpr ⟨hrect,by simpa using h⟩)

theorem safeRanks_even_arithmetic (p q h : ℕ) (hp : 7≤p) (hq : 200≤q)
    (hodd : p%2=1) (hn : 8*h+1=p*q)
    (i : ℕ) (hi : i∈safeRanks p q) :
    h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i ∧
    ¬ (p ∣ (2*i-1)) ∧ ¬ (p ∣ 2*i) ∧ ¬ (q ∣ (2*i-1)) ∧ ¬ (q ∣ 2*i) ∧
    5*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11) := by
  obtain ⟨⟨j,r⟩,hgood,rfl⟩ := mem_image.mp hi
  obtain ⟨hrect,hbad⟩ := mem_sdiff.mp hgood
  obtain ⟨hj,hr⟩ := mem_product.mp hrect
  have hR := mem_Icc.mp hr
  have hj0 := mem_range.mp hj
  have h0 := power_safe_index_arithmetic p q h j r (by omega) (by omega) hodd hn (by omega : j<q/100) hR.1 hR.2
  have hm := safeRanks_middle p q j r hp hq hj0 hR.1 hR.2
  obtain ⟨hA,hB,hC,hD,hE,_⟩ := h0
  refine ⟨hA,hB,hC,hD,hE,?_,?_,hm⟩
  · intro h
    exact hbad (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hrect,h⟩)))
  · intro h
    exact hbad (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hrect,by simpa using h⟩)))

#print axioms bad_row_union_unique
#print axioms card_qBad_union_le
#print axioms card_goodPairs_sharp_lower
#print axioms card_safeRanks_sharp_lower
#print axioms safeRanks_middle
#print axioms safeRanks_arithmetic
#print axioms safeRanks_even_arithmetic
end SemiprimeSafeIndices
