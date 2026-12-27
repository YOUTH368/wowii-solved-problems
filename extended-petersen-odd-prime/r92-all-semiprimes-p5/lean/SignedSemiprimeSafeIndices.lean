/- SPDX-License-Identifier: MIT -/
import CompositeOddPowerSafeIndices

namespace SignedSemiprimeSafeIndices
open Finset
open OddEPG

/-- Shifted rank rectangle above the special collision rank. -/
def shiftedIndex (p q j r : ℕ) : ℕ := p*(11*q/50+j)+r

theorem shifted_index_injective (p q : ℕ) (hp : 0 < p) :
    Set.InjOn (fun jr : ℕ×ℕ => shiftedIndex p q jr.1 jr.2) {jr | jr.2 < p} := by
  rintro ⟨j,r⟩ h1 ⟨j',r'⟩ h2 he
  change r < p at h1
  change r' < p at h2
  change p*(11*q/50+j)+r=p*(11*q/50+j')+r' at he
  have hm := congrArg (fun x : ℕ => x%p) he
  rw [add_comm (p*(11*q/50+j)) r,add_comm (p*(11*q/50+j')) r',
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hm
  subst r'
  have hmul : p*(11*q/50+j)=p*(11*q/50+j') := Nat.add_right_cancel he
  have hj := Nat.eq_of_mul_eq_mul_left hp hmul
  exact Prod.ext (Nat.add_left_cancel hj) rfl

/-- Candidate rectangular ranks. We discard at most two residues in each row
to avoid divisibility by the second prime. -/
def rectangle (p q : ℕ) : Finset (ℕ×ℕ) :=
  (range (q/200)) ×ˢ (Icc 1 (p/2))

def qBad (p q d : ℕ) : Finset (ℕ×ℕ) :=
  (rectangle p q).filter fun jr => q ∣ (2*shiftedIndex p q jr.1 jr.2-d)

def goodPairs (p q : ℕ) : Finset (ℕ×ℕ) :=
  rectangle p q \ (qBad p q 0 ∪ qBad p q 1)

def safeRanks (p q : ℕ) : Finset ℕ :=
  (goodPairs p q).image fun jr => shiftedIndex p q jr.1 jr.2

/-- At most one rank in the entire row has either adjacent length
divisible by q, since the combined interval of lengths is shorter than q. -/
theorem bad_row_union_unique (p q j r s d e : ℕ) (hpq : p < q)
    (hd : d ≤ 1) (he : e ≤ 1)
    (hr : r∈Icc 1 (p/2)) (hs : s∈Icc 1 (p/2))
    (hqr : q ∣ (2*shiftedIndex p q j r-d))
    (hqs : q ∣ (2*shiftedIndex p q j s-e)) : r=s := by
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
  obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs
  unfold shiftedIndex at hqr hqs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hdiv := Nat.dvd_sub hqs hqr
    have hpos : 0 < (2*(p*(11*q/50+j)+s)-e)-(2*(p*(11*q/50+j)+r)-d) := by omega
    have hltq : (2*(p*(11*q/50+j)+s)-e)-(2*(p*(11*q/50+j)+r)-d) < q := by omega
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hdiv)) hltq
  · have hdiv := Nat.dvd_sub hqr hqs
    have hpos : 0 < (2*(p*(11*q/50+j)+r)-d)-(2*(p*(11*q/50+j)+s)-e) := by omega
    have hltq : (2*(p*(11*q/50+j)+r)-d)-(2*(p*(11*q/50+j)+s)-e) < q := by omega
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hdiv)) hltq

theorem card_qBad_union_le (p q : ℕ) (hpq : p < q) :
    (qBad p q 0 ∪ qBad p q 1).card ≤ q/200 := by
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

theorem card_goodPairs_sharp_lower (p q : ℕ) (hpq : p < q) :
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

theorem card_safeRanks_sharp_lower (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    (q/200)*(p/2-1) ≤ (safeRanks p q).card := by
  unfold safeRanks
  rw [card_image_of_injOn]
  · exact card_goodPairs_sharp_lower p q hpq
  · intro x hx y hy
    have hx' := (mem_Icc.mp (mem_product.mp (mem_sdiff.mp hx).1).2).2
    have hy' := (mem_Icc.mp (mem_product.mp (mem_sdiff.mp hy).1).2).2
    exact shifted_index_injective p q hp (show x.2 < p by omega) (show y.2 < p by omega)

/-- Both bounds have integer coefficients to make the collision
and partner-band inequalities fully explicit. -/
theorem shifted_core_bounds (p q j r : ℕ) (hp : 5 ≤ p) (hq : 200 ≤ q)
    (hodd : p%2=1) (hj : j < q/200) (hr0 : 1 ≤ r) (hr : r ≤ p/2) :
    let i := shiftedIndex p q j r
    11*(p*q) ≤ 50*i+49*p ∧ 200*i ≤ 45*(p*q)+100*p ∧ ¬p ∣ (2*i-1) ∧ ¬p ∣ 2*i ∧ 4*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11) := by
  dsimp only
  let i := shiftedIndex p q j r
  let b := 11*q/50+j
  change 11*(p*q) ≤ 50*i+49*p ∧ 200*i ≤ 45*(p*q)+100*p ∧ ¬p ∣ (2*i-1) ∧ ¬p ∣ 2*i ∧ 4*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11)
  have hi : i=p*b+r := rfl
  have hqp : 200*p ≤ p*q := by simpa [mul_comm] using Nat.mul_le_mul_left p hq
  have hpq : 5*q ≤ p*q := Nat.mul_le_mul_right q hp
  have hlo : 11*q ≤ 50*b+49 := by dsimp [b]; omega
  have hhi : 200*b ≤ 45*q := by dsimp [b]; omega
  have h1 := Nat.mul_le_mul_left p hlo
  have h2 := Nat.mul_le_mul_left p hhi
  have hLow : 11*(p*q) ≤ 50*i+49*p := by
    calc
      11*(p*q)=p*(11*q) := by ring
      _ ≤ p*(50*b+49) := h1
      _=50*(p*b)+49*p := by ring
      _ ≤ 50*i+49*p := by rw [hi]; omega
  have hHigh : 200*i ≤ 45*(p*q)+100*p := by
    have hm : 200*(p*b) ≤ 45*(p*q) := by
      calc
        200*(p*b)=p*(200*b) := by ring
        _ ≤ p*(45*q) := h2
        _=45*(p*q) := by ring
    rw [hi]; omega
  have hmulsub : p*(q-11)=p*q-11*p := by rw [Nat.mul_sub_left_distrib]; congr 1; ring
  have hmid : 4*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11) := by rw [hmulsub]; omega
  have hr2 : 0 < 2*r ∧ 2*r < p := by omega
  have hr1 : 0 < 2*r-1 ∧ 2*r-1 < p := by omega
  have heven : 2*i=2*r+p*(2*b) := by rw [hi]; ring
  have hoddEq : 2*i-1=(2*r-1)+p*(2*b) := by rw [heven]; omega
  have hmEven : (2*i)%p=2*r := by rw [heven,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr2.2]
  have hmOdd : (2*i-1)%p=2*r-1 := by rw [hoddEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr1.2]
  refine ⟨hLow,hHigh,?_,?_,hmid⟩
  · intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  · intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega

/-- The shifted rectangle lies above the special index and its
collision rank in both odd-key cases. -/
theorem shifted_odd_allowed (p q k j r : ℕ) (hp : 5 ≤ p) (hq : 200 ≤ q)
    (hodd : p%2=1) (hkodd : k%2=1) (hn : 4*k+1=p*q)
    (hj : j < q/200) (hr0 : 1 ≤ r) (hr : r ≤ p/2) :
    let i := shiftedIndex p q j r
    1 ≤ i ∧ i ≤ k ∧ oddAllowed k (i:ℤ) := by
  dsimp only
  let i := shiftedIndex p q j r
  change 1 ≤ i ∧ i ≤ k ∧ oddAllowed k (i:ℤ)
  obtain ⟨hLow,hHigh,_,_,_,_⟩ := shifted_core_bounds p q j r hp hq hodd hj hr0 hr
  have hqp : 200*p ≤ p*q := by simpa [mul_comm] using Nat.mul_le_mul_left p hq
  have hpq : 5*q ≤ p*q := Nat.mul_le_mul_right q hp
  have hi : 2 ≤ i ∧ i ≤ k ∧ k+5 ≤ 3*i := by omega
  refine ⟨by omega,hi.2.1,?_⟩
  by_cases h3 : k%4=3
  · let s : ℤ := 3*((k:ℤ)+1)/4
    have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hs : 4*s=3*((k:ℤ)+1) := by dsimp [s]; omega
    have hiS : s < (i:ℤ) := by omega
    have hCollision : (k:ℤ)+2*s < 3*(i:ℤ) := by omega
    rw [oddAllowed,if_pos h3]
    change aAllowed k s i
    refine ⟨⟨by omega,by omega⟩,by omega,by omega,?_⟩
    rw [aRank,if_neg (by omega)]
    omega
  · have h1 : k%4=1 := by omega
    let s : ℤ := (3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hs : 4*s=3*(k:ℤ)+1 := by dsimp [s]; omega
    have hiS : s < (i:ℤ) := by omega
    have hCollision : (k:ℤ)+2*s+3 < 3*(i:ℤ) := by omega
    rw [oddAllowed,if_neg h3]
    change bAllowed k s i
    refine ⟨⟨by omega,by omega⟩,by omega,by omega,?_⟩
    rw [bRank,if_neg (by omega)]
    omega

theorem safeRanks_arithmetic (p q k : ℕ) (hp : 5 ≤ p) (hq : 200 ≤ q)
    (hodd : p%2=1) (hkodd : k%2=1) (hn : 4*k+1=p*q)
    (i : ℕ) (hi : i∈safeRanks p q) :
    1 ≤ i ∧ i ≤ k ∧ oddAllowed k (i:ℤ) ∧ ¬p ∣ (2*i-1) ∧ ¬p ∣ 2*i ∧ ¬q ∣ (2*i-1) ∧ ¬q ∣ 2*i ∧ 4*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11) := by
  obtain ⟨⟨j,r⟩,hgood,rfl⟩ := mem_image.mp hi
  obtain ⟨hrect,hbad⟩ := mem_sdiff.mp hgood
  obtain ⟨hj,hr⟩ := mem_product.mp hrect
  have hr' := mem_Icc.mp hr
  obtain ⟨hi1,hi2,ha⟩ := shifted_odd_allowed p q k j r hp hq hodd hkodd hn (mem_range.mp hj) hr'.1 hr'.2
  obtain ⟨_,_,hop,hep,hlo,hhi⟩ := shifted_core_bounds p q j r hp hq hodd (mem_range.mp hj) hr'.1 hr'.2
  refine ⟨hi1,hi2,ha,hop,hep,?_,?_,hlo,hhi⟩
  · intro h
    exact hbad (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hrect,h⟩)))
  · intro h
    exact hbad (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hrect,by simpa using h⟩)))

theorem safeRanks_even_arithmetic (p q h : ℕ) (hp : 5 ≤ p) (hq : 200 ≤ q)
    (hodd : p%2=1) (hn : 8*h+1=p*q)
    (i : ℕ) (hi : i∈safeRanks p q) :
    h < i ∧ i ≤ 2*h ∧ 4*h+1 ≤ 3*i ∧ ¬p ∣ (2*i-1) ∧ ¬p ∣ 2*i ∧ ¬q ∣ (2*i-1) ∧ ¬q ∣ 2*i ∧ 4*q < 2*(2*i-1) ∧ 2*(2*i) < p*(q-11) := by
  obtain ⟨⟨j,r⟩,hgood,rfl⟩ := mem_image.mp hi
  obtain ⟨hrect,hbad⟩ := mem_sdiff.mp hgood
  obtain ⟨hj,hr⟩ := mem_product.mp hrect
  have hr' := mem_Icc.mp hr
  obtain ⟨hLow,hHigh,hop,hep,hlo,hhi⟩ := shifted_core_bounds p q j r hp hq hodd (mem_range.mp hj) hr'.1 hr'.2
  have hqp : 200*p ≤ p*q := by simpa [mul_comm] using Nat.mul_le_mul_left p hq
  have hpq : 5*q ≤ p*q := Nat.mul_le_mul_right q hp
  simp only
  refine ⟨by omega,by omega,by omega,hop,hep,?_,?_,hlo,hhi⟩
  · intro h
    exact hbad (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hrect,h⟩)))
  · intro h
    exact hbad (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hrect,by simpa using h⟩)))

#print axioms shifted_index_injective
#print axioms bad_row_union_unique
#print axioms card_qBad_union_le
#print axioms card_goodPairs_sharp_lower
#print axioms card_safeRanks_sharp_lower
#print axioms shifted_core_bounds
#print axioms shifted_odd_allowed
#print axioms safeRanks_arithmetic
#print axioms safeRanks_even_arithmetic
end SignedSemiprimeSafeIndices
