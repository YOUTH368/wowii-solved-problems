import CompositeOrdinaryCriterion

namespace CompositeFourPrimeDischarge
open Finset CompositeSupportBridge CompositeOrdinaryCriterion CompositeReserveCompletion

/-- Any prime p≥5 outside the four smallest possibilities is at least 17. -/
theorem next_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hP : p ∉ P4) : 17 ≤ p := by
  by_contra! hh
  interval_cases p <;> norm_num [P4] at *

theorem small_prime_pairs {a b : ℕ} (_ha : a.Prime) (hb : b.Prime)
    (ha5 : 5 ≤ a) (hab : a < b) : 35 ≤ a*b := by
  have hb7 : 7 ≤ b := by
    by_contra! h
    have : b=6 := by omega
    subst b
    norm_num at hb
  exact Nat.mul_le_mul ha5 hb7

theorem small_prime_pairs_no5 {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (ha5 : 5 ≤ a) (han : a ≠ 5) (hab : a < b) : 77 ≤ a*b := by
  have ha7 : 7 ≤ a := by
    by_contra! h
    have : a=6 := by omega
    subst a
    norm_num at ha
  have hb11 : 11 ≤ b := by
    by_contra! h
    have hb8 : 8 ≤ b := by omega
    interval_cases b <;> norm_num at hb
  exact Nat.mul_le_mul ha7 hb11

theorem prime_ge7 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hne : p ≠ 5) : 7 ≤ p := by
  by_contra! h
  have heq : p=6 := by omega
  subst p
  norm_num at hp

theorem P4_card : P4.card=4 := by decide
theorem P4_reciprocal : ∑ p ∈ P4, (1:ℚ)/p = 1/5+1/7+1/11+1/13 := by
  norm_num [P4,Finset.sum_insert]

/-- At most four prime divisors ≥5, except for P4 itself, have reciprocal
sum strictly less than 1/2. Charge each missing small prime against at most
one replacement ≥17. -/
theorem reciprocal_sum_lt_half (P : Finset ℕ) (hcard : P.card ≤ 4)
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hne : P ≠ P4) :
    ∑ p ∈ P, (1:ℚ)/p < 1/2 := by
  let L := P ∩ P4
  let M := P4 \ L
  let B := P \ L
  have hLP : L ⊆ P := inter_subset_left
  have hL4 : L ⊆ P4 := inter_subset_right
  have hMcard : M.card+L.card=P4.card := card_sdiff_add_card_eq_card hL4
  have hBcard : B.card+L.card=P.card := card_sdiff_add_card_eq_card hLP
  have hP4 := P4_card
  have hBM : B.card ≤ M.card := by omega
  have hMpos : 1 ≤ M.card := by
    by_contra! hc
    have hLCard : L.card=P4.card := by omega
    have hEQ : L = P4 := eq_of_subset_of_card_le hL4 hLCard.ge
    have hsub : P4 ⊆ P := hEQ ▸ hLP
    exact hne ((eq_of_subset_of_card_le hsub (by rw [P4_card]; exact hcard)).symm)
  have hb17 : ∀ p ∈ B, 17 ≤ p := by
    intro p hp
    obtain ⟨hpP,hpL⟩ := mem_sdiff.mp hp
    have hno : p ∉ P4 := fun hm => hpL (mem_inter.mpr ⟨hpP,hm⟩)
    exact next_prime (hprime p hpP) (h5 p hpP) hno
  have hm13 : ∀ p ∈ M, 0 < p ∧ p ≤ 13 := by
    intro p hp
    have h := (mem_sdiff.mp hp).1
    simp only [P4,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have hBsum : ∑ p ∈ B,(1:ℚ)/p ≤ (B.card:ℚ)/17 := by
    calc
      _ ≤ ∑ p ∈ B,(1:ℚ)/17 := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb17 p hp)
      _ = _ := by simp [div_eq_mul_inv,nsmul_eq_mul]
  have hMsum : (M.card:ℚ)/13 ≤ ∑ p ∈ M,(1:ℚ)/p := by
    calc
      _ = ∑ p ∈ M,(1:ℚ)/13 := by simp [div_eq_mul_inv,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by exact_mod_cast (hm13 p hp).1) (by exact_mod_cast (hm13 p hp).2)
  have hPsum : (∑ p ∈ B,(1:ℚ)/p)+(∑ p ∈ L,(1:ℚ)/p)=∑ p ∈ P,(1:ℚ)/p := sum_sdiff hLP
  have h4sum : (∑ p ∈ M,(1:ℚ)/p)+(∑ p ∈ L,(1:ℚ)/p)=∑ p ∈ P4,(1:ℚ)/p := sum_sdiff hL4
  rw [P4_reciprocal] at h4sum
  have hbm : (B.card:ℚ) ≤ M.card := by exact_mod_cast hBM
  have hmpos : (1:ℚ) ≤ M.card := by exact_mod_cast hMpos
  linarith only [hPsum,h4sum,hBsum,hMsum,hbm,hmpos]

/-- Exact integer floor condition for total support incidence. -/
theorem ordinary_incidence_condition (P : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hcard : P.card ≤ 4) (hprime : ∀ p ∈ P, p.Prime)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hne : P ≠ P4) :
    ∑ p ∈ P, (2*k)/p < k := by
  have hrec := reciprocal_sum_lt_half P hcard hprime h5 hne
  have hcast : ((∑ p ∈ P,(2*k)/p : ℕ):ℚ) ≤ (2*(k:ℚ))*(∑ p ∈ P,(1:ℚ)/p) := by
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    have hh := @Nat.cast_div_le ℚ _ _ _ (2*k) p
    push_cast at hh
    simpa [div_eq_mul_inv,mul_assoc] using hh
  have hkq : (0:ℚ)<k := by exact_mod_cast hk
  have href := mul_lt_mul_of_pos_left hrec (show 0<2*(k:ℚ) by positivity)
  have hlt : ((∑ p ∈ P,(2*k)/p : ℕ):ℚ)<k := by linarith only [hcast,href]
  exact_mod_cast hlt

/-- At most three other primes give at most three distinct products. -/
theorem otherPairs_card_le_three (P : Finset ℕ) (p : ℕ)
    (hc : P.card ≤ 4) (hp : p ∈ P) : (otherPairs P p).card ≤ 3 := by
  have hh : (P.erase p).card ≤ 3 := by rw [card_erase_of_mem hp]; omega
  change (((P.erase p) ×ˢ (P.erase p)).filter (fun z => z.1 < z.2)).card ≤ 3
  rw [card_product_filter_lt]
  exact (Nat.choose_le_choose 2 hh).trans (by decide)

theorem floor_cap_from_products (P : Finset ℕ) (p k u v : ℕ)
    (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (hp : u ≤ p) (hcap : (otherPairs P p).card ≤ 3)
    (hprod : ∀ z ∈ otherPairs P p, v ≤ z.1*z.2)
    (hnum : (1:ℚ)/u+3/(v:ℚ) < 1/4) :
    2*((2*k)/p + ∑ z ∈ otherPairs P p, (2*k)/(z.1*z.2)) < k := by
  have hkq : (0:ℚ)<k := by exact_mod_cast hk
  have h0 : (((2*k)/p : ℕ):ℚ) ≤ (2*(k:ℚ))/u := by
    apply le_trans Nat.cast_div_le
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hu) (by exact_mod_cast hp)
  have hsum : ((∑ z ∈ otherPairs P p, (2*k)/(z.1*z.2) : ℕ):ℚ) ≤ 3*(2*(k:ℚ)/v) := by
    calc
      _ ≤ ∑ z ∈ otherPairs P p, (2*(k:ℚ))/v := by
        push_cast
        apply sum_le_sum
        intro z hz
        apply le_trans Nat.cast_div_le
        push_cast
        exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hv) (by exact_mod_cast hprod z hz)
      _ = ((otherPairs P p).card:ℚ)*(2*(k:ℚ)/v) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (by positivity)
  have ht := mul_lt_mul_of_pos_left hnum (show 0<4*(k:ℚ) by positivity)
  have ht' : 2*(2*(k:ℚ)/u+3*(2*(k:ℚ)/v)) < k := by
    rw [show 2*(2*(k:ℚ)/u+3*(2*(k:ℚ)/v)) = (4*(k:ℚ))*((1:ℚ)/u+3/v) by ring]
    linarith only [ht]
  have hgoal : (((2*((2*k)/p + ∑ z ∈ otherPairs P p,(2*k)/(z.1*z.2))) : ℕ):ℚ)<k := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    linarith only [h0,hsum,ht']
  exact_mod_cast hgoal

/-- The residual class frequency bound holds uniformly for all at most-four
prime sets ≥5, including the exceptional one. -/
theorem ordinary_cap_condition (P : Finset ℕ) (p k : ℕ) (hk : 0 < k)
    (hcard : P.card ≤ 4) (hprime : ∀ p ∈ P, p.Prime)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hp : p ∈ P) :
    2*((2*k)/p + ∑ z ∈ otherPairs P p,(2*k)/(z.1*z.2)) < k := by
  have hc := otherPairs_card_le_three P p hcard hp
  by_cases hpe : p=5
  · apply floor_cap_from_products P p k 5 77 hk (by decide) (by decide) (by omega) hc
    · intro z hz
      obtain ⟨hm,hlt⟩ := mem_filter.mp hz
      change z ∈ (P.erase p) ×ˢ (P.erase p) at hm
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      obtain ⟨han,haP⟩ := mem_erase.mp ha
      obtain ⟨_,hbP⟩ := mem_erase.mp hb
      exact small_prime_pairs_no5 (hprime _ haP) (hprime _ hbP)
        (h5 _ haP) (by simpa [hpe] using han) hlt
    · norm_num
  · apply floor_cap_from_products P p k 7 35 hk (by decide) (by decide)
      (prime_ge7 (hprime p hp) (h5 p hp) hpe) hc
    · intro z hz
      obtain ⟨hm,hlt⟩ := mem_filter.mp hz
      change z ∈ (P.erase p) ×ˢ (P.erase p) at hm
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      obtain ⟨_,haP⟩ := mem_erase.mp ha
      obtain ⟨_,hbP⟩ := mem_erase.mp hb
      exact small_prime_pairs (hprime _ haP) (hprime _ hbP) (h5 _ haP) hlt
    · norm_num

/-- The actual ordinary four-prime grouping theorem, no numerical cap
premises: all at-most-four prime support sets ≥5 other than P4. -/
theorem ordinary_four_prime_grouping (P X : Finset ℕ) (k : ℕ) (hk : X.card=k)
    (hkpos : 0 < k) (hX : X ⊆ Icc 1 (2*k))
    (hcard : P.card ≤ 4) (hprime : ∀ p ∈ P, p.Prime)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hne : P ≠ P4) :
    Grouping (support P) X (k%2) :=
  ordinary_grouping P X k hk hX hprime
    (ordinary_incidence_condition P k hkpos hcard hprime h5 hne)
    (fun p hp => ordinary_cap_condition P p k hkpos hcard hprime h5 hp)

#print axioms next_prime
#print axioms small_prime_pairs
#print axioms small_prime_pairs_no5
#print axioms prime_ge7
#print axioms P4_card
#print axioms P4_reciprocal
#print axioms reciprocal_sum_lt_half
#print axioms ordinary_incidence_condition
#print axioms otherPairs_card_le_three
#print axioms floor_cap_from_products
#print axioms ordinary_cap_condition
#print axioms ordinary_four_prime_grouping

end CompositeFourPrimeDischarge
