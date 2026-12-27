import CompositeReserveCompletion
import CompositeSupportBridge

namespace CompositeOrdinaryCriterion
open Finset CompositeReserveCompletion CompositeSupportBridge

theorem divisor_card_bound {X : Finset ℕ} {l : ℕ} (hX : X ⊆ Icc 1 l) (p : ℕ) :
    (X.filter (fun a => p ∣ a)).card ≤ l/p := by
  have hEq : Icc 1 l = Ioc 0 l := by ext x; simp [Nat.one_le_iff_ne_zero]
  rw [hEq] at hX
  rw [← Nat.Ioc_filter_dvd_card_eq_div l p]
  exact card_le_card (filter_subset_filter _ hX)

/-- Finite support incidence double count using actual divisor subsets. -/
theorem support_incidence_bound (P X : Finset ℕ) (l : ℕ) (hX : X ⊆ Icc 1 l) :
    ∑ a ∈ X, (support P a).card ≤ ∑ p ∈ P, l/p := by
  calc
    ∑ a ∈ X, (support P a).card =
        ∑ a ∈ X, ∑ p ∈ P, if p ∣ a then 1 else 0 := by
      apply sum_congr rfl
      intro a _
      simp only [support,card_eq_sum_ones,sum_filter]
    _ = ∑ p ∈ P, ∑ a ∈ X, if p ∣ a then 1 else 0 := sum_comm
    _ = ∑ p ∈ P, (X.filter (fun a => p ∣ a)).card := by
      apply sum_congr rfl
      intro p _
      simp only [card_eq_sum_ones,sum_filter]
    _ ≤ ∑ p ∈ P, l/p := sum_le_sum fun p _ => divisor_card_bound hX p

/-- Unit surplus from the exact support incidence bound, with no assumed
counts of units or multis. -/
theorem unit_surplus (P X : Finset ℕ) (l : ℕ) (hX : X ⊆ Icc 1 l)
    (hi : ∑ p ∈ P, l/p < X.card) :
    (multis (support P) X).card+1 ≤ (units (support P) X).card := by
  let U := units (support P) X
  let M := multis (support P) X
  have hu : U = X.filter (fun a => ¬ 0 < (support P a).card) := by
    ext a
    simp [U,units]
  have hcard : (X.filter (fun a => 0 < (support P a).card)).card + U.card = X.card := by
    rw [hu]; exact card_filter_add_card_filter_not (s:=X) _
  have hl : (X.filter (fun a => 0 < (support P a).card)).card + M.card ≤ ∑ a ∈ X, (support P a).card := by
    calc
      _ = ∑ a ∈ X, ((if 0 < (support P a).card then 1 else 0) +
          (if 2 ≤ (support P a).card then 1 else 0)) := by
        simp only [M,multis,card_eq_sum_ones,sum_filter,sum_add_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        split <;> split <;> omega
  have hbound := support_incidence_bound P X l hX
  change M.card+1≤U.card
  omega

def otherPairs (P : Finset ℕ) (p : ℕ) : Finset (ℕ × ℕ) :=
  ((P.erase p).product (P.erase p)).filter (fun z => z.1 < z.2)

/-- Concrete count cap for singleton p and all multis, from divisibility
by p or by two other distinct primes. -/
theorem singleton_multi_bound (P X : Finset ℕ) (l p : ℕ)
    (hX : X ⊆ Icc 1 l) (hp : ∀ q ∈ P, q.Prime) :
    (X.filter (fun a => support P a={p})).card + (multis (support P) X).card ≤
      l/p + ∑ z ∈ otherPairs P p, l/(z.1*z.2) := by
  let L := X.filter (fun a => support P a={p})
  let M := multis (support P) X
  let Z := X.filter (fun a => p ∣ a)
  let W := (otherPairs P p).biUnion (fun z => X.filter (fun a => z.1*z.2 ∣ a))
  have hd : Disjoint L M := by
    apply disjoint_left.mpr
    intro a ha hb
    have hL := (mem_filter.mp ha).2
    have hM := (mem_filter.mp hb).2
    rw [hL,card_singleton] at hM
    omega
  have hs : L∪M ⊆ Z∪W := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨haX,hL⟩ := mem_filter.mp ha
      have hmem : p ∈ support P a := by rw [hL]; simp
      exact mem_union_left W (mem_filter.mpr ⟨haX,(mem_filter.mp hmem).2⟩)
    · obtain ⟨haX,hM⟩ := mem_filter.mp ha
      by_cases hpd : p ∣ a
      · exact mem_union_left W (mem_filter.mpr ⟨haX,hpd⟩)
      · have hcard : 1 < (support P a).card := by omega
        obtain ⟨q,hq,r,hr,hqr⟩ := one_lt_card.mp hcard
        have hqP := (mem_filter.mp hq).1
        have hrP := (mem_filter.mp hr).1
        have hqd := (mem_filter.mp hq).2
        have hrd := (mem_filter.mp hr).2
        have hqne : q ≠ p := fun h => hpd (h ▸ hqd)
        have hrne : r ≠ p := fun h => hpd (h ▸ hrd)
        have hcop : q.Coprime r := (hp q hqP).coprime_iff_not_dvd.mpr (fun h =>
          hqr ((Nat.dvd_prime (hp r hrP)).mp h |>.resolve_left (hp q hqP).ne_one))
        have hprod : q*r ∣ a := hcop.mul_dvd_of_dvd_of_dvd hqd hrd
        apply mem_union_right Z
        apply mem_biUnion.mpr
        rcases lt_or_gt_of_ne hqr with hlt|hlt
        · refine ⟨(q,r),?_,mem_filter.mpr ⟨haX,hprod⟩⟩
          simp [otherPairs,hqP,hrP,hqne,hrne,hlt]
        · refine ⟨(r,q),?_,mem_filter.mpr ⟨haX,by simpa [mul_comm] using hprod⟩⟩
          simp [otherPairs,hqP,hrP,hqne,hrne,hlt]
  calc
    L.card+M.card = (L∪M).card := (card_union_of_disjoint hd).symm
    _ ≤ (Z∪W).card := card_le_card hs
    _ ≤ Z.card+W.card := card_union_le _ _
    _ ≤ l/p + ∑ z ∈ otherPairs P p, l/(z.1*z.2) := by
      exact Nat.add_le_add (divisor_card_bound hX p)
        (Finset.card_biUnion_le.trans (sum_le_sum (fun z _ => divisor_card_bound hX (z.1*z.2))))

/-- An unconditional finite grouping under directly checkable arithmetic
hypotheses on the prime set, independent of any supplied matching. -/
theorem ordinary_grouping (P X : Finset ℕ) (k : ℕ)
    (hk : X.card=k) (hX : X ⊆ Icc 1 (2*k)) (hp : ∀ p ∈ P, p.Prime)
    (hi : ∑ p ∈ P, (2*k)/p < k)
    (hcap : ∀ p ∈ P, 2*((2*k)/p + ∑ z ∈ otherPairs P p, (2*k)/(z.1*z.2)) < k) :
    Grouping (support P) X (k%2) := by
  have hu := unit_surplus P X (2*k) hX (by simpa [hk] using hi)
  let eps := k%2
  have hE : eps ≤ 1 := by dsimp [eps]; omega
  have hr : eps ≤ (units (support P) X).card := by omega
  have hrepair : (multis (support P) X).card-2*0 ≤ (units (support P) X).card-eps := by omega
  have hparity : ∃ t : ℕ, X.card=2*t+eps := by
    refine ⟨k/2,?_⟩
    dsimp [eps]
    omega
  have hcIn (p : ℕ) (hpP : p ∈ P) :
      2*((X.filter (fun a => support P a={p})).card + (multis (support P) X).card) ≤ X.card-eps := by
    have hb := singleton_multi_bound P X (2*k) p hX hp
    have hn := hcap p hpP
    omega
  have hc : ∀ p : ℕ, 2*((X.filter (fun a => support P a={p})).card +
      (multis (support P) X).card) ≤ X.card-eps := by
    intro p
    by_cases hpP : p ∈ P
    · exact hcIn p hpP
    · have hz : X.filter (fun a => support P a={p}) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have he := (mem_filter.mp ha).2
        have hm : p ∈ support P a := by rw [he]; simp
        exact hpP (mem_filter.mp hm).1
      rw [hz,card_empty,zero_add]
      by_cases hempty : P.Nonempty
      · obtain ⟨r,hrP⟩ := hempty
        have hh := hcIn r hrP
        omega
      · have hPe : P=∅ := not_nonempty_iff_eq_empty.mp hempty
        have hmz : multis (support P) X=∅ := by simp [multis,support,hPe]
        simp [hmz]
  let e : (∅ : Finset ℕ) ≃ (∅ : Finset ℕ) := Equiv.refl _
  exact complete_from_repair (support P) X ∅ ∅ eps 0 (empty_subset _) (empty_subset _)
    (disjoint_empty_left _) card_empty card_empty e (fun a => False.elim (notMem_empty _ a.property))
    hr hrepair hparity hc

#print axioms divisor_card_bound
#print axioms support_incidence_bound
#print axioms unit_surplus
#print axioms singleton_multi_bound
#print axioms ordinary_grouping

end CompositeOrdinaryCriterion
