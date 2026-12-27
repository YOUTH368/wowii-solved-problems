import CompositeModulusFactor
import CompositeFourPrimeDischarge

namespace CompositeFourPrimeGrouping
open Finset CompositeSupportBridge CompositeModulusFactor CompositeFourPrimeDischarge CompositeReserveCompletion

/-- All size-k subsets of folded lengths at moduli n=4k+1 whose distinct
prime divisors are at most four, all at least five. No matching, count,
or numerical-cap premises. -/
theorem four_prime_support_grouping (P X : Finset ℕ) (k : ℕ)
    (hkpos : 0<k) (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hcard : P.card≤4)
    (hP : ∀ p, p∈P ↔ p.Prime ∧ p∣(4*k+1))
    (h5 : ∀ p∈P, 5≤p) :
    Grouping (support P) X (k%2) := by
  by_cases hp : P=P4
  · subst P
    exact exceptional_grouping_actual k X hX hk hP
  · exact ordinary_four_prime_grouping P X k hk hkpos hX hcard
      (fun p hp => ((hP p).mp hp).1) h5 hp

/-- Actual reserve and compatible pairing of all other lengths. -/
theorem four_prime_coprime_grouping (P X : Finset ℕ) (k : ℕ)
    (hkpos : 0<k) (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hcard : P.card≤4)
    (hP : ∀ p, p∈P ↔ p.Prime ∧ p∣(4*k+1))
    (h5 : ∀ p∈P, 5≤p) :
    ∃ R A B : Finset ℕ, R⊆X ∧ R.card=k%2 ∧
      (∀ a∈R, (4*k+1).Coprime a) ∧ A∪B=X\R ∧ Disjoint A B ∧
      ∃ e : A≃B, ∀ a : A, (4*k+1).gcd (a.val.gcd (e a).val)=1 := by
  obtain ⟨R,hR,hRc,hUnit,A,B,hAB,hdis,e,he⟩ :=
    four_prime_support_grouping P X k hkpos hk hX hcard hP h5
  exact ⟨R,A,B,hR,hRc,fun a ha => (coprime_iff_empty P hP).mpr (hUnit a ha),
    hAB,hdis,e,fun a => (gcd_eq_one_iff_disjoint P hP).mpr (he a)⟩

/-- Canonical prime-factor-set form: the arithmetic hypothesis is
expressed directly on the modulus, not an externally supplied set. -/
theorem four_prime_grouping_canonical (X : Finset ℕ) (k : ℕ)
    (hkpos : 0<k) (hk : X.card=k) (hX : X⊆Icc 1 (2*k))
    (hcard : (4*k+1).primeFactors.card≤4)
    (h5 : ∀ p∈(4*k+1).primeFactors, 5≤p) :
    ∃ R A B : Finset ℕ, R⊆X ∧ R.card=k%2 ∧
      (∀ a∈R, (4*k+1).Coprime a) ∧ A∪B=X \ R ∧ Disjoint A B ∧
      ∃ e : A≃B, ∀ a : A, (4*k+1).gcd (a.val.gcd (e a).val)=1 := by
  have hne : 4*k+1≠0 := by omega
  exact four_prime_coprime_grouping (4*k+1).primeFactors X k hkpos hk hX hcard
    (fun _ => Nat.mem_primeFactors_of_ne_zero hne) h5

#print axioms four_prime_grouping_canonical
#print axioms four_prime_support_grouping
#print axioms four_prime_coprime_grouping
end CompositeFourPrimeGrouping
