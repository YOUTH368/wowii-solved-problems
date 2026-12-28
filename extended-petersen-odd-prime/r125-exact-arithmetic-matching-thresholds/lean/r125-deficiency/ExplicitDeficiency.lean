/- SPDX-License-Identifier: MIT -/
import ActualDeficiency
import ExplicitGcdThreshold
namespace ExplicitDeficiency
open Finset SimpleGraph FoldedHost PrimeSupportCounts PrimeExtremal
open FoldedThresholdAssembly ActualGcdThreshold ExplicitGcdThreshold ActualDeficiency
noncomputable section

def nonunitCount (P : Finset ℕ) (m : ℕ) : ℕ :=
  prodP P*m/2 - m*(prodP P).totient/2

theorem nonunit_count {P : Finset ℕ} {m : ℕ}
    (hp : ∀ p∈P,p.Prime) (hP : P.Nonempty) (ho : Odd (prodP P*m)) :
    (nonunits P m).ncard=nonunitCount P m := by
  have hu : (nonunits P m)ᶜ = fiber (P:=P) (m:=m) ∅ := by
    ext x
    change ¬(typ x).Nonempty ↔ typ x=∅
    exact not_nonempty_iff_eq_empty
  have hcard := fiber_count (m:=m) hp (show (∅ : Finset ℕ)⊆P by simp) ho
  have hne : (∅ : Finset ℕ)≠P := (nonempty_iff_ne_empty.mp hP).symm
  rw [if_neg hne,Nat.sub_zero,weight,sdiff_empty,← prod_totient hp] at hcard
  have hc := Set.ncard_add_ncard_compl (nonunits P m)
  rw [hu,card_host] at hc
  unfold nonunitCount
  omega

theorem literal_worst_defect {P : Finset ℕ} {m K : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 2^P.card+1 ≤ m)
    (hK : Even K) (hBK : nonunitCount P m<K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m), X.ncard=K →
      defect ((gcdGraph P m).induce X)≤threshold P m hPn-K) ∧
    (∃ X : Set (V P m), X.ncard=K ∧
      defect ((gcdGraph P m).induce X)=threshold P m hPn-K) := by
  rw [← graph_eq hP,threshold,← lambda_eq P (primes_odd hP ho) hPn]
  apply folded_worst_defect (primes_odd hP ho) hPn ho (m_ge_three hPn hm) hm hK _ hKN
  rwa [nonunit_count (fun p hp => (primes_odd hP ho p hp).1) hPn ho]

#print axioms nonunit_count
#print axioms literal_worst_defect
end
end ExplicitDeficiency
