/- SPDX-License-Identifier: MIT -/
import ActualGcdThreshold
import ExplicitLambda
namespace ExplicitGcdThreshold
open Finset SimpleGraph PrimeSupportCounts FoldedHost PrimeExtremal
open TutteBarrier FinalFoldedThreshold ActualGcdThreshold
noncomputable section

def arithmeticDeficit (P : Finset ℕ) (j : ℕ) : ℕ :=
  (prodP P / prodP (primePrefix P j))*((prodP (primePrefix P j)).totient-1)

def arithmeticValues (P : Finset ℕ) : Finset ℕ :=
  (Icc 1 P.card).image (arithmeticDeficit P)

theorem arithmeticValues_nonempty (P : Finset ℕ) (hP : P.Nonempty) :
    (arithmeticValues P).Nonempty :=
  ⟨arithmeticDeficit P 1,mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,card_pos.mpr hP⟩,rfl⟩⟩

def arithmeticLambda (P : Finset ℕ) (hP : P.Nonempty) : ℕ :=
  prodP P-(arithmeticValues P).min' (arithmeticValues_nonempty P hP)

theorem lambda_eq (P : Finset ℕ) (hp : ∀ p∈P,p.Prime ∧ 3≤p) (hP : P.Nonempty) :
    Lambda P hP=arithmeticLambda P hP := by
  have he (j : ℕ) : deficit P j=arithmeticDeficit P j := by
    rw [prefix_deficit_totient P (fun p h => (hp p h).1),arithmeticDeficit,
      prefix_product_quotient P (fun p h => (hp p h).1)]
  have hset : deficitValues P = arithmeticValues P := by
    unfold deficitValues arithmeticValues
    congr 1
    funext j
    exact he j
  rw [explicit_lambda P (fun p h => (hp p h).2) hP,arithmeticLambda]
  unfold minDeficit
  congr 1
  apply le_antisymm
  · exact min'_le _ _ (hset.symm ▸ min'_mem _ (arithmeticValues_nonempty P hP))
  · exact min'_le _ _ (hset ▸ min'_mem _ (deficitValues_nonempty P hP))

def threshold (P : Finset ℕ) (m : ℕ) (hP : P.Nonempty) : ℕ :=
  2*(m*arithmeticLambda P hP/4)

theorem universal_even {P : Finset ℕ} {m K : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 2^P.card+1 ≤ m)
    (hK : Even K) (hK0 : 0<K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m),X.ncard=K →
      ∃ M : ((gcdGraph P m).induce X).Subgraph,M.IsPerfectMatching) ↔
      threshold P m hPn≤K := by
  rw [actual_even_gcd hP hPn ho hm hK hK0 hKN,
    lambda_eq P (primes_odd hP ho) hPn,threshold]

theorem universal_odd {P : Finset ℕ} {m K : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 2^P.card+1 ≤ m)
    (hK : Odd K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m),X.ncard=K →
      ∃ u∈X,u∉gcdNonunits P m ∧
        ∃ M : ((gcdGraph P m).induce (X\{u})).Subgraph,M.IsPerfectMatching) ↔
      threshold P m hPn≤K-1 := by
  rw [actual_odd_gcd hP hPn ho hm hK hKN,
    lambda_eq P (primes_odd hP ho) hPn,threshold]

theorem exact_barrier {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 2^P.card+1 ≤ m) :
    (∀ W⊆gcdNonunits P m,barrier (gcdGraph P m) W≤threshold P m hPn) ∧
      ∃ W⊆gcdNonunits P m,barrier (gcdGraph P m) W=threshold P m hPn := by
  rw [← graph_eq hP,← nonunits_eq hP,threshold,← lambda_eq P (primes_odd hP ho) hPn]
  exact exact_barrier_actual (primes_odd hP ho) hPn ho (m_ge_three hPn hm) hm

#print axioms lambda_eq
#print axioms universal_even
#print axioms universal_odd
#print axioms exact_barrier
end
end ExplicitGcdThreshold
