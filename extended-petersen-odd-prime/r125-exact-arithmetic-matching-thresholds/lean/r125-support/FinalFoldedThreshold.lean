/- SPDX-License-Identifier: MIT -/
import FoldedThresholdAssembly
import PrimeExtremal
namespace FinalFoldedThreshold
open Finset SimpleGraph PrimeSupportCounts FoldedHost FoldedHostCounts
open TutteBarrier FoldedThresholdAssembly PrimeExtremal
noncomputable section

theorem extremal_actual (P : Finset ℕ) (hp : ∀ p∈P,3≤p) (hP : P.Nonempty) :
    Extremal P (Lambda P hP) := by
  refine ⟨?_,?_,?_⟩
  · intro T hT
    exact (coeff_max P hp hP T hT).1
  · intro T hT he
    obtain ⟨j,hj,hjn,h⟩ := (coeff_max P hp hP T hT).2 he
    exact ⟨primePrefix P j,prefix_subset P j,prefix_nonempty_nat P hj hjn,h⟩
  · obtain ⟨j,hj,hjn,h⟩ := coeff_attained P hP
    exact ⟨primePrefix P j,prefix_subset P j,prefix_nonempty_nat P hj hjn,h⟩

theorem exact_barrier_actual {P : Finset ℕ} {m : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3≤p) (hP : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) (hm' : 2^P.card+1 ≤ m) :
    (∀ W⊆nonunits P m, barrier (graph P m) W≤2*(m*Lambda P hP/4)) ∧
    ∃ W⊆nonunits P m, barrier (graph P m) W=2*(m*Lambda P hP/4) :=
  exact_max (fun p h => (hp p h).1) ho hm hm' (extremal_actual P (fun p h => (hp p h).2) hP)

theorem even_actual {P : Finset ℕ} {m K : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3≤p) (hP : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) (hm' : 2^P.card+1 ≤ m)
    (hK : Even K) (hK0 : 0<K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m), X.ncard=K →
      ∃ M : ((graph P m).induce X).Subgraph, M.IsPerfectMatching) ↔
      2*(m*Lambda P hP/4)≤K :=
  universal_even_exact (fun p h => (hp p h).1) hP ho hm hm'
    (extremal_actual P (fun p h => (hp p h).2) hP) hK hK0 hKN

theorem odd_actual {P : Finset ℕ} {m K : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3≤p) (hP : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) (hm' : 2^P.card+1 ≤ m)
    (hK : Odd K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m), X.ncard=K →
      ∃ u∈X,u∉nonunits P m ∧
        ∃ M : ((graph P m).induce (X\{u})).Subgraph,M.IsPerfectMatching) ↔
      2*(m*Lambda P hP/4)≤K-1 :=
  universal_odd_exact (fun p h => (hp p h).1) hP ho hm hm'
    (extremal_actual P (fun p h => (hp p h).2) hP) hK hKN

#print axioms extremal_actual
#print axioms exact_barrier_actual
#print axioms even_actual
#print axioms odd_actual
end
end FinalFoldedThreshold
