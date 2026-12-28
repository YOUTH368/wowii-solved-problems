/- SPDX-License-Identifier: MIT -/
import FinalFoldedThreshold
namespace ActualGcdThreshold
open Finset SimpleGraph PrimeSupportCounts FoldedHost PrimeExtremal
open TutteBarrier FinalFoldedThreshold
noncomputable section

def gcdGraph (P : Finset ℕ) (m : ℕ) : SimpleGraph (V P m) where
  Adj x y := x≠y ∧ (prodP P*m).gcd (x.val.gcd y.val)=1
  symm := ⟨fun x y h => ⟨h.1.symm,by rw [Nat.gcd_comm y.val x.val]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def gcdNonunits (P : Finset ℕ) (m : ℕ) : Set (V P m) :=
  {x | ¬(prodP P*m).Coprime x.val}

theorem graph_eq {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) : graph P m=gcdGraph P m := by
  ext x y
  exact adj_actual hP x y

theorem nonunits_eq {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) : nonunits P m=gcdNonunits P m := by
  ext x
  have h := CompositeSupportBridge.coprime_iff_empty P (a:=x.val) hP
  change (support P x.val).Nonempty ↔ ¬(prodP P*m).Coprime x.val
  rw [h]
  exact nonempty_iff_ne_empty

theorem primes_odd {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (ho : Odd (prodP P*m)) :
    ∀ p∈P,p.Prime ∧ 3≤p := by
  intro p hp
  obtain ⟨h,d⟩ := (hP p).mp hp
  refine ⟨h,?_⟩
  have h2 := h.two_le
  by_contra! hn
  have he : p=2 := by omega
  rw [he] at d
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr d)

theorem m_ge_three {P : Finset ℕ} {m : ℕ} (hP : P.Nonempty) (hm : 2^P.card+1 ≤ m) :
    3 ≤ m := by
  have h1 : 1 ≤ P.card := card_pos.mpr hP
  have h2 : 2^1 ≤ 2^P.card := Nat.pow_le_pow_right (by decide) h1
  omega

theorem actual_even_gcd {P : Finset ℕ} {m K : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 2^P.card+1 ≤ m)
    (hK : Even K) (hK0 : 0<K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m),X.ncard=K →
      ∃ M : ((gcdGraph P m).induce X).Subgraph,M.IsPerfectMatching) ↔
      2*(m*Lambda P hPn/4)≤K := by
  rw [← graph_eq hP]
  exact even_actual (primes_odd hP ho) hPn ho (m_ge_three hPn hm) hm hK hK0 hKN

theorem actual_odd_gcd {P : Finset ℕ} {m K : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 2^P.card+1 ≤ m)
    (hK : Odd K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m),X.ncard=K →
      ∃ u∈X,u∉gcdNonunits P m ∧
        ∃ M : ((gcdGraph P m).induce (X\{u})).Subgraph,M.IsPerfectMatching) ↔
      2*(m*Lambda P hPn/4)≤K-1 := by
  rw [← graph_eq hP,← nonunits_eq hP]
  exact odd_actual (primes_odd hP ho) hPn ho (m_ge_three hPn hm) hm hK hKN

#print axioms graph_eq
#print axioms nonunits_eq
#print axioms primes_odd
#print axioms m_ge_three
#print axioms actual_even_gcd
#print axioms actual_odd_gcd
end
end ActualGcdThreshold
