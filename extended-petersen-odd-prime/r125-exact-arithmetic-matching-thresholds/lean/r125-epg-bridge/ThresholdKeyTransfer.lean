/- SPDX-License-Identifier: MIT -/
import FoldedGrouping
import ActualMatchingKey
import ThresholdCorollaries
namespace ThresholdKeyTransfer
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG
open PrimeSupportCounts FoldedHost CompositeKeyedLayer
open ActualMatchingKey CompositeVariablePairGraph CompositeVariablePairCapacity

theorem keyed_of_threshold {P:Finset ℕ} {m k:ℕ}
    (hP:∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn:P.Nonempty)
    (hn:prodP P*m=4*k+1) (hm:2^P.card+1 ≤ m) (hk:0 < k)
    (ht:ExplicitGcdThreshold.threshold P m hPn ≤ k-k%2)
    (X:Finset ℕ) (hX:X⊆Icc 1 (2*k)) (hc:X.card=k)
    (key:ℕ→ZMod (4*k+1)) : KeyedLayer k X key := by
  have ho : Odd (prodP P*m):=⟨2*k,by omega⟩
  have he : vertices P m=Icc 1 (2*k) :=by
    unfold vertices
    rw [hn]
    congr 1
    omega
  have hG:=FoldedGrouping.coprime_of_threshold X (he.symm ▸ hX) hP hPn ho hm (hc.symm ▸ hk)
    (by rw [hc];exact ht)
  rw [hn] at hG
  exact keyed_layer_of_grouping k hk X hX hG key

theorem class1_of_threshold {P:Finset ℕ} {m k:ℕ} {R:Finset (ZMod (4*k+1))}
    (hP:∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn:P.Nonempty)
    (hn:prodP P*m=4*k+1) (hm:2^P.card+1 ≤ m) (hk:0 < k)
    (ht:ExplicitGcdThreshold.threshold P m hPn ≤ k-k%2)
    (K:ActualMatchingKey.Key k R) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  apply class1_of_local hk K
  intro b key
  exact keyed_of_threshold hP hPn hn hm hk ht _ (layerNat_subset K b) (layerNat_card K b) key

theorem class1_of_prefix_test {P:Finset ℕ} {m k:ℕ} {R:Finset (ZMod (4*k+1))}
    (hP:∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn:P.Nonempty)
    (hn:prodP P*m=4*k+1) (hm:2^P.card+1 ≤ m) (hm5:5 ≤ m) (hk:0 < k)
    (ht:∀ j∈Icc 1 P.card,prodP (PrimeExtremal.primePrefix P j) <
      2*((prodP (PrimeExtremal.primePrefix P j)).totient-1))
    (K:ActualMatchingKey.Key k R) :
    HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  have ho : Odd (prodP P*m):=⟨2*k,by omega⟩
  have hp:=ActualGcdThreshold.primes_odd hP ho
  have hL:=ThresholdCorollaries.lambda_even hp hPn ho (by omega)
  have hn' := ThresholdCorollaries.balanced_numeric (Nat.odd_mul.mp ho).1 hL hm5 hn
  have ht' := (ThresholdCorollaries.prefix_test P (fun p h=>(hp p h).1) hPn).mpr ht
  exact class1_of_threshold hP hPn hn hm hk (hn'.mpr ht') K

#print axioms keyed_of_threshold
#print axioms class1_of_threshold
#print axioms class1_of_prefix_test
end ThresholdKeyTransfer
