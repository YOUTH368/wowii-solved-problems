/- SPDX-License-Identifier: MIT -/
import ExplicitGcdThreshold
import Mathlib.Analysis.SpecificLimits.Basic
namespace ThresholdCorollaries
open Finset SimpleGraph PrimeSupportCounts FoldedHost PrimeExtremal
open ExplicitGcdThreshold ActualGcdThreshold
open Filter Topology
noncomputable section

theorem scaled_floor_limit (a d : ℕ) (hd : 0<d) :
    Tendsto (fun m : ℕ => ((m*a/d : ℕ):ℝ)/(m:ℝ)) atTop
      (𝓝 ((a:ℝ)/(d:ℝ))) := by
  have h0 : ∀ᶠ m : ℕ in atTop, 0≤((m*a%d:ℕ):ℝ) := Eventually.of_forall (fun _ => by positivity)
  have h1 : ∀ᶠ m : ℕ in atTop, ((m*a%d:ℕ):ℝ)≤(d:ℝ) :=
    Eventually.of_forall (fun m => by exact_mod_cast (Nat.mod_lt (m*a) hd).le)
  have hr : Tendsto (fun m : ℕ => ((m*a%d:ℕ):ℝ)/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero h0 h1 tendsto_natCast_atTop_atTop
  have hh := ((tendsto_const_nhds (x:=(a:ℝ))).sub hr).div_const (d:ℝ)
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have hmod := Nat.mod_add_div (m*a) d
  have hcast : ((m*a%d:ℕ):ℝ)+(d:ℝ)*((m*a/d:ℕ):ℝ)=(m:ℝ)*(a:ℝ) := by exact_mod_cast hmod
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  field_simp
  linarith

/-- The exact density converges along all natural multipliers, hence also
along the odd multipliers having the prescribed radical. -/
theorem density_limit {P : Finset ℕ} (hp : ∀ p∈P,p.Prime) (hP : P.Nonempty) :
    Tendsto (fun m : ℕ => (threshold P m hP:ℝ)/((prodP P*m/2:ℕ):ℝ)) atTop
      (𝓝 ((arithmeticLambda P hP:ℝ)/(prodP P:ℝ))) := by
  have ha := scaled_floor_limit (arithmeticLambda P hP) 4 (by decide)
  have hd := scaled_floor_limit (prodP P) 2 (by decide)
  have hd' : (prodP P:ℝ)/2 ≠ 0 := by
    have hh : (0:ℝ)<prodP P := by exact_mod_cast prod_pos hp
    positivity
  have ht := (ha.const_mul (2:ℝ)).div hd hd'
  have he : 2*((arithmeticLambda P hP:ℝ)/4)/((prodP P:ℝ)/2) =
      (arithmeticLambda P hP:ℝ)/(prodP P:ℝ) := by ring_nf
  norm_num at ht
  rw [he] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  unfold threshold
  push_cast
  rw [Nat.mul_comm (prodP P) m]
  change (2*(((m*arithmeticLambda P hP/4:ℕ):ℝ)/(m:ℝ)))/
    (((m*prodP P/2:ℕ):ℝ)/(m:ℝ)) = _
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hm']

/-- Prefix ratio comparison, exact integer form. -/
theorem prefix_test (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (hP : P.Nonempty) :
    2*arithmeticLambda P hP < prodP P ↔
    ∀ j∈Icc 1 P.card,2*((prodP (primePrefix P j)).totient-1)>prodP (primePrefix P j) := by
  have hM : 0<prodP P := prod_pos hp
  have haux (j : ℕ) :
      prodP P < 2*arithmeticDeficit P j ↔
      prodP (primePrefix P j)<2*((prodP (primePrefix P j)).totient-1) := by
    let A := prodP (primePrefix P j)
    let B := prodP (P\primePrefix P j)
    have hB : 0<B := prod_pos (fun p h => hp p (mem_sdiff.mp h).1)
    have hs : A*B=prodP P := product_split (prefix_subset P j)
    unfold arithmeticDeficit
    rw [prefix_product_quotient P hp j,← hs]
    change A*B < 2*(B*(A.totient-1)) ↔ A<2*(A.totient-1)
    rw [Nat.mul_comm A B,← Nat.mul_assoc,Nat.mul_comm 2 B,Nat.mul_assoc]
    exact Nat.mul_lt_mul_left hB
  have hmin : prodP P<2*(arithmeticValues P).min' (arithmeticValues_nonempty P hP) ↔
      ∀ j∈Icc 1 P.card,prodP P<2*arithmeticDeficit P j := by
    constructor
    · intro h j hj
      have hle : (arithmeticValues P).min' (arithmeticValues_nonempty P hP)≤arithmeticDeficit P j :=
        min'_le _ _ (mem_image.mpr ⟨j,hj,rfl⟩)
      omega
    · intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp (min'_mem _ (arithmeticValues_nonempty P hP))
      change arithmeticDeficit P j=(arithmeticValues P).min' (arithmeticValues_nonempty P hP) at he
      exact he ▸ h j hj
  have he : 2*arithmeticLambda P hP<prodP P ↔
      prodP P<2*(arithmeticValues P).min' (arithmeticValues_nonempty P hP) := by
    unfold arithmeticLambda
    omega
  rw [he,hmin]
  simp only [haux]

theorem balanced_numeric {M L m k : ℕ} (ho : Odd M) (hL : Even L)
    (hm : 5 ≤ m) (hn : M*m=4*k+1) :
    2*(m*L/4)≤k-k%2 ↔ 2*L<M := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hL
  constructor
  · intro h
    by_contra! hh
    have hlt : M+1≤2*L := by omega
    have hmul := Nat.mul_le_mul_left m hlt
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m M,hn] at hmul
    have he : Even (m*L) := ⟨m*b,by rw [hb,Nat.mul_add]⟩
    obtain ⟨c,hc⟩ := he
    have h2 : m*(2*L)=2*(m*L) := by rw [Nat.mul_comm 2 L,← Nat.mul_assoc,Nat.mul_comm (m*L) 2]
    omega
  · intro h
    have hle : 2*L+1≤M := by omega
    have hmul := Nat.mul_le_mul_left m hle
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m M,hn] at hmul
    have h2 : m*(2*L)=2*(m*L) := by rw [Nat.mul_comm 2 L,← Nat.mul_assoc,Nat.mul_comm (m*L) 2]
    omega

theorem lambda_even {P : Finset ℕ} {m : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3≤p) (hP : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) : Even (arithmeticLambda P hP) := by
  obtain ⟨j,hj,hjn,he⟩ := coeff_attained P hP
  rw [← lambda_eq P hp hP,← he]
  exact HostBarrierBounds.coeff_even (TypeGraph.meet P (primePrefix P j))
    (fun p h => (hp p h).1)
    (fun A ha => ⟨(TypeGraph.mem_meet.mp ha).1,TypeGraph.meet_nonempty A ha⟩) ho hm

/-- Literally the paper's universal balanced pairing criterion expressed
using the induced compatibility graph; even sets must have a perfect
matching, odd sets must reserve one unit. -/
theorem balanced_criterion {P : Finset ℕ} {m k : ℕ}
    (hP : ∀ p,p∈P ↔ p.Prime ∧ p∣prodP P*m) (hPn : P.Nonempty)
    (hn : prodP P*m=4*k+1) (hm : 2^P.card+1 ≤ m) (hm5 : 5 ≤ m) (hk : 0<k) :
    (∀ X : Set (V P m), X.ncard=k →
      if k%2=0 then ∃ M : ((gcdGraph P m).induce X).Subgraph,M.IsPerfectMatching
      else ∃ u∈X,u∉gcdNonunits P m ∧
        ∃ M : ((gcdGraph P m).induce (X\{u})).Subgraph,M.IsPerfectMatching) ↔
      ∀ j∈Icc 1 P.card,2*((prodP (primePrefix P j)).totient-1)>prodP (primePrefix P j) := by
  have ho : Odd (prodP P*m) := ⟨2*k,by omega⟩
  have hp := primes_odd hP ho
  have hL := lambda_even hp hPn ho (by omega)
  have hkn : k≤prodP P*m/2 := by omega
  have hnb := balanced_numeric (Nat.odd_mul.mp ho).1 hL hm5 hn
  rw [← prefix_test P (fun p h => (hp p h).1) hPn,← hnb]
  by_cases h : k%2=0
  · simp only [if_pos h]
    have hkEven : Even k := Nat.even_iff.mpr h
    rw [universal_even hP hPn ho hm hkEven hk hkn]
    simp [h,threshold]
  · simp only [if_neg h]
    have hkOdd : Odd k := Nat.odd_iff.mpr (by omega)
    rw [universal_odd hP hPn ho hm hkOdd hkn]
    have hr : k%2=1 := by omega
    simp [hr,threshold]

#print axioms scaled_floor_limit
#print axioms density_limit
#print axioms prefix_test
#print axioms balanced_numeric
#print axioms lambda_even
#print axioms balanced_criterion
end
end ThresholdCorollaries
