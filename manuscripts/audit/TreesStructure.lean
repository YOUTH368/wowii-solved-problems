/-
SPDX-License-Identifier: MIT
An integer threshold version of the structural assertion.
Take Q to be the ceiling of alpha * n^(2/3).
-/
import TreesLower
namespace CaterpillarTwins.Refined
open scoped BigOperators

def heavy {s : ℕ} (w : Fin s → ℕ) (Q : ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun i => Q ≤ w i

def pairs {s : ℕ} (w : Fin s → ℕ) (Q q : ℕ) : Finset (Fin s × Fin s) :=
  Finset.univ.filter fun p =>
    p.1.val < p.2.val ∧ p.1.val + p.2.val = q ∧ Q ≤ w p.1 ∧ Q ≤ w p.2

theorem pair_multiplicity {s M : ℕ} (w : Fin s → ℕ)
    (h : ¬ hasTwins (cat w) (M+1)) (Q q : ℕ) :
    (pairs w Q q).card * Q ≤ M := by
  apply le_trans _ (bound_at w h q)
  unfold halfLoadAt
  calc
    _ = ∑ _p ∈ pairs w Q q, Q := by simp
    _ = ∑ p : Fin s × Fin s, if p.1.val < p.2.val ∧ p.1.val + p.2.val = q ∧
            Q ≤ w p.1 ∧ Q ≤ w p.2 then Q else 0 := by
      rw [← Finset.sum_filter]
      rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      split
      next hp =>
        rw [if_pos ⟨hp.1,hp.2.1⟩]
        exact le_min hp.2.2.1 hp.2.2.2
      next => exact Nat.zero_le _

/-- Finite threshold form. Q is positive; Q-1 is an integer upper
bound on every discarded weight. No estimate on their count is needed. -/
theorem heavy_mass {s M Q n : ℕ} (w : Fin s → ℕ)
    (h : ¬ hasTwins (cat w) (M+1))
    (hn : n = s + ∑ i, w i)
    (hs : 4*s ≤ n)
    (hq : 4*((Q-1)*(2*s*(2*M+(Q-1)))) < n^2) :
    n ≤ 4*(∑ i ∈ heavy w Q, w i) ∧
    n ≤ 4*((heavy w Q).card*(2*M+1)) ∧
    (heavy w Q).card*Q ≤ n ∧
    ∀ q, (pairs w Q q).card * Q ≤ M := by
  let u (i : Fin s) := if Q ≤ w i then 0 else w i
  have hu (i) : u i ≤ Q-1 := by unfold u; split <;> omega
  have hw (i) : u i ≤ w i := by unfold u; split <;> omega
  have hload (q) : loadAt u q ≤ 2*M+(Q-1) := by
    rw [load_decomposition]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ ((half_mono hw q).trans (bound_at w h q)))
      (diagonal_load_le u hu q)
  have hu2 := quadratic_load_bound (d := Q-1) (M := M) u hu (fun q _ => hload q)
  have hsmall : 2*(∑ i,u i)<n := by
    by_contra hn'
    have hp := Nat.pow_le_pow_left (not_lt.mp hn') 2
    rw [mul_pow] at hp
    omega
  have hpartition : (∑ i,w i) = (∑ i ∈ heavy w Q, w i) + ∑ i,u i := by
    unfold heavy
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold u
    split <;> simp
  have hmass : n ≤ 4*(∑ i ∈ heavy w Q, w i) := by omega
  have hd (i : Fin s) : w i ≤ 2*M+1 := by
    by_contra ht
    exact h (hasTwins_mono (star_twins w i) (by omega))
  refine ⟨hmass,hmass.trans (Nat.mul_le_mul_left _ ?_),?_,pair_multiplicity w h Q⟩
  · calc
      _ ≤ ∑ _i ∈ heavy w Q, (2*M+1) := Finset.sum_le_sum fun i _ => hd i
      _ = _ := by simp
  · calc
      _ = ∑ _i ∈ heavy w Q, Q := by simp
      _ ≤ ∑ i ∈ heavy w Q, w i :=
        Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
      _ ≤ _ := by omega

#print axioms pair_multiplicity
#print axioms heavy_mass
end CaterpillarTwins.Refined

