/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.GCD.Basic
namespace ThreeMBlocks
open Finset

def fold (n x : ℕ) : ℕ := min (x%n) (n-x%n)

def GoodBlock (n : ℕ) (B : Finset ℕ) : Prop :=
  (∃ u, B={u} ∧ n.Coprime u) ∨
  (∃ a b, a≠b ∧ B={a,b} ∧ n.gcd (a.gcd b)=1) ∨
  (∃ u a b d, u≠a ∧ u≠b ∧ a≠b ∧ B={u,a,b} ∧
    n.gcd a=d ∧ n.gcd b=d ∧ u.Coprime d) ∨
  (∃ u a b d e, u≠a ∧ u≠b ∧ a≠b ∧ B={u,a,b} ∧ n.Coprime u ∧
    3≤d ∧ 3≤e ∧ Odd d ∧ Odd e ∧ d≠e ∧ d∣n ∧ e∣n ∧
    a=fold n (u*d) ∧ b=fold n (u*e) ∧
    3*d+3*e-2<n ∧ 4*(d+e-2)<n)

def Partition (n : ℕ) (X : Finset ℕ) : Prop :=
  ∃ T : Finset (Finset ℕ), T.biUnion id=X ∧
    (∀ B∈T,GoodBlock n B) ∧
    (∀ A∈T,∀ B∈T,A≠B→Disjoint A B)

theorem goodBlock_nonempty {n : ℕ} {B : Finset ℕ} (h : GoodBlock n B) : B.Nonempty := by
  rcases h with ⟨u,rfl,_⟩|⟨a,b,_,rfl,_⟩|⟨u,a,b,d,_,_,_,rfl,_⟩|⟨u,a,b,d,e,_,_,_,rfl,_⟩ <;> simp

#print axioms goodBlock_nonempty
end ThreeMBlocks
