/- SPDX-License-Identifier: MIT -/
import GreedyQuartetScalar
import MultiQuartetFamily

namespace GreedyQuartetActual
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open IntegerSlotTransfer MultiQuartetActual MultiQuartetFamily GreedyQuartetScalar

/-- Adaptive translations preserve each block's directions. Thus the
same literal layer family as R114 admits a larger linear packing budget. -/
theorem greedy_multi_factors (h m q : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) (c : Fin m→Fin 6) :
    HasFactors (extendedPetersen (multiLayer h m c)) (2*(2*h)+1) := by
  obtain ⟨_,hc⟩ := greedy_certificate h m hm hh hp (extendChoice c)
  exact integer_slot_factors hc q hq hq7 hn

theorem greedy_multi_class1 (h m q : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) (c : Fin m→Fin 6) :
    HasChromaticIndex (extendedPetersen (multiLayer h m c)) (2*(2*h)+1) := by
  obtain ⟨_,hc⟩ := greedy_certificate h m hm hh hp (extendChoice c)
  exact integer_slot_class1 hc q hq hq7 hn

theorem greedy_family (h m q : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) :
    (multiFamily h m).card=6^m ∧
    ∀ R∈multiFamily h m,HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  refine ⟨multiFamily_card h m hm hh,?_⟩
  intro R hR
  obtain ⟨c,_,rfl⟩:=mem_image.mp hR
  exact greedy_multi_class1 h m q hm hh hp hq hq7 hn c

/-- An explicit linear choice of block count works for every h≥4. -/
theorem linear_budget (h : ℕ) (hh : 4 ≤ h) :
    let m := (h+3)/6
    1 ≤ m ∧ 3*m+1 ≤ h ∧ 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1 := by
  dsimp only
  omega

theorem greedy_exponential_family (h q : ℕ) (hh : 4 ≤ h)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) :
    (multiFamily h ((h+3)/6)).card=6^((h+3)/6) ∧
    ∀ R∈multiFamily h ((h+3)/6),HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨hm,hk,hp⟩ := linear_budget h hh
  exact greedy_family h ((h+3)/6) q hm hk hp hq hq7 hn

/-- Exact exponential family size expressed in the cyclic modulus n=8h+1.
The family counts literal connection sets, not isomorphism classes. -/
theorem greedy_exponential_modulus (h q : ℕ) (hh : 4 ≤ h)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*(2*h)+1=3*q) :
    (multiFamily h ((h+3)/6)).card=6^((4*(2*h)+1+23)/48) ∧
    ∀ R∈multiFamily h ((h+3)/6),HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  obtain ⟨hc,hall⟩:=greedy_exponential_family h q hh hq hq7 hn
  refine ⟨?_,hall⟩
  rw [hc,show (h+3)/6=(4*(2*h)+1+23)/48 by omega]

#print axioms greedy_multi_factors
#print axioms greedy_multi_class1
#print axioms greedy_family
#print axioms linear_budget
#print axioms greedy_exponential_family
#print axioms greedy_exponential_modulus
end GreedyQuartetActual
