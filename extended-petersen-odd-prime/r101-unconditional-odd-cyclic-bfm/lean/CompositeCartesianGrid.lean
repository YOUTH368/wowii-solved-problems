/- SPDX-License-Identifier: MIT -/
import CompositeCartesianBase
import CompositeCartesianTranspose
import CompositeGridLiftPair

namespace CompositeCartesianGrid
open CompositeColoredGrid CompositeCartesianBase CompositeCartesianTranspose CompositeGridLiftPair

/-- Lift zero or a positive even number of rows, preserving both seam
witnesses in each colored cycle. -/
theorem cartesian_extend_rows {A m : ℕ} (hA:0 < A) (hm:3 ≤ m) {c:Fin m}
    (P:ColoredPair A m c) (hN:3 ≤ A*m)
    (hH:HasHSeam P.first ∧ HasHSeam P.second)
    (hV:HasVSeam P.first ∧ HasVSeam P.second) (R:ℕ) (hR:R%2=0) :
    ∃ Q:ColoredPair (A+R) m c,
      (HasHSeam Q.first ∧ HasHSeam Q.second) ∧ (HasVSeam Q.first ∧ HasVSeam Q.second) := by
  by_cases hr:R=0
  · subst R
    exact ⟨P,hH,hV⟩
  · obtain ⟨Q,hQ,hv1,hv2⟩ := lift_colored_pair hA hm P hN hH R hR (by omega)
    exact ⟨Q,hQ,hv1 hV.1,hv2 hV.2⟩

/-- Every Cartesian product of two odd cycles of lengths at least 3
has an exact colored Hamilton decomposition preserving both seams. -/
theorem cartesian_grid (A m : ℕ) (hA:3 ≤ A) (hm:3 ≤ m)
    (hAo:A%2=1) (hmo:m%2=1) (c:Fin m) (hc:c.val=0) :
    ∃ P:ColoredPair A m c,
      (HasHSeam P.first ∧ HasHSeam P.second) ∧ (HasVSeam P.first ∧ HasVSeam P.second) := by
  obtain ⟨R,rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨S,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hR:R%2=0 := by omega
  have hS:S%2=0 := by omega
  have h0H:HasHSeam cartesianBase.first ∧ HasHSeam cartesianBase.second := ⟨cartBothSeams.1,cartBothSeams.2.1⟩
  have h0V:HasVSeam cartesianBase.first ∧ HasVSeam cartesianBase.second := ⟨cartBothSeams.2.2.1,cartBothSeams.2.2.2⟩
  obtain ⟨P,hPH,hPV⟩ := cartesian_extend_rows (by decide : 0 < 3) (by decide : 3 ≤ 3)
    cartesianBase (by decide) h0H h0V R hR
  let Q := transposePair (by omega : 0 < 3+R) rfl P
  have hQH:HasHSeam Q.first ∧ HasHSeam Q.second :=
    ⟨trCycle_H_of_V _ rfl _ hPV.1,trCycle_H_of_V _ rfl _ hPV.2⟩
  have hQV:HasVSeam Q.first ∧ HasVSeam Q.second :=
    ⟨trCycle_V_of_H _ rfl _ hPH.1,trCycle_V_of_H _ rfl _ hPH.2⟩
  obtain ⟨W,hWH,hWV⟩ := cartesian_extend_rows (by decide : 0 < 3) (by omega : 3 ≤ 3+R)
    Q (by omega) hQH hQV S hS
  have he:c=⟨0,by omega⟩ := Fin.ext hc
  rw [he]
  let Z := transposePair (by omega : 0 < 3+S) rfl W
  exact ⟨Z,⟨trCycle_H_of_V _ rfl _ hWV.1,trCycle_H_of_V _ rfl _ hWV.2⟩,
    trCycle_V_of_H _ rfl _ hWH.1,trCycle_V_of_H _ rfl _ hWH.2⟩

#print axioms cartesian_extend_rows
#print axioms cartesian_grid
end CompositeCartesianGrid
